module

public import SparseEdge.Noise.TraceModel

@[expose] public section


/-! # Noisy exploration with the normalization of the original matrix

The Gaussian row test uses N in place of the number n of retained
vertices. Keeping this normalization gives the same loss at every minor
as at the full matrix, even when the minor has very few vertices. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The cleared matrix can be any fixed matrix. The omitted row is allowed to be
an arbitrary function of the Gaussian coordinates being tested. -/
theorem fresh_normalized (m : ℝ) (np : 0 < m) (N : Noise) (t : ℝ) (i : Fin n) (Q : RowG n N → Mat) (M : Mat)
    (h : ∀ g, clearRows {i} (Q g) = M) (he : 0 < η) (k : ℕ) :
    (std _).real {g : RowG n N | rowScale (Q g) η m <
        ‖∑ j, rowDraw N t g j • weightRow η (Q g) j‖} ≤
      momC (k+1)*(m*t^2)^(k+1) := by
  let V := fun g : RowG n N => ‖∑ j, rowDraw N t g j • weightRow η M j‖^2
  have mom := row_moment N t M he k
  have m0 := momC_nonneg (k+1)
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := std _) (Filter.Eventually.of_forall
    (fun g => show 0 ≤ V g^(k+1) by unfold V; positivity)) mom.integrable ((reg η M/m+η^2)^(k+1))
  have bound := mk.trans ((integral_mono mom.integrable mom.integrable.abs (fun _ => le_abs_self _)).trans mom.le)
  refine (measureReal_mono ?_).trans (((le_div_iff₀' (by positivity)).mpr bound).trans ?_)
  · intro g hg
    have a := pow_le_pow_left₀ (norm_nonneg _) (weightRow_clear he (Q g) {i} (rowDraw N t g)) 2
    rw [h] at a
    have b := (reg_clear he {i} (Q g)).2
    simp only [h,card_singleton,Nat.cast_one] at b
    change rowScale _ _ _ < _ at hg
    unfold rowScale at hg
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ a) _
    refine le_trans ?_ (Real.sqrt_le_iff.mp hg.le).2
    gcongr; exact b.trans_eq (add_comm _ _)
  · rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) m0
    calc t^2*reg η M = m*t^2*(reg η M/m) := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg η)

/-- The event that row i is large is measurable. -/
lemma row_meas (m : ℝ) {X : Type*} [MeasurableSpace X] {W Q : X → Mat}
    (hw : ∀ i j, Measurable fun x => W x i j) (hq : ∀ i j, Measurable fun x => Q x i j)
    (he : 0 < η) (i : Fin n) :
    MeasurableSet {x | rowScale (Q x) η m < ‖weightedRow η (W x) (Q x) i‖} := by
  have mw (j l) : Measurable fun x => gramWeight η (Q x) j l := by
    have e (x : X) : gramWeight η (Q x) j l = -(η*Complex.I)*res η (Q x) (.inr j) (.inr l) := by
      simp [res_blocks he, gramWeight]
      linear_combination (η:ℂ)^2*K η (Q x) j l*Complex.I_sq
    simp only [e]
    exact (measurable_res hq _ _).const_mul _
  have mr : Measurable fun x => ‖weightedRow η (W x) (Q x) i‖ := by
    have eq (x : X) : ‖weightedRow η (W x) (Q x) i‖
        = √(((W x i) ⬝ᵥ gramWeight η (Q x) *ᵥ star (W x i)).re) := by
      rw [← weightRow_form he, Real.sqrt_sq (norm_nonneg _)]
      rfl
    simp only [eq, dotProduct, mulVec, Pi.star_apply]
    exact (Complex.measurable_re.comp (measurable_sum _ fun j _ => (hw i j).mul
      (measurable_sum _ fun l _ => (mw j l).mul (measurable_conj (hw i l))))).sqrt
  exact measurableSet_lt (((measurable_const.add (measurable_reg hq)).div_const _).add_const _).sqrt mr

set_option maxHeartbeats 400000 in
/-- The tail of one row, by the bound for a fresh row given the others. -/
theorem gaussian_row_normalized (m : ℝ) (np : 0 < m) (N : Noise) (t : ℝ) (i : Fin n) (M : Mat) (he : 0 < η) (k : ℕ) :
    (std _).real {g : Gauss n N | rowScale (M + perturb N t g) η m <
        ‖weightedRow η (perturb N t g) (M + perturb N t g) i‖} ≤ momC (k+1)*(m*t^2)^(k+1) := by
  let S := {g : Gauss n N | rowScale (M + perturb N t g) η m <
    ‖weightedRow η (perturb N t g) (M + perturb N t g) i‖}
  let merge (p : ({j : Fin n // j ≠ i} × Fin n × Fin N.c → ℝ) × RowG n N) : Gauss n N :=
    fun a => Sum.elim p.1 p.2 ((Drift.rowEquiv i N).symm a)
  have mm : Measurable merge := measurable_pi_iff.2 fun a => by
    unfold merge
    cases (Drift.rowEquiv i N).symm a <;> simp <;> fun_prop
  have ms : MeasurableSet S := row_meas m (perturb_meas N t)
    (Q := fun g => M + perturb N t g) (fun a b => measurable_const.add (perturb_meas N t a b)) he i
  have inv : ∀ g : Gauss n N, merge (fun a => g (Drift.rowEquiv i N (.inl a)), fun b => g (Drift.rowEquiv i N (.inr b))) = g :=
    fun g => funext fun a => by
      obtain ⟨b, rfl⟩ := (Drift.rowEquiv i N).surjective a
      unfold merge
      rw [Equiv.symm_apply_apply]
      cases b <;> rfl
  have eq := (std_split (Drift.rowEquiv i N)).measureReal_preimage (mm ms).nullMeasurableSet
  simp only [Set.preimage_preimage, inv, Set.preimage_id'] at eq
  change (std _).real S ≤ _
  rw [eq]
  have := momC_nonneg (k+1)
  refine prod_tail _ _ (mm ms) (by positivity) fun x => ?_
  let Q (g : RowG n N) : Mat := M + perturb N t (merge (x, g))
  have clear : ∀ g, clearRows {i} (Q g) = clearRows {i} (Q 0) := fun g => by
    ext j l : 1
    by_cases hj : j = i
    · simp [clearRows, hj]
    · simp [clearRows, hj, Q, perturb_apply, merge, Drift.rowEquiv]
  refine (measureReal_mono fun g hg => ?_).trans (fresh_normalized m np N t i Q _ clear he k)
  change rowScale (Q g) η m < ‖weightedRow η (perturb N t (merge (x, g))) (Q g) i‖ at hg
  simpa [weightedRow, perturb_apply, merge, Drift.rowEquiv] using hg

/-- **All rows of M+tG are controlled** except on a set of small probability. -/
theorem gaussian_normalized (m : ℝ) (np : 0 < m) (N : Noise) (t : ℝ) (M : Mat) (he : 0 < η) (k : ℕ) :
    (std _).real {g : Gauss n N | ¬RowControl (perturb N t g) (M + perturb N t g) η m} ≤
      n*(momC (k+1)*(m*t^2)^(k+1)) := by
  simp only [RowControl, not_forall, not_le, Set.ofPred_exists]
  exact (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ =>
    gaussian_row_normalized m np N t i M he k).trans_eq (by simp))

/-- One block: condition on the noise where it satisfies the row control, and on the bits elsewhere. -/
lemma noisy_row_normalized (m : ℝ) (np : 0 < m) (μ : Measure (Sample n)) [IsProbabilityMeasure μ] (N : Noise) (t : ℝ) (k : ℕ)
    (Q : Sample n → Mat) (he : 0 < η) {c b : ℝ} (hb : 0 ≤ b)
    (h : ∀ W, μ.real {A | RowControl W (Q A + W) η m ∧ HighRow (Q A + W) η m c} ≤ b) :
    (μ.prod (std _)).real {x : Sample n × Gauss n N | HighRow (Q x.1 + perturb N t x.2) η m c} ≤
      b + n*(momC (k+1)*(m*t^2)^(k+1)) := by
  let ν := std (Fin n × Fin n × Fin N.c)
  let W := fun x : Sample n × Gauss n N => perturb N t x.2
  let R := fun x : Sample n × Gauss n N => Q x.1 + W x
  let S := {x | HighRow (R x) η m c}
  let B := {x | ¬RowControl (W x) (R x) η m}
  have mw (i j) : Measurable fun x => W x i j := (perturb_meas N t i j).comp measurable_snd
  have mr (i j) : Measurable fun x => R x i j :=
    ((measurable_of_finite fun A => Q A i j).comp measurable_fst).add (mw i j)
  have mB : MeasurableSet B := by
    simp only [B, RowControl, not_forall, not_le, Set.ofPred_exists]
    exact MeasurableSet.iUnion (row_meas m mw mr he)
  have mS : MeasurableSet S := by
    simp only [S, HighRow, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => measurableSet_lt ?_ (Complex.measurable_im.comp (measurable_res mr _ _))
    exact measurable_const.mul (((measurable_const.add (measurable_reg mr)).div_const _).add_const _)
  have mp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have := momC_nonneg (k+1)
  refine (measureReal_mono (Set.subset_sdiff_union S B)).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (prod_tail μ ν mB (by positivity) fun A => gaussian_normalized m np N t (Q A) he k)))
  rw [← mp.measureReal_preimage (mS.diff mB).nullMeasurableSet]
  refine prod_tail ν μ (mp.measurable (mS.diff mB)) hb fun g => (measureReal_mono ?_).trans (h (perturb N t g))
  exact fun A hA => ⟨of_not_not hA.2, hA.1⟩


/-- Full and minor bounds at the original dimension, allowing a bounded shift of the mean. -/
theorem explore_depth {d : ℝ≥0} (hd : 1 < (d:ℝ)) {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ m in atTop, 0 ≤ c m ∧
    ∀ n : ℕ, n ≤ m → ∀ q : unitInterval, (m:ℝ)*q.val ≤ d → ∀ z v τ : ℂ,
    ‖v‖ = 1 → ‖z-v‖ ≤ 1/(m:ℝ)^α → ‖τ‖ ≤ B → ∀ η : ℝ, 0 < η →
    ∀ (N : Noise) (t : ℝ) (k : ℕ),
    ((bernoulliMatrix n q).prod (std _)).real
      {x : Sample n × Gauss n N | HighDiag (exploreShift d m z τ x.1 + perturb N t x.2) η m (c m)} ≤
      2*c m / m + 2*(n*(momC (k+1)*(m*t^2)^(k+1))) := by
  obtain ⟨c, hc, dc, h⟩ := adaptive_perturbed_depth hd B α hα
  refine ⟨c, hc, dc, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with m hm mp
  refine ⟨hm.1, fun n hn q hq z v τ hv hz ht η he N t k => ?_⟩
  have row (z v τ : ℂ) (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ 1/(m:ℝ)^α) (ht : ‖τ‖ ≤ B) (N : Noise) :=
    noisy_row_normalized m (by positivity) _ N t k (exploreShift d m z τ) he
      (div_nonneg hm.1 (Nat.cast_nonneg _)) (hm.2 n hn q hq z v τ hv hz ht η he)
  rw [mul_div_assoc, ← mul_add]
  refine highDiag_tail (transposed_law q N) (fun x => ?_) he (row z v τ hv hz ht N)
    (row _ (conj v) (conj τ) (by simpa) (by rwa [← map_sub, Complex.norm_conj]) (by simpa) (conjugated N))
  ext i j : 1
  by_cases h : i = j
  · subst h; simp [transposed, exploreShift, shifted, Drift.perturb, Noise.mat, conjugated]; rfl
  · simp [transposed, exploreShift, shifted, Drift.perturb, Noise.mat, conjugated, h, Ne.symm h]; rfl

/-- At the allowed intensities the Gaussian row failure costs at most momC(8)/N. -/
lemma row_cost {m U : ℝ} (hp : 0 < U) (h1 : 1 ≤ U) (_hm : 0 ≤ m) (hmU : m ≤ U)
    {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (U^(1/8:ℝ))) :
    m*(momC 8*(U*(U^(-(3/4):ℝ)*√σ)^2)^8) ≤ momC 8/U := by
  have := momC_nonneg 8
  have h0 := hσ.1
  rw [mul_pow _ (√σ),sq_sqrt h0]
  calc _ ≤ U*(momC 8*(U*((U^(-(3/4):ℝ))^2*U^(1/8:ℝ)))^8) := by gcongr; exact hσ.2
    _ = momC 8*(U*(U*((U^(-(3/4):ℝ))^2*U^(1/8:ℝ)))^8) := by ring
    _ ≤ _ := by rw [div_eq_mul_one_div (momC 8) U]; gcongr; scale [h1]

/-- One loss controls all principal submatrices, with any bounded mean shift.
The probability is at each fixed choice of parameters. -/
theorem diagonal_bound {d : ℝ≥0} (hd : 1 < (d:ℝ)) (O B : ℝ) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ c (n+1) ∧
    ∀ s z, Window n O s z → ∀ m : ℕ, m ≤ n+1 → ∀ p : unitInterval, size n*p.val ≤ d →
    ∀ η : ℝ, 0 < η → ∀ F : Noise, ∀ σ ∈ Set.Icc 0 (size n^(1/8:ℝ)), ∀ τ : ℂ, ‖τ‖ ≤ B →
      ((bernoulliMatrix m p).prod (std _)).real
        {x : Sample m × Gauss m F | HighDiag
          (exploreShift d (size n) z τ x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2)
          η (size n) (c (n+1))} ≤ c (n+1)/size n := by
  obtain ⟨c,sc,dc,hc⟩ := explore_depth hd (by norm_num : (0:ℝ) < 1/4) B
  refine ⟨fun n => 2*(c n+momC 8), (sp_const 2).mul (sc.add (sp_const _)),
    (DepthBound.const 2).mul (dc.add (.const _)),?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hc,
    size_large (by norm_num : (0:ℝ) < 1/4) O] with n ⟨c0,h⟩ big
  have := momC_nonneg 8
  have np := size_pos n
  refine ⟨by positivity,fun s z W m hm p hp η he F σ hσ τ ht => ?_⟩
  have near : ‖z-unitDir z‖ ≤ 1/size n^(1/4:ℝ) := by
    refine (circle_gap z).trans (W.shift.trans ((div_le_div_of_nonneg_right big (sqrt_nonneg _)).trans ?_))
    scale []
  refine (measureReal_mono ?_).trans ((h m hm p hp z (unitDir z) τ (unit_dir z) near ht η he F
    (size n^(-(3/4):ℝ)*√σ) 7).trans ?_)
  · rintro x ⟨i,hi⟩
    refine ⟨i,(mul_le_mul_of_nonneg_right (show c (n+1) ≤ 2*(c (n+1)+momC 8) by linarith) ?_).trans_lt hi⟩
    have := reg_nonneg he (exploreShift d (size n) z τ x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2)
    positivity
  · have hmn : (m:ℝ) ≤ size n := by unfold size; exact_mod_cast hm
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (row_cost np (one_le_size n) (Nat.cast_nonneg m) hmn hσ) zero_le_two)).trans_eq ?_
    unfold size; ring

/-- The hypotheses on diagonal tails used for one step. -/
def Diagonal (d : ℝ≥0) (z : ℂ) (L : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ n+1 → ∀ p : unitInterval, size n*p.val ≤ d →
    ∀ η : ℝ, 0 < η → ∀ F : Noise, ∀ σ ∈ Set.Icc 0 (size n^(1/8:ℝ)),
      ((bernoulliMatrix m p).prod (std _)).real
        {x : Sample m × Gauss m F | HighDiag
          (core d p z x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2)
          η (size n) L} ≤ L/size n

theorem diagonal_depth {d : ℝ≥0} (hd : 1 < (d:ℝ)) (O : ℝ) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ c (n+1) ∧
      ∀ s z, Window n O s z → Diagonal d z (c (n+1)) n := by
  obtain ⟨c,sc,dc,h⟩ := diagonal_bound hd O (√(d:ℝ))
  refine ⟨c,sc,dc,h.mono fun n hn => ⟨hn.1,fun s z W m hm p hp η he F σ hσ => ?_⟩⟩
  have dp := zero_lt_one.trans hd
  have np := size_pos n
  have t : ‖((-(size n*p.val/√(d:ℝ)) : ℝ) : ℂ)‖ ≤ √(d:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by have := p.2.1; positivity),
      div_le_iff₀ (Real.sqrt_pos.mpr dp),Real.mul_self_sqrt dp.le]
    exact hp
  simpa only [core_explore (size n) (size_pos n)] using hn.2 s z W m hm p hp η he F σ hσ _ t

end SparseEdge.TraceLaw.Noisy
