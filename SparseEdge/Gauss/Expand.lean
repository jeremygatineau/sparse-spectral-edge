module

public import SparseEdge.Gauss.Model
public import SparseEdge.Gauss.Series
public import SparseEdge.Resolvent.Rank
public import SparseEdge.Tools.Size

@[expose] public section


/-! # Expansion of the Gaussian expectation in several added weights

Adding indices of weight (β sᵢ)² to a list changes the counts by `incs` (β • v), where v are the forms of `Gauss/Forms`
multiplied by the ratios s on both sides (`regs_grown`). For small forms the test is a smooth function Φ of β • v by
`local_test`, and large forms are rare by the moment bound. So `mean` has a Taylor expansion in β to every order,
uniformly over the list, its length, the ratios in (0,1] and u ≥ 1 (`weight_series`). Only even powers occur, since the
added rows can change their sign. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

universe u₁
variable {n : Type u₁} {m J : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype J]
  {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

instance (ι κ : Type*) [Countable ι] [Countable κ] : SecondCountableTopology (Matrix ι κ ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → κ → ℂ))

instance : OpensMeasurableSpace (Forms m J) := by exact Pi.opensMeasurableSpace
instance : BorelSpace (Forms m J) := by exact Pi.borelSpace
instance : OpensMeasurableSpace ((J → ℝ) × Forms m J) := by exact Prod.opensMeasurableSpace

/-! ### Expansion before and after the expectation -/

/-- The Taylor coefficients of the test in the weight, before the expectation. -/
def formCoef (Φ : (J → ℝ) × Forms m J → ℝ) (i : ℕ) (r : J → ℝ) (v : Forms m J) : ℝ := term Φ i (r, 0) (0, v)

variable {Φ : (J → ℝ) × Forms m J → ℝ}

lemma coef_smul (i : ℕ) (r : J → ℝ) (v : Forms m J) (t : ℝ) : formCoef Φ i r (t • v) = formCoef Φ i r v*t^i := by
  unfold formCoef
  rw [← term_smul]; congr 1; simp [Prod.smul_mk]

/-- The coefficients are continuous. -/
lemma coef_continuous (h : ContDiff ℝ ∞ Φ) (i : ℕ) :
    Continuous fun p : (J → ℝ) × Forms m J => formCoef Φ i p.1 p.2 :=
  (term_continuous h i).comp ((continuous_fst.prodMk continuous_const).prodMk
    (continuous_const.prodMk continuous_snd))

/-- The coefficient of degree i is bounded by the i-th power of the forms. -/
lemma coef_le {i : ℕ} {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ C) (r : J → ℝ) (v : Forms m J) :
    |formCoef Φ i r v| ≤ C*‖v‖^i := by
  simpa [formCoef, Prod.norm_def] using form_le (hC (r, 0)) ((0, v) : (J → ℝ) × Forms m J)

/-- The expansion before the expectation. -/
lemma series_point (hF : Continuous F) (hs : HasCompactSupport F) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ContDiff ℝ ∞ Φ)
    (h2 : HasCompactSupport Φ) (h3 : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) (N : ℕ) :
    ∃ C K M : ℝ, 0 ≤ C ∧ (∀ r, ‖F r‖ ≤ M) ∧ (∀ r, K < ‖r‖ → F r = 0 ∧ ∀ i v, formCoef Φ i r v = 0) ∧
      (∀ i ≤ N, ∀ r v, |formCoef Φ i r v| ≤ C*‖v‖^i) ∧
      ∀ r v, |F (r+incs η v)-F r-∑ i ∈ range (N+1), formCoef Φ i r v| ≤ C*‖v‖^(N+1) := by
  choose D D0 hD using iter_bound h1 h2
  obtain ⟨M, hM⟩ := hF.bounded_above_of_compact_support hs
  obtain ⟨B, hB⟩ := h1.continuous.bounded_above_of_compact_support h2
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K₁, hK₁⟩ := hs.isBounded.exists_norm_le
  obtain ⟨K₂, hK₂⟩ := h2.isBounded.exists_norm_le
  have A0 : 0 ≤ ∑ i ∈ range (N+2), D i := sum_nonneg fun i _ => D0 i
  have E0 : 0 ≤ (2*M+B)/ρ^(N+1) := by positivity
  have DA : ∀ i ≤ N+1, D i ≤ ∑ i ∈ range (N+2), D i := fun i hi =>
    single_le_sum (f := D) (fun i _ => D0 i) (mem_range.2 (by omega))
  refine ⟨∑ i ∈ range (N+2), D i+(2*M+B)/ρ^(N+1), max K₁ K₂, M, by positivity, hM, fun r hr => ⟨?_, fun i v => ?_⟩,
    fun i hi r v => (coef_le (hD i) r v).trans (by have := DA i (by omega); gcongr; linarith), fun r v => ?_⟩
  · by_contra h
    exact absurd (hK₁ r (subset_tsupport F h)) (not_le.2 ((le_max_left _ _).trans_lt hr))
  · have z : iteratedFDeriv ℝ i Φ (r, 0) = 0 := by
      by_contra h
      exact absurd ((norm_fst_le (r, (0 : Forms m J))).trans (hK₂ _ (support_iteratedFDeriv_subset i h)))
        (not_le.2 ((le_max_right _ _).trans_lt hr))
    simp [formCoef, term, z]
  · have t : |Φ (r, v)-∑ i ∈ range (N+1), formCoef Φ i r v| ≤ D (N+1)*‖v‖^(N+1) := by
      simpa [Prod.norm_def, formCoef] using taylor_line h1 N (hD (N+1)) (r, 0) (0, v)
    have d : |F (r+incs η v)-F r-Φ (r, v)| ≤ (2*M+B)/ρ^(N+1)*‖v‖^(N+1) := by
      by_cases h : ‖v‖ ≤ ρ
      · rw [h3 r v h, sub_self, abs_zero]; positivity
      · have a := hM (r+incs η v); have b := hM r; have c := hB (r, v)
        rw [Real.norm_eq_abs] at a b c
        have p : 1 ≤ (‖v‖/ρ)^(N+1) := one_le_pow₀ ((one_le_div hρ).2 (not_le.1 h).le)
        calc _ ≤ 2*M+B := by size [a, b, c]; linarith
          _ ≤ (2*M+B)*(‖v‖/ρ)^(N+1) := le_mul_of_one_le_right (by positivity) p
          _ = _ := by rw [div_pow]; ring
    have := mul_le_mul_of_nonneg_right (DA (N+1) le_rfl) (pow_nonneg (norm_nonneg v) (N+1))
    have := abs_add_le (F (r+incs η v)-F r-Φ (r, v)) (Φ (r, v)-∑ i ∈ range (N+1), formCoef Φ i r v)
    rw [sub_add_sub_cancel] at this
    rw [add_mul]; linarith

/-- The expansion after the expectation, for random counts r and forms W. -/
lemma series_mean (hF : Continuous F) (hs : HasCompactSupport F) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ContDiff ℝ ∞ Φ)
    (h2 : HasCompactSupport Φ) (h3 : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) (N : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ (∀ r, K < ‖r‖ → F r = 0) ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {r : Ω → J → ℝ} {W : Ω → Forms m J} {K' B : ℝ}, K ≤ K' → Measurable r → Measurable W →
      Bd μ (fun w => if ‖r w‖ ≤ K' then ‖W w‖^(N+1) else 0) B →
      (∀ i ≤ N, Bd μ (fun w => formCoef Φ i (r w) (W w)) (C*(1+B))) ∧
      ∀ β : ℝ, Measurable (fun w => F (r w+incs η (β • W w))) →
        (∀ w, K' < ‖r w‖ → F (r w+incs η (β • W w)) = 0) →
        |∫ w, F (r w+incs η (β • W w)) ∂μ-∫ w, F (r w) ∂μ
          -∑ i ∈ range (N+1), (∫ w, formCoef Φ i (r w) (W w) ∂μ)*β^i| ≤ C*B*|β|^(N+1) := by
  obtain ⟨C, K, M, hC, hM, p1, p2, p3⟩ := series_point hF hs hρ h1 h2 h3 N
  refine ⟨C, K, hC, fun r hr => (p1 r hr).1, fun {Ω} _ μ _ r W K' B hK mr mW hB => ?_⟩
  have b1 : Bd μ (fun w => C*(1+if ‖r w‖ ≤ K' then ‖W w‖^(N+1) else 0)) (C*(1+B)) := by
    simpa [abs_of_nonneg hC] using ((bd_const (μ := μ) 1).add hB).const_mul C
  have cI : ∀ i ≤ N, Bd μ (fun w => formCoef Φ i (r w) (W w)) (C*(1+B)) := fun i hi => by
    refine b1.mono ((coef_continuous h1 i).measurable.comp (mr.prodMk mW)) fun w => ?_
    by_cases h : ‖r w‖ ≤ K'
    · simp only [h, ite_true]
      rw [abs_of_nonneg (a := C*(1+‖W w‖^(N+1))) (by positivity)]
      refine (p2 i hi _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rcases le_total ‖W w‖ 1 with q | q
      · linarith [pow_le_one₀ (norm_nonneg (W w)) q (n := i), pow_nonneg (norm_nonneg (W w)) (N+1)]
      · linarith [pow_le_pow_right₀ q (by omega : i ≤ N+1)]
    · rw [(p1 _ (hK.trans_lt (not_le.1 h))).2, abs_zero]; positivity
  refine ⟨cI, fun β mβ hz => ?_⟩
  have i1 : Integrable (fun w => F (r w+incs η (β • W w))) μ :=
    Integrable.of_bound mβ.aestronglyMeasurable M (Eventually.of_forall fun _ => hM _)
  have i2 : Integrable (fun w => F (r w)) μ :=
    Integrable.of_bound (hF.measurable.comp mr).aestronglyMeasurable M (Eventually.of_forall fun _ => hM _)
  have i3 : ∀ i ∈ range (N+1), Integrable (fun w => formCoef Φ i (r w) (W w)*β^i) μ := fun i hi =>
    (cI i (by have := mem_range.1 hi; omega)).integrable.mul_const _
  have e : ∫ w, F (r w+incs η (β • W w)) ∂μ-∫ w, F (r w) ∂μ
      -∑ i ∈ range (N+1), (∫ w, formCoef Φ i (r w) (W w) ∂μ)*β^i
      = ∫ w, (F (r w+incs η (β • W w))-F (r w)-∑ i ∈ range (N+1), formCoef Φ i (r w) (W w)*β^i) ∂μ := by
    have i12 : Integrable (fun w => F (r w+incs η (β • W w))-F (r w)) μ := i1.sub i2
    rw [integral_sub i12 (integrable_finsetSum _ i3), integral_sub i1 i2, integral_finsetSum _ i3]
    simp only [integral_mul_const]
  have b2 := hB.const_mul (C*|β|^(N+1))
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le b2.integrable (Eventually.of_forall fun w => ?_)).trans
    ((integral_mono b2.integrable b2.integrable.abs fun w => le_abs_self _).trans (b2.le.trans_eq
      (by rw [abs_of_nonneg (by positivity)]; ring)))
  by_cases h : ‖r w‖ ≤ K'
  · have := p3 (r w) (β • W w)
    simp only [coef_smul, norm_smul, mul_pow, Real.norm_eq_abs] at this
    simp only [h, ite_true, Real.norm_eq_abs]
    exact this.trans (le_of_eq (by ring))
  · have h := not_le.1 h
    simp only [hz w h, (p1 _ (hK.trans_lt h)).1, (p1 _ (hK.trans_lt h)).2, not_le.2 h]; simp

/-! ### The forms of the model -/

/-- The forms at all widths. -/
def forms (N : Noise) (η : J → ℝ) (u : ℝ) (Q : Matrix n n ℂ) (w : Fresh n m N) : Forms m J := fun j =>
  (form₁ (η j) u (N.mat w.1) (N.mat w.2.1) (N.mat w.2.2) Q, form₂ (η j) u (N.mat w.2.1) (N.mat w.2.2) Q)

/-- The forms multiplied by the ratios on both sides. -/
def scaledForms (s : m → ℝ) (v : Forms m J) : Forms m J := fun j =>
  (sideRatio s*(v j).1*sideRatio s, sideRatio s*(v j).2*sideRatio s)

lemma scaledForms_one (v : Forms m J) : scaledForms 1 v = v := by
  have : sideRatio (1 : m → ℝ) = 1 := by rw [sideRatio, ← diagonal_one]; congr 1; ext (i | i) <;> simp
  ext1 j; simp [scaledForms, this]

lemma sideRatio_norm {s : m → ℝ} (hs : ∀ i, 0 < s i ∧ s i ≤ 1) (M : Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    ‖sideRatio s*M*sideRatio s‖ ≤ ‖M‖ := by
  have d : ∀ i : m ⊕ m, ‖(Sum.elim (fun i => (s i:ℂ)) 1 : m ⊕ m → ℂ) i‖ ≤ 1 := by
    rintro (i | i)
    · simpa [abs_of_pos (hs i).1] using (hs i).2
    · simp
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_sq, frobenius_sq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [sideRatio, mul_diagonal, diagonal_mul, norm_mul, norm_mul]
  calc _ ≤ 1*‖M i j‖*1 := by gcongr; exacts [d i, d j]
    _ = _ := by ring

lemma scaledForms_norm {s : m → ℝ} (hs : ∀ i, 0 < s i ∧ s i ≤ 1) (v : Forms m J) : ‖scaledForms s v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    refine le_trans ?_ (norm_le_pi_norm v j)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (sideRatio_norm hs _) (sideRatio_norm hs _)

lemma scaledForms_continuous (s : m → ℝ) : Continuous (scaledForms (J := J) s) :=
  continuous_pi fun j => ((continuous_const.matrix_mul (continuous_apply j).fst).matrix_mul continuous_const).prodMk
    ((continuous_const.matrix_mul (continuous_apply j).snd).matrix_mul continuous_const)

lemma regs_grown (he : ∀ j, 0 < η j) {u β : ℝ} (hu : 0 < u) (hb : β ≠ 0) {s : m → ℝ} (hs : ∀ i, 0 < s i)
    (Q : Matrix n n ℂ) (w : Fresh n m N) :
    regs η (grown N u β s Q w) = regs η Q+incs η (β • scaledForms s (forms N η u Q w)) := by
  ext j
  simp only [regs, Pi.add_apply, grown, reg_block (he j) hu hb hs, incs, scaledForms, forms, Pi.smul_apply, Prod.smul_mk]
  rfl

/-- The forms of a random minor are measurable. -/
lemma measurable_forms {α : Type*} [MeasurableSpace α] {Q : α → Matrix n n ℂ} {w : α → Fresh n m N}
    (hQ : Measurable Q) (hw : Measurable w) (u : ℝ) : Measurable fun a => forms N η u (Q a) (w a) := by
  refine measurable_pi_iff.2 fun j => ?_
  have h := measurable_forms₀ (η j) u ((measurable_mat N).comp hw.fst) ((measurable_mat N).comp hw.snd.fst)
    ((measurable_mat N).comp hw.snd.snd) hQ
  exact h.1.prodMk h.2

lemma measurable_norm_forms : Measurable fun v : Forms m J => ‖v‖ := by
  have : Continuous fun v : Forms m J => ‖v‖ := continuous_norm
  exact this.measurable

/-- The moments of the forms for a fixed minor. -/
lemma bd_forms_fixed (he : ∀ j, 0 < η j) (k : ℕ) (K : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : Type u₁) [Fintype n] [DecidableEq n] (u : ℝ) (Q : Matrix n n ℂ), 1 ≤ u → ‖regs η Q‖ ≤ K →
      Bd (fresh n m N) (fun w => ‖forms N η u Q w‖^(2*(k+1))) B := by
  choose B hB using fun j => mom_forms.{u₁} m N (he j) √(2*K/η j^2)
  refine ⟨∑ j, |B j k|, sum_nonneg fun j _ => abs_nonneg _, fun n _ _ u Q hu h => ?_⟩
  have M := fun j => hB j n Q u hu (Real.le_sqrt_of_sq_le (by
    rw [frobenius_sq, sum_comm, res_sq (he j)]
    have := (le_abs_self _).trans ((norm_le_pi_norm (regs η Q) j).trans h)
    gcongr; exact this))
  have mf : Measurable fun w : Fresh n m N => forms N η u Q w :=
    measurable_forms (Q := fun _ => Q) measurable_const measurable_id u
  refine (Bd.sum univ fun j _ => ((M j).2.2 k).weaken (le_abs_self _)).mono
    ((measurable_norm_forms.comp mf).pow_const _) fun w => ?_
  have p : ∀ j, 0 ≤ ‖(forms N η u Q w j).1‖+‖(forms N η u Q w j).2‖ := fun j => by positivity
  change _ ≤ |∑ j, (‖(forms N η u Q w j).1‖+‖(forms N η u Q w j).2‖)^(2*(k+1))|
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (sum_nonneg fun j _ => pow_nonneg (p j) _)]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [Subsingleton.elim (forms N η u Q w) 0]
  · obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖forms N η u Q w j‖
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (single_le_sum (fun j _ => pow_nonneg (p j) (2*(k+1))) (mem_univ j))
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj).trans (max_le (by simp) (by simp))

variable (n m) in
/-- The law of the added noise and the noise of the minor. -/
abbrev freshLaw (N : Noise) : Measure (Fresh n m N × (n × n × Fin N.c → ℝ)) :=
  (fresh n m N).prod (std (n × n × Fin N.c))

/-- The moments of the forms on the support of the test. -/
lemma bd_forms (he : ∀ j, 0 < η j) (k : ℕ) (K : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : Type u₁) [Fintype n] [DecidableEq n] (b : n → ℝ) (u : ℝ), 1 ≤ u →
      Bd (freshLaw n m N) (fun p => if ‖regs η (model N b u p.2)‖ ≤ K then
        ‖forms N η u (model N b u p.2) p.1‖^(2*(k+1)) else 0) B := by
  obtain ⟨B, B0, h⟩ := bd_forms_fixed.{u₁} (m := m) (N := N) he k K
  refine ⟨B*|1|, by positivity, fun n _ _ b u hu => ?_⟩
  have mQ : Measurable fun p : Fresh n m N × (n × n × Fin N.c → ℝ) => model N b u p.2 :=
    (measurable_model N b u).comp measurable_snd
  have mr := measurable_regs (η := η) mQ
  have mf := measurable_norm_forms.comp (measurable_forms (η := η) mQ measurable_fst u)
  refine Bd.prod (h := fun _ => 1) (Measurable.ite (measurableSet_le mr.norm measurable_const)
    (mf.pow_const _) measurable_const) B0 (fun q => ?_) (bd_const 1)
  rw [abs_one, mul_one]
  by_cases hq : ‖regs η (model N b u q)‖ ≤ K
  · simp only [hq, ite_true]; exact h n u _ hu hq
  · simp only [hq, ite_false]
    exact (bd_const 0).weaken (by rwa [abs_zero])

/-! ### The sign of the added rows -/

/-- The expectation after adding the indices i in m with weights (β sᵢ)², also for β < 0. -/
def gmean (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (s : m → ℝ) (b : n → ℝ) (u β : ℝ) : ℝ :=
  ∫ p : Fresh n m N × (n × n × Fin N.c → ℝ), F (regs η (grown N u β s (model N b u p.2) p.1)) ∂(freshLaw n m N)

lemma measurable_test (hF : Continuous F) (N : Noise) (s : m → ℝ) (b : n → ℝ) (u β : ℝ) :
    Measurable fun p : Fresh n m N × (n × n × Fin N.c → ℝ) => F (regs η (grown N u β s (model N b u p.2) p.1)) :=
  hF.measurable.comp (measurable_regs (measurable_grown N u β s
    ((measurable_model N b u).comp measurable_snd) measurable_fst))

lemma mean_joined (hF : Continuous F) {s : m → ℝ} (hs : ∀ i, 0 < s i) (b : n → ℝ) (u : ℝ) {β : ℝ} (hb : 0 < β) :
    mean N η F (joinList β s b) u = gmean N η F s b u β := by
  have mp : MeasurePreserving (fun g => ((parts (n := n) (m := m) N g).2, (parts (n := n) (m := m) N g).1))
      (std _) (freshLaw n m N) := Measure.measurePreserving_swap.comp (parts_preserving N)
  unfold gmean
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (measurable_test hF N s b u β).aestronglyMeasurable]
  unfold mean
  simp only [model_split N hb hs]; rfl

/-- The count is invariant under a unitary factor on the left. -/
lemma reg_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ℝ} (he : 0 < e) {D : Matrix ι ι ℂ}
    (hD : Dᴴ*D = 1) (Q : Matrix ι ι ℂ) : reg e (D*Q) = reg e Q := by
  have : Resolvent.gram e (D*Q) = Resolvent.gram e Q := by
    unfold Resolvent.gram
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD, Matrix.one_mul]
  rw [reg_trace he, reg_trace he, K, K, this]

lemma grown_neg (u β : ℝ) (s : m → ℝ) (z : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    fromBlocks (diagonal (fun i => ((u/(-β*s i) : ℝ) : ℂ)) + (√u:ℂ) • z) ((√u:ℂ) • x) ((√u:ℂ) • y) Q
      = fromBlocks (-1) 0 0 1*fromBlocks (diagonal (fun i => ((u/(β*s i) : ℝ) : ℂ)) + (√u:ℂ) • (-z))
        ((√u:ℂ) • (-x)) ((√u:ℂ) • y) Q := by
  rw [fromBlocks_multiply]
  congr 1
  · ext i j
    by_cases h : i = j
    · simp [h, div_neg]; ring
    · simp [h]
  · simp
  · simp
  · simp

lemma gmean_even (he : ∀ j, 0 < η j) (hF : Continuous F) (s : m → ℝ) (b : n → ℝ) (u β : ℝ) :
    gmean N η F s b u (-β) = gmean N η F s b u β := by
  have mp : MeasurePreserving (fun p : Fresh n m N × (n × n × Fin N.c → ℝ) => ((-p.1.1, -p.1.2.1, p.1.2.2), p.2))
      (freshLaw n m N) (freshLaw n m N) :=
    ((std_neg _).prod ((std_neg _).prod (MeasurePreserving.id _))).prod (MeasurePreserving.id _)
  have D : (fromBlocks (-1) 0 0 1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)ᴴ*fromBlocks (-1) 0 0 1 = 1 := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  have := integral_map mp.measurable.aemeasurable
    (by rw [mp.map_eq]; exact (measurable_test (η := η) hF N s b u β).aestronglyMeasurable)
  rw [mp.map_eq] at this
  refine .trans (integral_congr_ae (Eventually.of_forall fun p => congrArg F (funext fun j => ?_))) this.symm
  rw [regs, grown, grown_neg, reg_unitary (he j) D]
  simp only [regs, grown, mat_neg]

/-! ### The expansion -/

lemma sum_even (f : ℕ → ℝ) (k : ℕ) : ∑ i ∈ range (2*k), f i = ∑ i ∈ range k, (f (2*i)+f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

variable (m) in
/-- **Expansion in several added weights** (β sᵢ)², to every order and uniformly over the list, the ratios and u ≥ 1.
For equal weights the coefficient of β² is the expectation of the quadratic Taylor term. -/
theorem weight_series (he : ∀ j, 0 < η j) (N : Noise) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ Φ : (J → ℝ) × Forms m J → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ (∃ ρ : ℝ, 0 < ρ ∧
      ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : Type u₁) [Fintype n] [DecidableEq n] (b : n → ℝ) (u : ℝ), 1 ≤ u →
      ∀ s : m → ℝ, (∀ i, 0 < s i ∧ s i ≤ 1) → ∃ a : ℕ → ℝ,
      (∀ i ≤ k, |a i| ≤ C) ∧ (s = 1 → 1 ≤ k → (Integrable (fun p : Fresh n m N × (n × n × Fin N.c → ℝ) =>
        formCoef Φ 2 (regs η (model N b u p.2)) (forms N η u (model N b u p.2) p.1)) (freshLaw n m N)) ∧
        a 1 = ∫ p, formCoef Φ 2 (regs η (model N b u p.2))
        (forms N η u (model N b u p.2) p.1) ∂(freshLaw n m N)) ∧
      ∀ β, 0 < β → β ≤ 1 → |mean N η F (joinList β s b) u-mean N η F b u
        -∑ i ∈ range k, a (i+1)*β^(2*(i+1))| ≤ C*β^(2*(k+1)) := by
  obtain ⟨ρ, Φ, ρ0, h1, h2, h3⟩ := local_test (m := m) η hF hs
  refine ⟨Φ, h1, h2, ⟨ρ, ρ0, h3⟩, fun k => ?_⟩
  obtain ⟨C, K, C0, p1, q⟩ := series_mean hF.continuous hs ρ0 h1 h2 h3 (2*k+1)
  obtain ⟨B, B0, hB⟩ := bd_forms.{u₁} (m := m) (N := N) he k (K+Fintype.card m)
  refine ⟨C*(1+B), by positivity, fun n _ _ b u hu s hsr => ?_⟩
  have mQ : Measurable fun p : Fresh n m N × (n × n × Fin N.c → ℝ) => model N b u p.2 :=
    (measurable_model N b u).comp measurable_snd
  have mW : Measurable fun p : Fresh n m N × (n × n × Fin N.c → ℝ) => scaledForms s (forms N η u (model N b u p.2) p.1) :=
    (scaledForms_continuous s).measurable.comp (measurable_forms mQ measurable_fst u)
  have hW : Bd (freshLaw n m N) (fun p => if ‖regs η (model N b u p.2)‖ ≤ K+Fintype.card m then
      ‖scaledForms s (forms N η u (model N b u p.2) p.1)‖^(2*(k+1)) else 0) B := by
    refine (hB n b u hu).mono (Measurable.ite (measurableSet_le (measurable_regs mQ).norm measurable_const)
      ((measurable_norm_forms.comp mW).pow_const _) measurable_const) fun p => ?_
    by_cases h : ‖regs η (model N b u p.2)‖ ≤ K+Fintype.card m
    · simp only [h, ite_true]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (scaledForms_norm hsr _) _
    · simp only [h, ite_false]; rfl
  obtain ⟨q1, q2⟩ := q (freshLaw n m N) (le_add_of_nonneg_right (by positivity)) (measurable_regs mQ) mW hW
  let c : ℕ → ℝ := fun i => ∫ p,
    formCoef Φ i (regs η (model N b u p.2)) (scaledForms s (forms N η u (model N b u p.2) p.1)) ∂(freshLaw n m N)
  have e0 : ∫ p : Fresh n m N × (n × n × Fin N.c → ℝ), F (regs η (model N b u p.2)) ∂(freshLaw n m N)
      = mean N η F b u := by
    rw [integral_fun_snd (fun g => F (regs η (model N b u g)))]; simp; rfl
  have G : ∀ β, β ≠ 0 → |gmean N η F s b u β-mean N η F b u-∑ i ∈ range (2*(k+1)), c i*β^i|
      ≤ C*B*|β|^(2*(k+1)) := fun β hb => by
    have g := fun p : Fresh n m N × (n × n × Fin N.c → ℝ) =>
      regs_grown (m := m) (N := N) he (by linarith : 0 < u) hb (fun i => (hsr i).1) (model N b u p.2) p.1
    have := q2 β (by simpa only [g] using measurable_test (η := η) hF.continuous N s b u β) fun p hp => by
      rw [← g]
      refine p1 _ ?_
      have d : ‖regs η (grown N u β s (model N b u p.2) p.1)-regs η (model N b u p.2)‖ ≤ Fintype.card m :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => reg_block_bound (he j) _ _ _ _
      have := norm_sub_norm_le (regs η (model N b u p.2)) (regs η (grown N u β s (model N b u p.2) p.1))
      rw [norm_sub_rev] at this
      linarith
    rw [e0] at this
    simp only [gmean, g]; exact this
  have c0 : c 0 = 0 := by
    have : ∀ r (v : Forms m J), formCoef Φ 0 r v = 0 := fun r v => by
      rw [formCoef, term_zero, h3 r 0 (by simpa using ρ0.le), incs_zero, add_zero, sub_self]
    simp [c, this]
  refine ⟨fun i => c (2*i), fun i hi => abs_integral_le_integral_abs.trans (q1 (2*i) (by omega)).le,
    ?_, fun β hb hb1 => ?_⟩
  · rintro rfl hk
    have := (q1 2 (by omega)).integrable
    simp only [c, scaledForms_one] at this ⊢
    exact ⟨this, trivial⟩
  have a := G β hb.ne'
  have a' := G (-β) (neg_ne_zero.2 hb.ne')
  rw [gmean_even he hF.continuous, abs_neg] at a'
  have o : ∑ i ∈ range (2*(k+1)), c i*β^i+∑ i ∈ range (2*(k+1)), c i*(-β)^i
      = 2*∑ i ∈ range k, c (2*(i+1))*β^(2*(i+1)) := by
    rw [← sum_add_distrib, sum_even, sum_range_succ', mul_sum]
    simp only [pow_succ (-β) (2*_), pow_succ β (2*_), (even_two_mul _).neg_pow, mul_zero, c0]
    rw [show 0*β^0+0*(-β)^0+(c (0+1)*β^(0+1)+c (0+1)*(-β)^(0+1)) = 0 by ring, add_zero]
    exact sum_congr rfl fun i _ => by ring
  rw [mean_joined hF.continuous (fun i => (hsr i).1) b u hb]
  rw [abs_of_pos hb, abs_le] at a a'
  have : 0 ≤ C*β^(2*(k+1)) := by positivity
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, a'.1, a'.2]

end SparseEdge.MicroLaw
