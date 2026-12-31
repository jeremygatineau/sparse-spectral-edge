module

public import SparseEdge.Eigen.SoftLine
public import SparseEdge.Eigen.SplitFamily
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Very small singular values

Let K_w = Q_n - l_n w be random pencils with regularized logarithm Λ_κ(w) and smoothed zeros μ_κ. Suppose that Λ_κ(w) is
tight for each REAL w and that the mass of μ_κ in each disk is tight. Then the norm of Λ_κ in L² of each disk is tight,
and lim_{ε→0} limsup_n P(∫_{|w| ≤ ρ} Λ_ε(w) dw > δ) = 0 (`soft_compact`). So the smallest singular value is controlled on
average over w by information at real shifts only.

With high probability Λ_κ is bounded on a large part of a fixed real segment, by Fubini. The deterministic estimate
`real_bounds` then bounds ∫ Λ_κ². For the second claim, Λ_ε ≤ (ε/κ)² e^{2M} M where Λ_κ ≤ M, so
∫_D Λ_ε ≤ |D| (ε/κ)² e^{2M} M + M⁻¹ ∫_D Λ_κ² (`small_widths`). -/

open MeasureTheory Matrix Filter Topology Metric Set
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Eigen

section deterministic
variable {N : Type*} [Fintype N] [DecidableEq N] {κ ε M ρ : ℝ} {l : ℂ}

/-- Λ_ε is small where Λ_κ is bounded. -/
lemma regLog_small {A : Matrix N N ℂ} (h : A.det ≠ 0) (hκ : 0 < κ) (hM : regLog κ A ≤ M) :
    regLog ε A ≤ (ε/κ)^2*Real.exp (2*M)*M := by
  have p := eigen_pos_of_det h
  unfold regLog at hM ⊢
  generalize (isHermitian_conjTranspose_mul_self A).eigenvalues = x at p hM ⊢
  have term (i) : 0 ≤ Real.log (1+κ^2/x i) := by
    have := p i
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have one (i) : Real.log (1+ε^2/x i) ≤ (ε/κ)^2*Real.exp (2*M)*Real.log (1+κ^2/x i) := by
    have := p i
    set u := κ^2/x i with hu
    have u0 : 0 < u := by positivity
    have a : Real.log (1+u) ≤ 2*M := by
      have := Finset.single_le_sum (fun i _ => term i) (Finset.mem_univ i)
      linarith
    have b : 1+u ≤ Real.exp (2*M) := (Real.log_le_iff_le_exp (by positivity)).1 a
    have c : u ≤ (1+u)*Real.log (1+u) := by
      have := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1+u)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1+u)
      rw [mul_sub, mul_inv_cancel₀ (by positivity)] at this
      linarith
    have e : ε^2/x i = (ε/κ)^2*u := by rw [hu]; field_simp
    rw [e]
    calc Real.log (1+(ε/κ)^2*u) ≤ (ε/κ)^2*u := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(ε/κ)^2*u); linarith
      _ ≤ (ε/κ)^2*(Real.exp (2*M)*Real.log (1+u)) := by
          gcongr; exact c.trans (mul_le_mul_of_nonneg_right b (term i))
      _ = _ := by ring
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  rw [← Finset.mul_sum] at s
  calc _ ≤ (ε/κ)^2*Real.exp (2*M)*(∑ i, Real.log (1+κ^2/x i))/2 := by gcongr
    _ = (ε/κ)^2*Real.exp (2*M)*((∑ i, Real.log (1+κ^2/x i))/2) := by ring
    _ ≤ _ := by gcongr

lemma regLog_mono {A : Matrix N N ℂ} (h : A.det ≠ 0) (hε : 0 ≤ ε) (hκ : ε ≤ κ) : regLog ε A ≤ regLog κ A := by
  have p := eigen_pos_of_det h
  unfold regLog
  gcongr with i
  · have := p i; positivity
  · exact (p i).le

/-- **The integral of Λ_ε** over a disk, from the norm of Λ_κ in L². -/
theorem small_widths (hl : l ≠ 0) (Q : Matrix N N ℂ) (ρ0 : 0 ≤ ρ) (hε : 0 < ε) (hκ : ε ≤ κ) (hM : 0 < M)
    (i : IntegrableOn (fun w => pencilPot κ Q l w^2) (closedBall 0 ρ)) :
    ∫ w in closedBall 0 ρ, pencilPot ε Q l w ≤
      π*ρ^2*((ε/κ)^2*Real.exp (2*M)*M)+M⁻¹*∫ w in closedBall 0 ρ, pencilPot κ Q l w^2 := by
  have κ0 := hε.trans_le hκ
  have ic : IntegrableOn (fun _ : ℂ => (ε/κ)^2*Real.exp (2*M)*M) (closedBall 0 ρ) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have vol : ∫ _ in closedBall (0:ℂ) ρ, (ε/κ)^2*Real.exp (2*M)*M = π*ρ^2*((ε/κ)^2*Real.exp (2*M)*M) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_closedBall]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ρ0, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [← vol, ← integral_const_mul, ← integral_add ic (i.const_mul _)]
  refine integral_mono ((girko_pencil hε hl Q).integrableOn ρ) (ic.add (i.const_mul _)) fun w => ?_
  change pencilPot ε Q l w ≤ (ε/κ)^2*Real.exp (2*M)*M+M⁻¹*pencilPot κ Q l w^2
  by_cases d : (pencil Q l w).det = 0
  · rw [pencilPot, ite_eq_left d]; positivity
  · rw [pencilPot_eq ε d, pencilPot_eq κ d]
    have n := regLog_nonneg κ (pencil Q l w)
    rcases le_or_gt (regLog κ (pencil Q l w)) M with h | h
    · exact (regLog_small d κ0 h).trans (le_add_of_nonneg_right (by positivity))
    · refine (regLog_mono d hε.le hκ).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [inv_mul_eq_div, le_div_iff₀ hM]; nlinarith

/-- The regularized logarithm is continuous where the determinant is not zero. -/
lemma pencilPot_continuousAt (hκ : 0 < κ) (Q : Matrix N N ℂ) {w : ℂ} (h : (pencil Q l w).det ≠ 0) :
    ContinuousAt (pencilPot κ Q l) w := by
  have cd : Continuous fun w => (pencil Q l w).det := (pencil_continuous Q l).matrix_det
  have e : (fun w => smoothLog κ (pencil Q l w)-Real.log ‖(pencil Q l w).det‖) =ᶠ[𝓝 w] pencilPot κ Q l := by
    filter_upwards [cd.continuousAt.eventually_ne h] with v hv
    rw [pencilPot_eq κ hv, log_norm_det hκ hv]; ring
  exact ContinuousAt.congr ((smoothLog_smooth Q l hκ).continuous.continuousAt.sub
    (cd.norm.continuousAt.log (norm_ne_zero_iff.2 h))) e

/-- The event that K_t is singular or Λ_κ(t) is large is measurable in the sample and the real point t. -/
lemma measurable_bad {Ω : Type*} [MeasurableSpace Ω] (hκ : 0 < κ) {Q : Ω → Matrix N N ℂ} (mQ : Measurable Q) (l : ℂ)
    (a : ℝ) : MeasurableSet {p : Ω × ℝ | (pencil (Q p.1) l p.2).det = 0 ∨ a < pencilPot κ (Q p.1) l p.2} := by
  have c : Measurable fun p : Ω × ℝ => (p.1, (p.2 : ℂ)) :=
    measurable_fst.prodMk (Complex.measurable_ofReal.comp measurable_snd)
  have cd : Continuous fun A : Matrix N N ℂ => A.det := continuous_id.matrix_det
  have d : Measurable fun p : Ω × ℂ => (pencil (Q p.1) l p.2).det := cd.measurable.comp (measurable_pencil mQ l)
  have d' := d.comp c
  have e := (measurable_pencilPot mQ hκ l).comp c
  exact (d' (measurableSet_singleton 0)).union (measurableSet_lt measurable_const e)
end deterministic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]

/-- **Tightness of Λ_κ(w)** at the point w, where the value ∞ is allowed: the probability that K_w is singular or
Λ_κ(w) > M is small for large M, uniformly in large n. -/
def TightLog (κ : ℝ) (Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ) (l : ℕ → ℂ) (w : ℂ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
    (P n).real {ω | (pencil (Q n ω) (l n) w).det = 0 ∨ M < pencilPot κ (Q n ω) (l n) w} ≤ ε

variable {P} [∀ n, IsProbabilityMeasure (P n)] {Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ℂ} {κ : ℝ}

/-- With high probability Λ_κ is bounded on half of a real segment. -/
lemma half_segment (hκ : 0 < κ) (mQ : ∀ n, Measurable (Q n)) (tΛ : ∀ t : ℝ, TightLog P κ Q l t) (σ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, (P n).real {ω | ¬1 ≤ volume
      ({t : ℝ | (pencil (Q n ω) (l n) t).det ≠ 0 ∧ pencilPot κ (Q n ω) (l n) t ≤ A} ∩ realSegment σ)} ≤ ε := by
  let ν := volume.restrict (realSegment σ)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let T (n : ℕ) (j : ℕ) (ω : Ω n) (t : ℝ) : Prop :=
    (pencil (Q n ω) (l n) t).det = 0 ∨ (j:ℝ) < pencilPot κ (Q n ω) (l n) t
  have mT (n) (j : ℕ) : MeasurableSet {p : Ω n × ℝ | T n j p.1 p.2} := measurable_bad hκ (mQ n) (l n) j
  have m (n j : ℕ) : Measurable fun t => (P n).real {ω | T n j ω t} :=
    (measurable_measure_prodMk_right (mT n j)).ennreal_toReal
  obtain ⟨j, hj⟩ := uniform_average ν m (fun _ _ _ => measureReal_nonneg) (fun _ _ _ => measureReal_le_one)
    (fun n t i j hij => measureReal_mono (ofPred_subset_ofPred.2 fun ω =>
      Or.imp_right (Nat.cast_le (α := ℝ).2 hij).trans_lt))
    (fun t ε hε => by
      obtain ⟨C, hC⟩ := tΛ t ε hε
      exact ⟨⌈C⌉₊, hC.mono fun n hn => (measureReal_mono (ofPred_subset_ofPred.2 fun ω =>
        Or.imp_right (Nat.le_ceil C).trans_lt)).trans hn⟩) hε
  refine ⟨j, j.cast_nonneg, hj.mono fun n hn => ?_⟩
  have swap : ∫⁻ ω, ν {t | T n j ω t} ∂P n = ∫⁻ t, P n {ω | T n j ω t} ∂ν :=
    (Measure.prod_apply (mT n j)).symm.trans (Measure.prod_apply_symm (mT n j))
  have e : ∫⁻ t, P n {ω | T n j ω t} ∂ν ≤ .ofReal ε := by
    have hn := (integral_toReal (measurable_measure_prodMk_right (mT n j)).aemeasurable
      (.of_forall fun w => measure_lt_top _ _)).ge.trans hn
    refine (ENNReal.le_ofReal_iff_toReal_le (ne_of_lt ?_) hε.le).2 hn
    calc _ ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun w => prob_le_one
      _ < ⊤ := by simp
  have mk := mul_meas_ge_le_lintegral (μ := P n) (measurable_measure_prodMk_left (ν := ν) (mT n j)) 1
  rw [one_mul] at mk
  refine ENNReal.toReal_le_of_le_ofReal hε.le
    ((measure_mono fun ω hω => ?_).trans (mk.trans (swap.trans_le e)))
  by_contra c
  refine hω ?_
  have mω : MeasurableSet {t | T n j ω t} := measurable_prodMk_left (mT n j)
  have split := measure_inter_add_sdiff (μ := volume) (realSegment σ) mω
  have v : volume (realSegment σ) = 1+1 := by
    rw [realSegment, Real.volume_Icc, show 4*(σ+1)+1-(4*(σ+1)-1) = 1+1 by ring, ENNReal.ofReal_add one_pos.le one_pos.le,
      ENNReal.ofReal_one]
  have d : volume (realSegment σ ∩ {t | T n j ω t}) ≤ 1 := by
    have c : ν {t | T n j ω t} ≤ 1 := (lt_of_not_ge fun h => c h).le
    rwa [Measure.restrict_apply mω, inter_comm] at c
  rw [v] at split
  have low : 1 ≤ volume (realSegment σ \ {t | T n j ω t}) :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (split.ge.trans (add_le_add_left d _))
  refine low.trans (measure_mono fun t ht => ⟨?_, ht.1⟩)
  exact ⟨fun h => ht.2 (.inl h), not_lt.1 fun h => ht.2 (.inr h)⟩

/-- **Very small singular values.** If Λ_κ(w) is tight for each real w and the mass of the smoothed zeros is tight in each
disk, then Λ_κ is tight in L² of each disk, and the integral of Λ_ε over a disk is small in probability as ε → 0,
uniformly in large n. Only the matrices are assumed to be measurable. -/
theorem soft_compact (hκ : 0 < κ) (mQ : ∀ n, Measurable (Q n)) (hl : ∀ᶠ n in atTop, l n ≠ 0)
    (tΛ : ∀ t : ℝ, TightLog P κ Q l t)
    (tμ : ∀ ρ : ℝ, BoundedInLaw P fun n ω => (pencilMass κ (Q n ω) (l n)).real (closedBall 0 ρ)) :
    (∀ ρ : ℝ, ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, (P n).real {ω | ¬(IntegrableOn (fun w => pencilPot κ (Q n ω) (l n) w^2)
      (closedBall 0 ρ) ∧ ∫ w in closedBall 0 ρ, pencilPot κ (Q n ω) (l n) w^2 ≤ C)} ≤ ε) ∧ SoftSmall P Q l := by
  have first (ρ : ℝ) (ρ0 : 0 ≤ ρ) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬(IntegrableOn (fun w => pencilPot κ (Q n ω) (l n) w^2) (closedBall 0 ρ) ∧
        ∫ w in closedBall 0 ρ, pencilPot κ (Q n ω) (l n) w^2 ≤ C)} ≤ ε := by
    obtain ⟨σ, C, R, C0, bound⟩ := real_bounds ρ ρ0
    obtain ⟨a, a0, ha⟩ := half_segment hκ mQ tΛ σ (half_pos hε)
    obtain ⟨b, hb⟩ := tμ R (ε/2) (half_pos hε)
    set A := max a b
    refine ⟨C*A^2, by positivity, ?_⟩
    filter_upwards [ha, hb, hl] with n ha hb hl
    rw [← add_halves ε]
    refine ((measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)).trans (add_le_add ha hb)
    by_contra c
    rw [mem_union, not_or] at c
    obtain ⟨c1, c2⟩ := c
    have c1 := not_not.1 c1
    have g := girko_pencil hκ hl (Q n ω)
    have c2 : (pencilMass κ (Q n ω) (l n)).real (closedBall 0 R) ≤ b := (le_abs_self _).trans (not_lt.1 c2)
    have cr : Continuous fun t : ℝ => (pencil (Q n ω) (l n) t).det :=
      ((pencil_continuous (Q n ω) (l n)).comp Complex.continuous_ofReal).matrix_det
    have mp : Measurable fun t : ℝ => pencilPot κ (Q n ω) (l n) t :=
      (measurable_pencilPot (mQ n) hκ (l n)).comp (f := fun t : ℝ => (ω, (t:ℂ)))
        (measurable_const.prodMk Complex.measurable_ofReal)
    refine hω (bound _ _ _ g A (a0.trans (le_max_left _ _)) _ ?_ c1 (fun t ht => ⟨ht.2.trans (le_max_left _ _),
      pencilPot_continuousAt hκ _ ht.1⟩) ?_)
    · exact (cr.measurable (measurableSet_singleton 0)).compl.inter (measurableSet_le mp measurable_const)
    · rw [← ENNReal.ofReal_toReal (g.finite R).ne]
      exact ENNReal.ofReal_le_ofReal (c2.trans (le_max_right _ _))
  have sub (ρ : ℝ) : closedBall (0:ℂ) ρ ⊆ closedBall 0 |ρ| := closedBall_subset_closedBall (le_abs_self ρ)
  constructor
  · intro ρ ε hε
    obtain ⟨C, -, hC⟩ := first |ρ| (abs_nonneg ρ) ε hε
    refine ⟨C, hC.mono fun n hn => le_trans (measureReal_mono fun ω hω => ?_) hn⟩
    refine fun c => (hω : ¬_) ⟨c.1.mono_set (sub ρ), ?_⟩
    exact (setIntegral_mono_set c.1 (.of_forall fun w => sq_nonneg _) (.of_forall (sub ρ))).trans c.2
  · intro ρ δ hδ η hη
    obtain ⟨C, C0, hC⟩ := first |ρ| (abs_nonneg ρ) η hη
    set M := 2*(C+1)/δ
    have M0 : 0 < M := by positivity
    have lim : Tendsto (fun ε => π*|ρ|^2*((ε/κ)^2*Real.exp (2*M)*M)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun ε => π*|ρ|^2*((ε/κ)^2*Real.exp (2*M)*M) := by fun_prop
      have := c.tendsto 0
      simp only [zero_div, zero_pow two_ne_zero, zero_mul, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [lim.eventually_le_const (half_pos hδ), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hκ)] with ε a (ε0 : 0 < ε) hε
    filter_upwards [hC, hl] with n hn hl
    refine le_trans (measureReal_mono fun ω hω => ?_) hn
    have hω : δ < ∫ w in closedBall 0 ρ, pencilPot ε (Q n ω) (l n) w := hω
    refine fun c => hω.not_ge ?_
    have g := girko_pencil ε0 hl (Q n ω)
    refine (setIntegral_mono_set (g.integrableOn _) (.of_forall g.nonneg) (.of_forall (sub ρ))).trans ?_
    refine (small_widths hl (Q n ω) (abs_nonneg ρ) ε0 hε.le M0 c.1).trans ?_
    have b : M⁻¹*∫ w in closedBall 0 |ρ|, pencilPot κ (Q n ω) (l n) w^2 ≤ M⁻¹*(C+1) := by
      gcongr; linarith [c.2]
    have e : M⁻¹*(C+1) = δ/2 := by simp only [M]; field_simp
    linarith

end SparseEdge.Eigen
