module

public import SparseEdge.Bulk.EdgePositiveShift

@[expose] public section


open MeasureTheory Real Finset Metric
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Bulk.EdgePositive
variable {m : ℕ}

lemma simple (m : ℕ) : ∀ᵐ z ∂ensemble m, Function.Injective z := by
  refine (ae_withDensity_iff (continuous_ensembleDensity m).measurable.ennreal_ofReal).mpr
    (.of_forall fun z hz i j hij => ?_)
  by_contra ne
  have e : (Matrix.of fun i j => truncKernel m (z i) (z j)).det = 0 :=
    Matrix.det_zero_of_row_eq ne (by ext k; simp [hij])
  exact hz (by simp [ensembleDensity,corr,e])

lemma count_bound (m : ℕ) (a : ℂ) {M : ℝ} (hM : 0 < M) :
    let b := EdgeSimple.cut a hM
    Integrable (fun z => ∑ i, b (z i)) (ensemble m) ∧
      (∫ z, ∑ i, b (z i) ∂ensemble m) ≤ (2*M)^2 := by
  intro b
  have hr : Integrable (rho m) := (integrable_truncKernel_diag m).re
  have i : Integrable (fun z => b z * rho m z) := by
    refine hr.mono' (b.continuous.aestronglyMeasurable.mul hr.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg b.nonneg (rho_nonneg _ _))]
    exact mul_le_of_le_one_left (rho_nonneg _ _) b.le_one
  obtain ⟨j,e⟩ := first m b.continuous i
  refine ⟨j,e.trans_le ?_⟩
  have s := measurableSet_closedBall (x := a) (ε := 2*M)
  have u : mean m b ≤ ∫ z, (closedBall a (2*M)).indicator (1 : ℂ → ℝ) z * (1/π) := by
    have it : Integrable ((closedBall a (2*M)).indicator (1 : ℂ → ℝ)) :=
      (integrable_indicator_iff s).mpr (integrableOn_const measure_closedBall_lt_top.ne)
    refine integral_mono i (it.mul_const _) fun z => ?_
    have h : b z ≤ (closedBall a (2*M)).indicator (1 : ℂ → ℝ) z := by
      by_cases h : z ∈ closedBall a (2*M)
      · rw [Set.indicator_of_mem h]; exact b.le_one
      rw [Set.indicator_of_notMem h]
      exact (b.zero_of_le_dist (le_of_not_ge h)).le
    exact mul_le_mul h (truncKernel_diag_le m _) (rho_nonneg _ _) (b.nonneg.trans h)
  rw [integral_mul_const,integral_indicator_one s,measureReal_def,Complex.volume_closedBall,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at u
  refine u.trans_eq ?_
  change (2*M)^2 * π * (1/π) = _
  field_simp

def small (z : Fin m → ℂ) (a : ℂ) (M δ : ℝ) :=
  {o : Fin m → ℝ | ∃ i, ‖z i - a‖ ≤ M ∧ o i < δ*√m}

/-- Average conditional probability that any rescaled mark is below δ. -/
def risk (P : (Fin m → ℂ) → ProbabilityMeasure (Fin m → ℝ)) (a : ℂ) (M δ : ℝ) :=
  ∫ z, (P z : Measure _).real (small z a M δ) ∂ensemble m

theorem tail (hm : 0 < m) (a : ℂ) (ha : ‖a‖^2 = m) {M δ t : ℝ}
    (hM : 0 < M) (hd : 0 ≤ δ) (ht : 0 < t)
    {P : (Fin m → ℂ) → ProbabilityMeasure (Fin m → ℝ)}
    (bd : ∀ᵐ z ∂ensemble m, BourgadeDubach z (P z)) :
    risk P a M δ ≤ cost / t^2 + (2*M)^2 * (δ * exp (1+(deficit M+t))) := by
  let f := score a M
  let b := EdgeSimple.cut a hM
  let B := δ * exp (1+(deficit M+t))
  have bp : 0 ≤ B := by unfold B; positivity
  obtain ⟨v,iv⟩ := score_variance m a hM.le
  obtain ⟨ic,c⟩ := count_bound m a hM
  refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
    ((iv.div_const (t^2)).add (ic.mul_const B)) ?_).trans ?_
  · filter_upwards [bd,simple m] with z hz h
    change (P z : Measure _).real (small z a M δ) ≤
      ((∑ i, f (z i)) - mean m f)^2 / t^2 + (∑ i, b (z i))*B
    by_cases good : log (√m) - (deficit M+t) ≤ ∑ i, f (z i)
    · refine (conditional_window h hz a hM.le hd (by positivity : 0 < √m) good).trans
        (le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ bp))
      let S := univ.filter (fun i => ‖z i - a‖ ≤ M)
      have e : (S.card:ℝ) = ∑ i ∈ S, b (z i) := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) fun i hi =>
          b.one_of_mem_closedBall (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (mem_filter.mp hi).2))]
        simp
      exact e.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => b.nonneg))
    refine measureReal_le_one.trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (sum_nonneg fun _ _ => b.nonneg) bp))
    rw [le_div_iff₀ (by positivity),one_mul]
    have lo : log (√m) - deficit M ≤ mean m f := mean_lower hm a ha hM.le
    nlinarith [sq_nonneg ((∑ i, f (z i))-mean m f+t)]
  rw [integral_add' (iv.div_const _) (ic.mul_const _), integral_div,integral_mul_const]
  exact add_le_add (div_le_div_of_nonneg_right v (sq_nonneg _)) (mul_le_mul_of_nonneg_right c bp)

end SparseEdge.Bulk.EdgePositive
