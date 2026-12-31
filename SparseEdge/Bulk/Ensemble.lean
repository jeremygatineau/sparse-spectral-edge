module

public import SparseEdge.Bulk.EnsembleDensity
public import SparseEdge.Bulk.BonferroniOrdered
public import SparseEdge.Bulk.Realization
public import SparseEdge.Bulk.Laplace
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section


/-! # From labelled finite Ginibre ensembles to a plane point process -/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace SparseEdge.Bulk
open Eigen Assembly Limit

/-- The factorial moment formula for arbitrary continuous observables,
including orders above the number of points. -/
theorem ensemble_ordered (m : ℕ) {k : ℕ} {g : (Fin k → ℂ) → ℝ}
    (hc : Continuous g) (hi : Integrable fun z => g z * corr (truncKernel m) z) :
    Integrable (fun z => ∑ e : Fin k ↪ Fin m, g (z ∘ e)) (ensemble m) ∧
    (∫ z, ∑ e : Fin k ↪ Fin m, g (z ∘ e) ∂ensemble m) =
      ∫ z, g z * corr (truncKernel m) z := by
  have int (e : Fin k ↪ Fin m) (_ : e ∈ univ) := (ensemble_marginal e hc hi).1
  refine ⟨integrable_finsetSum _ int, ?_⟩
  rw [integral_finsetSum _ int]
  simp_rw [fun e => (ensemble_marginal e hc hi).2]
  rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases h : k ≤ m
  · rw [← mul_div_assoc, mul_left_comm, ← mul_assoc, ← Nat.cast_mul,
      Nat.factorial_mul_descFactorial h, mul_div_cancel_left₀ _ (by positivity)]
  · simp [truncCorr_zero (lt_of_not_ge h)]

variable {f : ℂ → ℝ}

theorem measurable_ensemble_fterm (m k : ℕ) (tf : Test f) :
    Measurable fun z => fterm f k (ensemblePoints m z) := by
  simp_rw [ensemblePoints, fterm_eq_ordered]
  exact ((continuous_finsetSum _ fun e _ => continuous_finsetProd _ fun i _ =>
    (factor_continuous tf.smooth.continuous).comp (continuous_apply (e i))).div_const _).measurable

theorem measurable_ensemble_laplace (m : ℕ) (tf : Test f) :
    Measurable fun z => laplace f (ensemblePoints m z) :=
  (measurable_ensemble_statistic m f tf).neg.exp

private theorem ensemble_factors (m k : ℕ) (tf : Test f) :
    Integrable (fun z => ∑ e : Fin k ↪ Fin m, ∏ i, factor f (z (e i))) (ensemble m) ∧
    (∫ z, ∑ e : Fin k ↪ Fin m, ∏ i, factor f (z (e i)) ∂ensemble m) =
      ∫ z : Fin k → ℂ, (∏ i, factor f (z i)) * corr (truncKernel m) z :=
  ensemble_ordered m (k := k) (g := fun z => ∏ i, factor f (z i))
    (continuous_finsetProd _ fun i _ => (factor_continuous tf.smooth.continuous).comp
      (continuous_apply i)) (trunc_integrable m tf k)

theorem integrable_ensemble_fterm (m k : ℕ) (tf : Test f) :
    Integrable (fun z => fterm f k (ensemblePoints m z)) (ensemble m) := by
  simp_rw [ensemblePoints, fterm_eq_ordered]
  exact (ensemble_factors m k tf).1.div_const _

theorem integral_ensemble_fterm (m k : ℕ) (tf : Test f) :
    (∫ z, fterm f k (ensemblePoints m z) ∂ensemble m) = term (truncKernel m) f k := by
  simp_rw [ensemblePoints, fterm_eq_ordered]
  rw [integral_div]
  exact congrArg (· / (k.factorial : ℝ)) (ensemble_factors m k tf).2

theorem laplace_ensemblePoints (m : ℕ) (z : Fin m → ℂ) (f : ℂ → ℝ) :
    laplace f (ensemblePoints m z) =
      ∑ k ∈ range (m+1), fterm f k (ensemblePoints m z) := by
  rw [laplace, statistic_ensemblePoints, ← sum_neg_distrib, Real.exp_sum]
  simp only [fterm, ensemblePoints, Multiset.map_map, esymm_map_val]
  simpa only [sum_powerset, card_univ, Fintype.card_fin, Function.comp_def, factor,
    sub_add_cancel] using
    (prod_add_one (f := factor f ∘ z) univ)

theorem integrable_ensemble_laplace (m : ℕ) (tf : Test f) :
    Integrable (fun z => laplace f (ensemblePoints m z)) (ensemble m) := by
  simp_rw [laplace_ensemblePoints]
  exact integrable_finsetSum _ fun k _ => integrable_ensemble_fterm m k tf

theorem integral_ensemble_laplace (m : ℕ) (tf : Test f) :
    (∫ z, laplace f (ensemblePoints m z) ∂ensemble m) =
      ∑ k ∈ range (m+1), term (truncKernel m) f k := by
  simp_rw [laplace_ensemblePoints]
  rw [integral_finsetSum _ (fun k _ => integrable_ensemble_fterm m k tf)]
  exact sum_congr rfl fun k _ => integral_ensemble_fterm m k tf

theorem tendsto_ensemble_laplace (tf : Test f) :
    Tendsto (fun m => ∫ z, laplace f (ensemblePoints m z) ∂ensemble m)
      atTop (𝓝 (ginibre f)) := by
  simp_rw [fun m => integral_ensemble_laplace m tf]
  exact trunc_tendsto_of_test tf

theorem ensemble_pointsLimit {P : ProbabilityMeasure Configuration} (hP : IsGinibre P) :
    PointsLimit ensemble ensemblePoints P := by
  apply pointsLimit_of_laplace measurable_ensemble_statistic
  intro f tf hf
  rw [hP f tf hf]
  exact tendsto_ensemble_laplace tf

/-- The plane Ginibre Laplace functional is realized by a point process,
and the finite projection ensembles converge to it in linear statistics. -/
theorem exists_ginibre_pointsLimit :
    ∃ P : ProbabilityMeasure Configuration, IsGinibre P ∧ PointsLimit ensemble ensemblePoints P := by
  obtain ⟨P, hP⟩ := exists_of_laplace (μ := ensemble) (Z := ensemblePoints) (L := ginibre)
    measurable_ensemble_statistic (fun _ tf _ => tendsto_ensemble_laplace tf)
    (fun _ tf hf => ginibre_tendsto_zero tf hf)
  exact ⟨P, hP, ensemble_pointsLimit hP⟩

end SparseEdge.Bulk
