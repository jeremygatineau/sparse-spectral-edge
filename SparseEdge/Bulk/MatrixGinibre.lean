module

public import SparseEdge.Bulk.Ensemble
public import SparseEdge.Bulk.Factorial
public import SparseEdge.Bulk.Schur

@[expose] public section


/-! # Eigenvalues of an iid complex Gaussian matrix -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SparseEdge.Bulk
open Eigen Assembly Limit

abbrev matrixGinibre (m : ℕ) := gaussMat (Fin m) (Fin m)

def matrixGinibrePoints (m : ℕ) (G : Fin m → Fin m → ℂ) : Multiset ℂ :=
  eigenvalues (Matrix.of G)

theorem measurable_matrixGinibre_statistic (m : ℕ) (f : ℂ → ℝ) (tf : Test f) :
    Measurable fun G => statistic f (matrixGinibrePoints m G) := by
  simp only [matrixGinibrePoints, ← rootArray_map]
  exact (measurable_ensemble_statistic _ f tf).comp
    ((measurable_pi_iff.mpr measurable_rootArray).comp (Matrix.measurable_of _ _ ℂ))

theorem schurEnergy_zero_source {n k : ℕ} (z : Fin k → ℂ) (U : Frame n k) :
    schurEnergy 0 z U = ∑ i, ‖z i‖^2 := by
  unfold schurEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem residualMean_empty {k : ℕ} (z : Fin k → ℂ) (h : ℂ → ℝ≥0∞) (M : Square 0) :
    residualMean z h M = 1 := by
  simp [residualMean, eigenvalues, Matrix.charpoly_isEmpty]

theorem schurAverage_empty_zero_source {k : ℕ} (z : Fin k → ℂ) (h : ℂ → ℝ≥0∞) :
    schurAverage (n := 0) 0 z h = ENNReal.ofReal (Real.exp (-(∑ i, ‖z i‖^2))) := by
  simp [schurAverage, schurEnergy_zero_source, residualMean_empty]

theorem orderedMean_full_zero_source (k : ℕ) (F : Multiset ℂ → ℝ≥0∞) :
    orderedMean (0 : Square (0+k)) k (fun z => F (ensemblePoints k z)) (fun _ => 1) =
      (k.factorial : ℝ≥0∞) * ∫⁻ G, F (matrixGinibrePoints k G) ∂matrixGinibre k := by
  rw [Nat.zero_add, orderedMean, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun G => ?_
  rw [zero_add]
  exact orderedSum_of_card_eq k _ F (fun _ => rfl) _ (by simp [card_eigenvalues])

theorem factorial_mul_lintegral_ensemble (k : ℕ) {g : (Fin k → ℂ) → ℝ≥0∞}
    (hg : Measurable g) :
    (k.factorial : ℝ≥0∞) * (∫⁻ z, g z ∂ensemble k) =
      ∫⁻ z, jac 0 z * g z * schurAverage (n := 0) 0 z (fun _ => 1) := by
  rw [ensemble, lintegral_withDensity_eq_lintegral_mul _
    (continuous_ensembleDensity k).measurable.ennreal_ofReal hg,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ensembleDensity, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.mul_div_cancel
      (by positivity) (ENNReal.natCast_ne_top _), ofReal_truncCorr_eq_jac,
    schurAverage_empty_zero_source, mul_right_comm]

/-- Equality of the unordered laws on every nonnegative observable measurable
in the labelled coordinates. The observable may take the value infinity. -/
theorem lintegral_matrixGinibrePoints (k : ℕ) {F : Multiset ℂ → ℝ≥0∞}
    (hF : Measurable fun z => F (ensemblePoints k z)) :
    (∫⁻ G, F (matrixGinibrePoints k G) ∂matrixGinibre k) =
      ∫⁻ z, F (ensemblePoints k z) ∂ensemble k := by
  apply (ENNReal.mul_right_inj (a := k.factorial) (by positivity)
    (ENNReal.natCast_ne_top _)).mp
  rw [← orderedMean_full_zero_source, factorial_mul_lintegral_ensemble k hF]
  exact partial_schur (n := 0) 0 hF measurable_const

variable {f : ℂ → ℝ}

theorem integral_matrixGinibre_laplace (m : ℕ) (tf : Test f) :
    (∫ G, laplace f (matrixGinibrePoints m G) ∂matrixGinibre m) =
      ∫ z, laplace f (ensemblePoints m z) ∂ensemble m := by
  have hm : Measurable fun G => laplace f (matrixGinibrePoints m G) :=
    (measurable_matrixGinibre_statistic m f tf).neg.exp
  have hp (Z : Multiset ℂ) : 0 ≤ laplace f Z := (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun G => hp (matrixGinibrePoints m G))
      hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => hp (ensemblePoints m z))
      (measurable_ensemble_laplace m tf).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_matrixGinibrePoints m
    (F := fun Z => ENNReal.ofReal (laplace f Z)) (measurable_ensemble_laplace m tf).ennreal_ofReal)

theorem tendsto_matrixGinibre_laplace (tf : Test f) :
    Tendsto (fun m => ∫ G, laplace f (matrixGinibrePoints m G) ∂matrixGinibre m)
      atTop (𝓝 (ginibre f)) := by
  simp_rw [fun m => integral_matrixGinibre_laplace m tf]
  exact tendsto_ensemble_laplace tf

/-- The unscaled eigenvalues of matrices with iid standard circular complex
Gaussian entries converge in joint linear statistics to the plane Ginibre process. -/
theorem matrixGinibre_pointsLimit {P : ProbabilityMeasure Configuration} (hP : IsGinibre P) :
    PointsLimit matrixGinibre matrixGinibrePoints P := by
  apply pointsLimit_of_laplace measurable_matrixGinibre_statistic
  intro f tf hf
  rw [hP f tf hf]
  exact tendsto_matrixGinibre_laplace tf

theorem exists_matrixGinibre_pointsLimit :
    ∃ P : ProbabilityMeasure Configuration, IsGinibre P ∧
      PointsLimit matrixGinibre matrixGinibrePoints P := by
  obtain ⟨P, hP, _⟩ := exists_ginibre_pointsLimit
  exact ⟨P, hP, matrixGinibre_pointsLimit hP⟩

end SparseEdge.Bulk
