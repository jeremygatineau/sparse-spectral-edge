module

public import SparseEdge.Bulk.MonomialMoment

@[expose] public section


/-! # Circular Gaussian integration in matrix coordinates

Coordinates of rectangular arrays use product area. Each independent entry
has density `π⁻¹ exp (-‖z‖²)` with respect to that area. -/

noncomputable section
open MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace SparseEdge.Bulk

lemma weight_sq (z : ℂ) : weight z ^ 2 = Real.exp (-‖z‖^2) / π := by
  rw [weight, div_pow, Real.sq_sqrt Real.pi_pos.le, sq, ← Real.exp_add,
    show -‖z‖^2 / 2 + -‖z‖^2 / 2 = -‖z‖^2 by ring]

lemma weight_integral : (∫ z : ℂ, weight z ^ 2) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa using integral_gaussian_moment 0 0

/-- Standard circular complex Gaussian distribution. -/
def circular : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (weight z ^ 2)

instance : IsProbabilityMeasure circular where
  measure_univ := by
    rw [circular, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
        (weight_integral.trans_ne one_ne_zero)) (.of_forall fun z => sq_nonneg (weight z)),
      weight_integral, ENNReal.ofReal_one]

/-- Independent standard circular coordinates. -/
abbrev gaussVec (ι : Type*) [Fintype ι] : Measure (ι → ℂ) := Measure.pi fun _ => circular

/-- An array of independent circular entries. Apply `Matrix.of` for the matrix. -/
abbrev gaussMat (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι → κ → ℂ) :=
  Measure.pi fun _ => gaussVec κ

lemma lintegral_circular {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂circular) = ∫⁻ z : ℂ, ENNReal.ofReal (weight z ^ 2) * f z :=
  lintegral_withDensity_eq_lintegral_mul volume (by unfold weight; fun_prop) hf

end SparseEdge.Bulk
