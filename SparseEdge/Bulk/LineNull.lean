module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-! # Discarding exceptional algebraic sets in a matrix integral

Slice along lines through one point where the function does not vanish.
All these restrictions are nonzero univariate polynomials. Fubini gives
one nonzero dilation for which almost every direction avoids the zeros.
The inverse dilation and translation preserve null sets. -/

open MeasureTheory Filter Polynomial
namespace SparseEdge.Bulk

theorem ae_ne_of_line_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} (hf : Continuous f)
    (hp : ∀ x y, ∃ p : Polynomial ℂ, ∀ t : ℂ, f (x + t • y) = p.eval t)
    {w : E} (hw : f w ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  have := FiniteDimensional.trans ℝ ℂ E
  have h : ∀ᵐ y ∂μ, ∀ᵐ t : ℝ, f (w + t • y) ≠ 0 := by
    refine .of_forall fun y => ?_
    obtain ⟨p,hp⟩ := hp w y
    have hn : p ≠ 0 := fun e => hw (by simpa [e] using hp 0)
    refine ae_iff.mpr (measure_mono_null ?_
      ((p.roots.toFinset.finite_toSet.countable.preimage Complex.ofReal_injective).measure_zero volume))
    intro t ht
    have h0 : f (w + t • y) = 0 := by simpa using ht
    simpa [Set.mem_preimage, mem_roots hn, IsRoot.def, ← hp, Complex.coe_smul] using h0
  have S : MeasurableSet {p : E × ℝ | f (w + p.2 • p.1) ≠ 0} :=
    ((show Continuous (fun p : E × ℝ => f (w + p.2 • p.1)) by fun_prop).measurable
      (measurableSet_singleton 0)).compl
  have rev := (Measure.ae_ae_comm (p := fun y (t : ℝ) => f (w + t • y) ≠ 0) S).mp h
  obtain ⟨t,ht,good⟩ := ((Measure.ae_ne volume (0 : ℝ)).and rev).exists
  have hs := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht)).ae good
  filter_upwards [(quasiMeasurePreserving_add_left μ (-w)).ae hs] with x hx
  simpa [smul_inv_smul₀ ht] using hx

end SparseEdge.Bulk
