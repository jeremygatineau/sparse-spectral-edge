module

public import SparseEdge.Process.Space
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section


/-! # Vague tests from weighted configurations

In the compact coordinate x = 1/(1+s²), a compactly supported test of s
can be divided by x without a singularity. Cut off the inverse change of
variables beyond the support. This works even for clouds with mass at infinity.
-/

noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues

/-- Every vague test on the half-line is a weighted continuous test with
zero value at infinity. The same test works for every matrix size. -/
theorem vague_test {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ g : C(Interval, ℝ), g origin = 0 ∧
      ∀ {n : ℕ} (s : Fin n → ℝ), (∀ i, 0 ≤ s i) →
        (config s).integral g = ∑ i, f (s i) := by
  obtain ⟨B, hB⟩ := hs.isCompact.bddAbove
  let R := max B 0 + 1
  have r : 0 ≤ R := by unfold R; linarith [le_max_right B (0 : ℝ)]
  have outside (s : ℝ) (h : R ≤ s) : f s = 0 :=
    image_eq_zero_of_notMem_tsupport fun m => by
      unfold R at h
      linarith [le_max_left B (0 : ℝ), show s ≤ B from hB m]
  let x (y : Interval) := max (comp R) y.val
  have pos (y : Interval) : 0 < x y := lt_of_lt_of_le (comp_bounds R).1 (le_max_left _ _)
  have cx : Continuous x := continuous_const.max continuous_subtype_val
  let g : C(Interval, ℝ) := ⟨fun y => f (Real.sqrt ((x y)⁻¹ - 1)) / x y,
    (hf.comp (Real.continuous_sqrt.comp ((cx.inv₀ fun y => (pos y).ne').sub continuous_const))).div
      cx fun y => (pos y).ne'⟩
  have back (s : ℝ) (h : 0 ≤ s) : Real.sqrt ((comp s)⁻¹ - 1) = s := by
    simp [comp, Real.sqrt_sq h]
  have zero (y : Interval) (h : y.val ≤ comp R) : g y = 0 := by
    change f (Real.sqrt ((max (comp R) y.val)⁻¹ - 1)) / _ = 0
    rw [max_eq_left h, back R r, outside R le_rfl, zero_div]
  refine ⟨g, zero origin (comp_bounds R).1.le, ?_⟩
  intro n s hn
  rw [config_integral]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (s i) R with hi | hi
  · have e : comp R ≤ comp (s i) := by
      unfold comp
      have := hn i
      gcongr
    change comp (s i) * (f (Real.sqrt ((max (comp R) (comp (s i)))⁻¹ - 1)) /
      max (comp R) (comp (s i))) = _
    rw [max_eq_right e, back _ (hn i), mul_div_cancel₀ _ (comp_bounds _).1.ne']
  · have e : comp (s i) ≤ comp R := by
      unfold comp
      gcongr
    rw [zero _ e, mul_zero, outside _ hi]

end SparseEdge.MicroLaw.Process
