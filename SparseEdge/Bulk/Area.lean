module

public import SparseEdge.Bulk.AreaFiber
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section


/-! # Complex area formula for rational maps

The roots of a polynomial pencil enumerate the regular fibers off a finite
set of critical values. The formula keeps the full multiset on the left. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SparseEdge.Bulk
open Polynomial

private theorem pencil_fiber {P Q : ℂ[X]} (hc : IsCoprime P Q)
    (hw : derivative P * Q - P * derivative Q ≠ 0) (a : ℂ)
    (ha : a ∉ (fun z => P.eval z / Q.eval z) ''
      {z | (derivative P * Q - P * derivative Q).IsRoot z}) :
    (P - C a * Q).roots.Nodup ∧ ∀ z, z ∈ (P - C a * Q).roots ↔
      z ∈ ({z | Q.IsRoot z} ∪ {z | (derivative P * Q - P * derivative Q).IsRoot z})ᶜ ∧
      P.eval z / Q.eval z = a := by
  have hn : P - C a * Q ≠ 0 := by
    intro h
    apply hw
    rw [sub_eq_zero.mp h, derivative_C_mul]
    ring
  have fiber (z) : z ∈ (P - C a * Q).roots ↔
      z ∈ ({z | Q.IsRoot z} ∪ {z | (derivative P * Q - P * derivative Q).IsRoot z})ᶜ ∧
      P.eval z / Q.eval z = a := by
    rw [mem_roots hn, IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero]
    constructor
    · intro e
      have hq : Q.eval z ≠ 0 := by
        intro hz
        obtain ⟨u, v, h⟩ := hc
        have he := congrArg (eval z) h
        simp [e, hz] at he
      have eq := (div_eq_iff hq).mpr e
      exact ⟨fun h => h.elim hq (fun hz => ha ⟨z, hz, eq⟩), eq⟩
    · rintro ⟨hz, e⟩
      exact (div_eq_iff (show Q.eval z ≠ 0 from fun h => hz (Or.inl h))).mp e
  refine ⟨Multiset.nodup_iff_count_le_one.mpr fun z => ?_, fiber⟩
  rw [count_roots]
  refine le_of_not_gt fun h => ?_
  obtain ⟨hp, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
  have hz := ((fiber z).mp ((mem_roots hn).mpr hp)).1
  apply hz
  right
  simp only [mem_ofPred_eq, IsRoot.def, map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C,
    sub_eq_zero] at hp hd ⊢
  rw [hp, hd]
  ring

/-- The planar area formula for the pencil of a nonconstant reduced rational map.
Both integrals use Lebesgue area, with arbitrary nonnegative measurable weight. -/
theorem lintegral_roots_sub_C_mul {P Q : ℂ[X]} (hQ : Q ≠ 0) (hc : IsCoprime P Q)
    (hw : derivative P * Q - P * derivative Q ≠ 0)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a : ℂ, ((P - C a * Q).roots.map (fun z => F (a, z))).sum) =
      ∫⁻ z : ℂ, ENNReal.ofReal (‖deriv (fun x => P.eval x / Q.eval x) z‖^2) *
        F (P.eval z / Q.eval z, z) := by
  have crit := finite_setOfPred_isRoot hw
  have bad := (finite_setOfPred_isRoot hQ).union crit
  refine lintegral_fibers (f := fun x => P.eval x / Q.eval x)
    (r := fun a => (P - C a * Q).roots) bad.measurableSet.compl
    (bad.countable.ae_notMem volume) ?_ ?_ hF
  · intro z hz
    have hq : Q.eval z ≠ 0 := fun h => hz (Or.inl h)
    have hne : (derivative P * Q - P * derivative Q).eval z ≠ 0 :=
      fun h => hz (Or.inr h)
    rw [eval_sub, eval_mul, eval_mul] at hne
    have hd := (P.hasStrictDerivAt z).fun_div (Q.hasStrictDerivAt z) hq
    rw [hd.hasDerivAt.deriv]
    exact ⟨hd, div_ne_zero hne (pow_ne_zero _ hq)⟩
  · exact ((crit.image (fun z => P.eval z / Q.eval z)).countable.ae_notMem volume).mono
      (pencil_fiber hc hw)

end SparseEdge.Bulk
