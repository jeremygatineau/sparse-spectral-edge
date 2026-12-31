module

public import Mathlib.Probability.Independence.Integration
public import SparseEdge.Tools.Size
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Expansion of the resolvent at one vertex

Let z be a shift close to the unit circle. The diagonal entry of the resolvent at a deleted vertex, and the change
of the trace, have the denominator Q = |z-e|²+P. Here e is the off-diagonal Schur parameter and P = AC ≥ 0 the
product of the diagonal ones. `reciprocal` expands 1/Q around 1/|z|² to first and second order in (e, P). The change
of the trace is `jump`, and `jump_bounds` gives its size and its linear part. The constants are numerical. -/
noncomputable section
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance

/-- The squared size of the two mixed errors and of the product AC. -/
def cost (e v : ℂ) (P : ℝ) : ℝ := ‖e‖^2+‖v‖^2+P^2

/-- The real part of a product is at most the product of the norms. -/
lemma re_conj_le (z v : ℂ) : |(conj z*v).re| ≤ ‖z‖*‖v‖ := by
  simpa using Complex.abs_re_le_norm (conj z*v)

lemma normSq_sub (z e : ℂ) : ‖z-e‖^2 = ‖z‖^2-2*(conj z*e).re+‖e‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

variable {z e v : ℂ} {P Θ : ℝ}

/-- The size of a shift close to the unit circle. -/
lemma unit_norm (hz : |‖z‖^2-1| ≤ 1/4) : ‖z‖ ≤ 9/8 ∧ 3/4 ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ 5/4 := by
  have := abs_le.mp hz
  exact ⟨by nlinarith [norm_nonneg z], by linarith, by linarith⟩

/-- The denominator at a regular vertex. -/
lemma denom (hz : |‖z‖^2-1| ≤ 1/4) (he : ‖e‖ ≤ 1/4) (hP : 0 ≤ P) :
    1/4 ≤ ‖z-e‖^2+P ∧ |‖z‖^2-(‖z-e‖^2+P)| ≤ 3*‖e‖+P := by
  obtain ⟨a,b,-⟩ := unit_norm hz
  have r := abs_le.mp (re_conj_le z e)
  have m := mul_le_mul_of_nonneg_right a (norm_nonneg e)
  rw [normSq_sub, abs_le]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg e]

/-- First and second order expansion of the reciprocal. -/
lemma reciprocal (hz : |‖z‖^2-1| ≤ 1/4) (he : ‖e‖ ≤ 1/4) (hP : 0 ≤ P) :
    |1/(‖z-e‖^2+P)-1/‖z‖^2| ≤ 16*(‖e‖+P) ∧
    |1/(‖z-e‖^2+P)-1/‖z‖^2-(2*(conj z*e).re-P)/(‖z‖^2)^2| ≤ 200*(‖e‖^2+P^2) := by
  obtain ⟨-,b,-⟩ := unit_norm hz
  obtain ⟨l,u⟩ := denom hz he hP
  have eq := normSq_sub z e
  set Q := ‖z-e‖^2+P with hQ
  set q := ‖z‖^2
  have q0 : 0 < q := by linarith
  have Q0 : 0 < Q := by linarith
  have i1 : |1/q| ≤ 4/3 := by rw [abs_of_pos (by positivity), div_le_iff₀ q0]; linarith
  have i2 : |1/Q| ≤ 4 := by rw [abs_of_pos (by positivity), div_le_iff₀ Q0]; linarith
  have e0 := norm_nonneg e
  constructor
  · rw [show 1/Q-1/q = (q-Q)*(1/q*(1/Q)) by field_simp]
    size; linarith
  · rw [show 1/Q-1/q-(2*(conj z*e).re-P)/q^2 = (q-Q)^2*((1/q)^2*(1/Q))-‖e‖^2*(1/q)^2 by
      rw [show 2*(conj z*e).re-P = (q-Q)+‖e‖^2 by rw [hQ, eq]; ring]; field_simp; ring]
    size
    nlinarith [sq_nonneg (‖e‖-P), sq_nonneg (3*‖e‖-P)]

/-- The normalized trace increment (Θ-Re((z-e)⁻v))/Q. -/
def jump (z e v : ℂ) (P Θ : ℝ) : ℝ := (Θ-(conj (z-e)*v).re)/(‖z-e‖^2+P)

/-- The size of the trace increment, and its linear part (Θ-Re(z⁻v))/|z|². -/
lemma jump_bounds (hz : |‖z‖^2-1| ≤ 1/4) (he : ‖e‖ ≤ 1/4) (hP : 0 ≤ P) (hΘ : |Θ| ≤ P) :
    |jump z e v P Θ| ≤ 6*(P+‖v‖) ∧
    |jump z e v P Θ-(Θ-(conj z*v).re)/‖z‖^2| ≤ 100*cost e v P := by
  obtain ⟨a,-,-⟩ := unit_norm hz
  have l := (denom hz he hP).1
  have R := (reciprocal hz he hP).1
  have r (w : ℂ) {c : ℝ} (hw : ‖w‖ ≤ c) : |(conj w*v).re| ≤ c*‖v‖ := (re_conj_le w v).trans (by gcongr)
  have r1 := r (z-e) ((norm_sub_le _ _).trans (add_le_add a he))
  have r2 := r z a
  have r3 := re_conj_le e v
  have s : (conj (z-e)*v).re = (conj z*v).re-(conj e*v).re := by rw [map_sub, sub_mul, Complex.sub_re]
  unfold jump
  set Q := ‖z-e‖^2+P
  have i2 : |1/Q| ≤ 4 := by rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]; linarith
  have v0 := norm_nonneg v
  constructor
  · rw [div_eq_mul_one_div]
    size; linarith
  · rw [show (Θ-(conj (z-e)*v).re)/Q-(Θ-(conj z*v).re)/‖z‖^2 =
        (Θ-(conj z*v).re)*(1/Q-1/‖z‖^2)+(conj e*v).re*(1/Q) by rw [s]; ring]
    size [hΘ]
    unfold cost
    nlinarith [sq_nonneg (‖e‖-‖v‖), sq_nonneg (‖e‖-P), sq_nonneg (‖v‖-P)]

end SparseEdge.MicroLaw.Balance
