module

public import SparseEdge.Eigen.Jensen
public import SparseEdge.Eigen.SoftCompact
public import SparseEdge.Nearby.DataZeros
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section


/-! # Moving the shift inside a zero-free disk

An integral bound on the regularized logarithm gives a dimension-free bound on
the inverse and its Lipschitz constant. The slope of the pencil can grow. -/

open MeasureTheory Filter Topology Metric Set Matrix
open scoped Real Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby

variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} {l u : ℂ} {r M ρ : ℝ}

/-- On a disk of radius 2r around u, bound the inverse using a further margin r. -/
lemma inverse_disk (hl : l ≠ 0) (hr : 0 < r) (hu : ‖u‖ + 2*r ≤ ρ)
    (far : ∀ z ∈ pencilZeros Q l, 3*r ≤ ‖z-u‖)
    (mass : ∫ x in closedBall 0 (ρ+r), pencilPot 1 Q l x ≤ M) :
    ∀ w ∈ closedBall u (2*r), (pencil Q l w).det ≠ 0 ∧
      ‖(pencil Q l w)⁻¹‖ ≤ Real.exp (Real.exp 4/r^2*M/kerMass) := by
  intro w hw
  have d := mem_closedBall_iff_norm.1 hw
  have sep (z) (hz : z ∈ pencilZeros Q l) : r ≤ ‖z-w‖ := by
    linarith [far z hz, norm_sub_le_norm_sub_add_norm_sub z w u]
  have det : (pencil Q l w).det ≠ 0 := fun h => by
    have := sep w ((mem_pencilZeros hl Q w).2 h)
    simp only [sub_self, norm_zero] at this
    linarith
  have b := zero_free_value (girko_pencil one_pos hl Q) hr mass
    (show ‖w‖ ≤ ρ by linarith [norm_sub_norm_le w u]) sep (pencilPot_continuousAt one_pos Q det)
  rw [pencilPot_eq _ det] at b
  refine ⟨det, le_of_sq_le_sq ?_ (Real.exp_pos _).le⟩
  rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  exact (le_add_of_nonneg_left zero_le_one).trans ((le_regLog det).trans (Real.exp_le_exp.2 (by linarith)))

/-- Cauchy's estimate for the matrix inverse in Frobenius norm. -/
lemma inverse_move (hr : 0 < r)
    (bound : ∀ w ∈ closedBall u (2*r), (pencil Q l w).det ≠ 0 ∧ ‖(pencil Q l w)⁻¹‖ ≤ M)
    {v : ℂ} (hv : ‖v-u‖ ≤ r) :
    ‖(pencil Q l v)⁻¹-(pencil Q l u)⁻¹‖ ≤ M/r*‖v-u‖ := by
  let J := fun w => (pencil Q l w)⁻¹
  have diff (w) (hw : w ∈ closedBall u (2*r)) : DifferentiableAt ℂ J w :=
    (inverse_deriv (bound w hw).1).differentiableAt
  refine (convex_closedBall u r).norm_image_sub_le_of_norm_deriv_le (f := J)
    (fun w hw => diff w (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hw)) ?_
    (mem_closedBall_self hr.le) (mem_closedBall_iff_norm.2 hv)
  intro w hw
  have sub : closedBall w r ⊆ closedBall u (2*r) := by
    intro x hx
    rw [mem_closedBall] at *
    linarith [dist_triangle x w u]
  have h : DifferentiableOn ℂ J (closedBall w r) :=
    fun x hx => (diff x (sub hx)).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (h.diffContOnCl_ball Subset.rfl) fun x hx => (bound x (sub (sphere_subset_closedBall hx))).2

end SparseEdge.Limit
