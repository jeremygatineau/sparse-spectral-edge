module

public import SparseEdge.Limit.ClearedInverse
public import SparseEdge.Limit.ClearedKernel

@[expose] public section


open Matrix Metric Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Eigen

/-- On any prescribed inner bidisk the same deterministic bounds work in all
dimensions. The second coordinate of the kernel is the conjugate coordinate. -/
theorem cleared_compact {d : ℕ → ℕ} (Q : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (l : ℕ → ℂ) {R r M : ℝ} {k : ℕ} (hr : 0 < r) (gap : r < R)
    (hl : ∀ i, l i ≠ 0) (count : ∀ i, (localRoots (Q i) (l i) R).card ≤ k)
    (mass : ∀ i, ∫ x in closedBall 0 R, pencilPot 1 (Q i) (l i) x ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℂ → ℂ, AnalyticKernel r F ∧
      TendstoUniformlyOn (fun i x => gramKernel (clearedInverse (Q (φ i)) (l (φ i)) R) x.1 x.2)
        (fun x => F x.1 x.2) atTop (kernelDisk r) := by
  let a := (R-r)/(6*k+4)
  have ha : 0 < a := div_pos (sub_pos.mpr gap) (by positivity)
  have e : a*(6*k+4) = R-r := div_mul_cancel₀ _ (by positivity)
  have sep : r+a+k*(6*a)+3*a ≤ R := by linarith
  have lt : r+a < R := by linarith [show 0 ≤ (k:ℝ)*(6*a) by positivity]
  have hR := hr.trans gap
  refine gram_compact (fun i => clearedInverse (Q i) (l i) R) ha
    (show 0 ≤ clearedBound R a M k by unfold clearedBound; positivity)
    (fun i => (clearedInverse_diff _ _ _ (hl i)).mono (closedBall_subset_ball lt)) ?_
  intro i x hx
  exact cleared_bound (hl i) (by positivity) ha sep (count i) (mass i)
    (clearedInverse_diff _ _ _ (hl i)) (fun w _ => clearedInverse_eq _ _ _ (hl i) w) hx
end SparseEdge.Limit
