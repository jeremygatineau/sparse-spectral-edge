module

public import SparseEdge.Eigen.Projector
public import SparseEdge.Eigen.Velocity

@[expose] public section


/-! # Response to independent circular Gaussian entries on a matched list -/

open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen.Velocity
open MicroLaw
variable {N I : Type*} [Fintype N] [DecidableEq N]

/-- Two independent real coordinates per matrix entry. -/
def noise (g : (N × N) × Bool → ℝ) : Matrix N N ℂ :=
  of fun i j => (g ((j,i),true) * Complex.I + g ((j,i),false)) / (Real.sqrt 2 : ℂ)

def rows (Q : Matrix N N ℂ) (z : I → ℂ) (s : ℂ) : Matrix I (N × N) ℂ :=
  of fun i k => s * projector Q 1 (z i) k.1 k.2

theorem draw_velocity (Q : Matrix N N ℂ) (z : I → ℂ) (s : ℂ) (g : (N × N) × Bool → ℝ) :
    draw (circular (rows Q z s)) g = fun i => s * velocity Q (noise g) (z i) := by
  funext i
  simp only [draw, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, circular,
    rows, of_apply, velocity, trace, diag_apply, Matrix.mul_apply, noise, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

theorem rows_gram (Q : Matrix N N ℂ) (z : I → ℂ) (s : ℂ) :
    rows Q z s * (rows Q z s)ᴴ =
      of fun i j => s * conj s * overlap Q 1 (z i) (z j) := by
  ext i j
  simp only [rows, Matrix.mul_apply, Fintype.sum_prod_type, of_apply, conjTranspose_apply,
    Complex.star_def, map_mul, overlap, trace, diag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem velocity_moments (Q : Matrix N N ℂ) (z : I → ℂ) (s : ℂ) (i j : I) :
    (∫ g, (s * velocity Q (noise g) (z i)) * conj (s * velocity Q (noise g) (z j))
      ∂std ((N × N) × Bool)) = s * conj s * overlap Q 1 (z i) (z j) ∧
    (∫ g, (s * velocity Q (noise g) (z i)) * (s * velocity Q (noise g) (z j))
      ∂std ((N × N) × Bool)) = 0 := by
  constructor
  · simpa only [draw_velocity, circular_cov, rows_gram, of_apply] using
      covariance (circular (rows Q z s)) i j
  · simpa only [draw_velocity, circular_rel, Matrix.zero_apply] using
      relation (circular (rows Q z s)) i j

theorem velocity_law [Fintype I] [DecidableEq I] (Q : Matrix N N ℂ) (z : I → ℂ) (s : ℂ) :
    (std ((N × N) × Bool)).map (fun g i => s * velocity Q (noise g) (z i)) =
      (std (I × Bool)).map (draw (circular (root
        (of fun i j => s * conj s * overlap Q 1 (z i) (z j))))) := by
  simpa only [funext (draw_velocity Q z s), rows_gram] using gram_law (rows Q z s)

end SparseEdge.Eigen.Velocity
