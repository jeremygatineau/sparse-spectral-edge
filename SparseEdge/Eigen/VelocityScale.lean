module

public import SparseEdge.Eigen.VelocityProjector
public import SparseEdge.Eigen.ProjectorBranch

@[expose] public section


/-! # The fourth-root normalization of the infinitesimal velocities -/
open Matrix MeasureTheory
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen.Velocity
open MicroLaw

variable {N I : Type*} [Fintype N] [DecidableEq N]

lemma multiple {Q : Matrix N N ℂ} {w : ℂ} (h : 1 < (pencilZeros Q 1).count w)
    (W : Matrix N N ℂ) : velocity Q W w = 0 := by
  rw [velocity,projector_multiple one_ne_zero h,Matrix.zero_mul,Matrix.trace_zero]

/-- Use t = cn for the graph and t = m for the canonical circular matrix.
The matrix inside the continuous square root is the normalized overlap. -/
theorem normalized_law [Fintype I] [DecidableEq I] (Q : Matrix N N ℂ) (z : I → ℂ) (t : ℝ) :
    (std ((N × N) × Bool)).map (fun g i => velocity Q (noise g) (z i) / (√(√t):ℂ)) =
      (std (I × Bool)).map (draw (circular (root
        (of fun i j => overlap Q 1 (z i) (z j) / (√t:ℂ))))) := by
  have e : (√(√t):ℂ)⁻¹ * conj (√(√t):ℂ)⁻¹ = (√t:ℂ)⁻¹ := by
    rw [map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  simpa only [e,inv_mul_eq_div] using velocity_law Q z (√(√t):ℂ)⁻¹

end SparseEdge.Eigen.Velocity
