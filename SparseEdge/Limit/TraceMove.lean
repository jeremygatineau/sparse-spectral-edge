module

public import SparseEdge.Limit.Inverse

@[expose] public section


/-! # The regularized count as a function of the inverse

The two resolvent factors in a difference of counts are contractions.
This gives a bound in Frobenius norm with no dimension factor. -/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Resolvent Nearby Eigen

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {b : ℝ}

private def residual (b : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :=
  1 - ((b^2 : ℝ) : ℂ) • K b A

private lemma residual_star (b : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (residual b A)ᴴ = residual b A := by
  simp [residual, K_star]

private lemma residual_left (hb : 0 < b) (ha : A.det ≠ 0) :
    residual b A * (A⁻¹ * (A⁻¹)ᴴ) = K b A := by
  have e := K_gram hb A
  rw [Resolvent.gram, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at e
  have i := mul_nonsing_inv A (isUnit_iff_ne_zero.2 ha)
  rw [residual, ← eq_sub_of_add_eq e, ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc, ← conjTranspose_mul, i, nonsing_inv_mul A (isUnit_iff_ne_zero.2 ha), conjTranspose_one, Matrix.mul_one]

private lemma residual_right (hb : 0 < b) (ha : A.det ≠ 0) :
    A⁻¹ * (A⁻¹)ᴴ * residual b A = K b A := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, residual_star, K_star] using
    congrArg Matrix.conjTranspose (residual_left hb ha)

private lemma contract (hb : 0 < b) (ha : A.det ≠ 0) (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖residual b A * X‖ ≤ ‖X‖ := by
  let Y := residual b A * X
  have e : Y + ((b^2 : ℝ) : ℂ) • (A⁻¹ * (A⁻¹)ᴴ * Y) = X := by
    unfold Y
    rw [← Matrix.mul_assoc, residual_right hb ha, residual, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, sub_add_cancel]
  have eq : ‖Y‖^2 + b^2 * ‖(A⁻¹)ᴴ * Y‖^2 = (Yᴴ * X).trace.re := by
    conv_rhs => rw [← e]
    rw [trace_frobenius, trace_frobenius, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, conjTranspose_mul (A⁻¹)ᴴ Y, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have le := (Complex.re_le_norm _).trans (trace_le Yᴴ Xᴴ)
  rw [conjTranspose_conjTranspose, frobenius_norm_conjTranspose, frobenius_norm_conjTranspose] at le
  change ‖Y‖ ≤ ‖X‖
  nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖(A⁻¹)ᴴ * Y‖), norm_nonneg X]

private lemma trace_term (hb : 0 < b) (ha : A.det ≠ 0) (hc : B.det ≠ 0)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖(residual b A * (X * Yᴴ) * residual b B).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have h := (trace_le (residual b A * X) (residual b B * Y)).trans
    (mul_le_mul (contract hb ha X) (contract hb hc Y) (norm_nonneg _) (norm_nonneg _))
  simpa only [conjTranspose_mul, residual_star, Matrix.mul_assoc] using h

/-- The count difference at two invertible matrices. -/
theorem reg_move (hb : 0 < b) (ha : A.det ≠ 0) (hc : B.det ≠ 0) :
    |reg b A - reg b B| ≤ b^2 * ((‖A⁻¹‖ + ‖B⁻¹‖) * ‖A⁻¹-B⁻¹‖) := by
  have e : K b A - K b B =
      residual b A * (A⁻¹ * (A⁻¹-B⁻¹)ᴴ) * residual b B +
      residual b A * ((A⁻¹-B⁻¹) * (B⁻¹)ᴴ) * residual b B := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
      sub_add_sub_cancel, Matrix.mul_sub, Matrix.sub_mul, residual_left hb ha,
      Matrix.mul_assoc (residual b A), residual_right hb hc]
    simp only [residual, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    abel
  rw [reg_trace hb, reg_trace hb, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg b),
    ← Complex.sub_re, ← trace_sub, e]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (sq_nonneg _)
  rw [trace_add, add_mul, mul_comm ‖B⁻¹‖]
  exact (norm_add_le _ _).trans (add_le_add (trace_term hb ha hc _ _) (trace_term hb ha hc _ _))

end SparseEdge.Limit
