module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-! # Varying the first scalar entry in a partial Schur decomposition -/

noncomputable section
open Matrix Polynomial
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix with distinguished top left entry. -/
def marked (a : ℂ) (r c : ι → ℂ) (D : Matrix ι ι ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => r j)
    (Matrix.of fun i _ => c i) D

theorem marked_eval (a : ℂ) (r c : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ)
    (hz : D.charpoly.eval z ≠ 0) :
    (marked a r c D).charpoly.eval z =
      D.charpoly.eval z * (z - a - r ⬝ᵥ ((z • 1 - D)⁻¹ *ᵥ c)) := by
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hz
  let := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hz)
  have he : scalar (Unit ⊕ ι) z - marked a r c D = marked (z-a) (-r) (-c) (z • 1 - D) := by
    ext (i|i) (j|j) <;> simp [marked, smul_one_eq_diagonal, diagonal_apply]
  rw [eval_charpoly, he, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, marked,
    det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_unique (n := Unit), Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct, mulVec]

theorem marked_charpoly (a : ℂ) (r c : ι → ℂ) (D : Matrix ι ι ℂ) :
    (marked a r c D).charpoly = (marked 0 r c D).charpoly - C a * D.charpoly := by
  apply eq_of_infinite_eval_eq
  refine (finite_setOfPred_isRoot D.charpoly_monic.ne_zero).infinite_compl.mono ?_
  intro z hz
  change eval z _ = eval z _
  rw [eval_sub, eval_mul, eval_C, marked_eval _ _ _ _ _ hz, marked_eval _ _ _ _ _ hz]
  ring

theorem marked_ratio (r c : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ)
    (hz : D.charpoly.eval z ≠ 0) :
    (marked 0 r c D).charpoly.eval z / D.charpoly.eval z =
      z - r ⬝ᵥ ((z • 1 - D)⁻¹ *ᵥ c) := by
  rw [marked_eval _ _ _ _ _ hz, sub_zero, mul_div_cancel_left₀ _ hz]

theorem marked_ratio_mulVec (r x : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ)
    (hz : D.charpoly.eval z ≠ 0) :
    (marked 0 r ((z • 1 - D) *ᵥ x) D).charpoly.eval z / D.charpoly.eval z = z - r ⬝ᵥ x := by
  rw [marked_ratio _ _ _ _ hz, mulVec_mulVec]
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hz
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz), one_mulVec]

/-- The column is held fixed when taking the derivative. -/
theorem marked_deriv (r x : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ)
    (hz : D.charpoly.eval z ≠ 0) :
    deriv (fun w => (marked 0 r ((z • 1 - D) *ᵥ x) D).charpoly.eval w / D.charpoly.eval w) z *
      D.charpoly.eval z =
        (marked (z - r ⬝ᵥ x) r ((z • 1 - D) *ᵥ x) D).charpoly.derivative.eval z := by
  have h := marked_ratio_mulVec r x D z hz
  rw [marked_charpoly (z - r ⬝ᵥ x), derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_sub, eval_mul, eval_C, ← h, ((Polynomial.hasDerivAt _ z).fun_div
      (Polynomial.hasDerivAt _ z) hz).deriv]
  field_simp

theorem marked_mulVec (r x : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ) :
    marked (z - r ⬝ᵥ x) r ((z • 1 - D) *ᵥ x) D *ᵥ Sum.elim (1 : Unit → ℂ) x =
      z • Sum.elim (1 : Unit → ℂ) x := by
  rw [marked, fromBlocks_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  ext (i|i) <;> simp [mulVec, dotProduct]

theorem marked_hasEigenvector (r x : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ) :
    Module.End.HasEigenvector (marked (z - r ⬝ᵥ x) r ((z • 1 - D) *ᵥ x) D).toLin' z
      (Sum.elim (1 : Unit → ℂ) x) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (marked_mulVec r x D z), fun h => ?_⟩
  exact one_ne_zero (α := ℂ) (congrFun h (.inl ()))

theorem marked_wronskian_ne_zero (r c : ι → ℂ) (D : Matrix ι ι ℂ) :
    (marked 0 r c D).charpoly.derivative * D.charpoly -
      (marked 0 r c D).charpoly * D.charpoly.derivative ≠ 0 := by
  intro h
  have he := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp h)
  simp [leadingCoeff_mul, leadingCoeff_derivative, Matrix.charpoly_monic _ |>.leadingCoeff] at he

end SparseEdge.Bulk
