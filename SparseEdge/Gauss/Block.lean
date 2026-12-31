module

public import Mathlib.Probability.Independence.Integration
public import SparseEdge.Resolvent.Minor
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Adding rows and columns to a matrix

Rows x and columns y are added to a matrix Q for each index in m, with the diagonal entries u/(β sᵢ) and noise of size
√u. By the Schur complement (`reg_block`) the regularized count `reg η Q` changes by `incr`, a rational function of
β D W₁ D and β D W₂ D, where W₁ = `form₁` and W₂ = `form₂` are quadratic forms in the added rows and columns and
D = `sideRatio s` is diagonal. It is regular at β = 0 because the leading matrix is `herm 1`. For all sizes of the forms the
change is at most |m| (`Resolvent.reg_block_bound`). -/
open Matrix Finset
noncomputable section
namespace SparseEdge.MicroLaw
open Resolvent

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {η : ℝ}

/-- The reordering which puts the added indices first. -/
def order (m n : Type*) : (m ⊕ m) ⊕ (n ⊕ n) ≃ (m ⊕ n) ⊕ (m ⊕ n) := Equiv.sumSumSumComm m m n n

/-- The incident rows of the Hermitization. -/
def rows (x : Matrix m n ℂ) (y : Matrix n m ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℂ := fromBlocks 0 x yᴴ 0

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma herm_order (P : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    (herm (fromBlocks P x y Q)).submatrix (order m n) (order m n)
      = fromBlocks (herm P) (rows x y) (rows x y)ᴴ (herm Q) := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [herm, rows, order, fromBlocks_conjTranspose]

/-- The first matrix of quadratic forms. -/
def form₁ (η u : ℝ) (z : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  ((√u)⁻¹ : ℂ) • herm z - (η*Complex.I/u : ℂ) • 1 - rows x y*res η Q*(rows x y)ᴴ
/-- The second matrix of quadratic forms. -/
def form₂ (η u : ℝ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  (u⁻¹ : ℂ) • 1 + rows x y*(res η Q*res η Q)*(rows x y)ᴴ

/-- The increment as a function of the two weighted forms. -/
def incr (η : ℝ) (w₁ w₂ : Matrix (m ⊕ m) (m ⊕ m) ℂ) : ℝ :=
  η/2*(((herm 1 + w₁)⁻¹*w₂).trace).im

/-- The diagonal matrix (s,1), which removes the ratios of the added diagonal entries. -/
def sideRatio (s : m → ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℂ := diagonal (Sum.elim (fun i => (s i:ℂ)) 1)

/-- **The count after adding the rows and columns of m** with the diagonal entries u/(β sᵢ) and noise of size √u. -/
theorem reg_block (he : 0 < η) {u β : ℝ} (hu : 0 < u) (hβ : β ≠ 0) {s : m → ℝ} (hs : ∀ i, 0 < s i) (z : Matrix m m ℂ)
    (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    reg η (fromBlocks (diagonal (fun i => ((u/(β*s i) : ℝ) : ℂ)) + (√u:ℂ) • z) ((√u:ℂ) • x) ((√u:ℂ) • y) Q)
      = reg η Q + incr η ((β:ℂ) • (sideRatio s*form₁ η u z x y Q*sideRatio s))
        ((β:ℂ) • (sideRatio s*form₂ η u x y Q*sideRatio s)) := by
  have u0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have b0 : (β:ℂ) ≠ 0 := by exact_mod_cast hβ
  have s0 : ∀ i, (s i:ℂ) ≠ 0 := fun i => by exact_mod_cast (hs i).ne'
  have r0 : (√u:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hu).ne'
  have rr : (√u:ℂ)*(√u:ℂ) = u := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu.le]
  have k0 : (u/β:ℂ) ≠ 0 := div_ne_zero u0 b0
  set P : Matrix m m ℂ := diagonal (fun i => ((u/(β*s i) : ℝ) : ℂ)) + (√u:ℂ) • z
  -- the inverse of the matrix of the ratios
  let T : Matrix (m ⊕ m) (m ⊕ m) ℂ := diagonal (Sum.elim (fun i => (s i:ℂ)⁻¹) 1)
  have TD : T*sideRatio s = 1 := by
    rw [sideRatio, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext (i | i) <;> simp [s0]
  have DT : sideRatio s*T = 1 := by
    rw [sideRatio, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext (i | i) <;> simp [s0]
  have Ti : T⁻¹ = sideRatio s := inv_eq_right_inv TD
  have sand : ∀ M, T*(sideRatio s*M*sideRatio s)*T = M := fun M => by
    rw [show T*(sideRatio s*M*sideRatio s)*T = (T*sideRatio s)*M*(sideRatio s*T) by simp only [Matrix.mul_assoc], TD, DT,
      Matrix.one_mul, Matrix.mul_one]
  have er : rows ((√u:ℂ) • x) ((√u:ℂ) • y) = (√u:ℂ) • rows x y := by
    ext (i | i) (j | j) <;> simp [rows]
  have hP : herm P = (u/β:ℂ) • (T*herm 1*T) + (√u:ℂ) • herm z := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;>
      simp [herm, P, T, h, div_eq_mul_inv, mul_assoc, mul_comm (β:ℂ)⁻¹]
  have iu := (G_fromBlocks (V := rows ((√u:ℂ) • x) ((√u:ℂ) • y)) (herm_isHermitian P) (herm_isHermitian Q) he).1
  have V2 : ∀ M : Matrix (n ⊕ n) (n ⊕ n) ℂ, rows ((√u:ℂ) • x) ((√u:ℂ) • y)*M*(rows ((√u:ℂ) • x) ((√u:ℂ) • y))ᴴ
      = (u:ℂ) • (rows x y*M*(rows x y)ᴴ) := fun M => by
    simp only [er, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, rr]
  have cu : (u/β:ℂ)*(β*(√u:ℂ)⁻¹) = √u := by rw [← rr]; field_simp
  set A := herm 1+(β:ℂ) • (sideRatio s*form₁ η u z x y Q*sideRatio s)
  have S : shift (herm P) η-rows ((√u:ℂ) • x) ((√u:ℂ) • y)*G (herm Q) η*(rows ((√u:ℂ) • x) ((√u:ℂ) • y))ᴴ
      = (u/β:ℂ) • (T*A*T) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sand, V2, shift, hP, form₁, res, smul_add,
      smul_smul, smul_sub, smul_sub, smul_smul, smul_smul, mul_assoc (u/β:ℂ) β (√u:ℂ)⁻¹, cu,
      show (u/β:ℂ)*β = u by field_simp, show (u:ℂ)*(η*Complex.I/u) = η*Complex.I by field_simp]
    abel
  have R : 1+rows ((√u:ℂ) • x) ((√u:ℂ) • y)*(G (herm Q) η*G (herm Q) η)*(rows ((√u:ℂ) • x) ((√u:ℂ) • y))ᴴ
      = (u:ℂ) • form₂ η u x y Q := by
    rw [V2, form₂, smul_add, smul_smul, mul_inv_cancel₀ u0, one_smul]; rfl
  have I : ((u/β:ℂ) • (T*A*T))⁻¹ = (u/β:ℂ)⁻¹ • (sideRatio s*A⁻¹*sideRatio s) := by
    rw [S, det_smul] at iu
    refine (Matrix.inv_smul' (T*A*T) (Units.mk0 _ k0) (isUnit_of_mul_isUnit_right iu)).trans ?_
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Ti, ← Matrix.mul_assoc]; rfl
  have tr : (res η (fromBlocks P ((√u:ℂ) • x) ((√u:ℂ) • y) Q)).trace = (res η Q).trace
      +(A⁻¹*((β:ℂ) • (sideRatio s*form₂ η u x y Q*sideRatio s))).trace := by
    rw [show (res η (fromBlocks P ((√u:ℂ) • x) ((√u:ℂ) • y) Q)).trace = _ from
      ((order m n).sum_comp fun i => G (herm _) η i i).symm]
    change ((G (herm _) η).submatrix (order m n) (order m n)).trace = _
    rw [← G_submatrix, herm_order, trace_G_fromBlocks (herm_isHermitian P) (herm_isHermitian Q) he, S, R, I,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, show (u/β:ℂ)⁻¹*u = β by field_simp, trace_smul,
      trace_smul, show sideRatio s*A⁻¹*sideRatio s*form₂ η u x y Q = sideRatio s*(A⁻¹*(sideRatio s*form₂ η u x y Q)) by
        simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc A⁻¹]; rfl
  rw [reg, tr, Complex.add_im, mul_add]; rfl

end SparseEdge.MicroLaw
