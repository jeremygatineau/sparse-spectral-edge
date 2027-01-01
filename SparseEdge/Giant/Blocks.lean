module

public import SparseEdge.Giant.Dim

@[expose] public section


/-! # The inverse and the outer block

Let X be the inverse of M and let O be a set of indices with M_ij = 0 for i ∈ O, j ∉ O. So M is block triangular. Then
X[O,O] is the inverse of M[O,O], and the rows of O in X vanish outside O (`outer_block`).

All blocks are matrices of full size with zeros outside the block. `block J M` is the inverse of M[J,J] as a function of
these entries alone. -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Giant
variable {n : ℕ}

/-! ### The algebra of the blocks -/
section ring
variable {R : Type*} [Ring R] {P Q M X : R}

/-- A right inverse on a block, completed by the identity. -/
lemma ring_complete (i : P*P = P) (h : P*M*P*(P*X*P) = P) : (P*M*P+(1-P))*(P*X*P+(1-P)) = 1 := by
  have i' (Y : R) : P*(P*Y) = P*Y := by rw [← mul_assoc, i]
  simp only [mul_assoc, i'] at h
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, i, i', h]
  abel

/-- A left inverse on a block which is completed by the identity. -/
lemma ring_restrict (i : P*P = P) (h : (P*X*P+(1-P))*(P*M*P+(1-P)) = 1) : P*X*P*(P*M*P) = P := by
  have i' (Y : R) : P*(P*Y) = P*Y := by rw [← mul_assoc, i]
  have := congrArg (fun Y => P*Y*P) h
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, i, i'] at this ⊢
  simpa using this

/-- The first block of a triangular matrix. -/
lemma ring_first (i : P*P = P) (c : P*M = P*M*P) (h : M*X = 1) : P*M*P*(P*X*P) = P := by
  calc _ = P*M*(P*P)*(X*P) := by simp only [mul_assoc]
    _ = P*(M*X)*P := by rw [i, ← c]; simp only [mul_assoc]
    _ = _ := by rw [h, mul_one, i]

lemma ring_first_row (i : P*P = P) (c : P*M = P*M*P) (h : M*X = 1) (l : P*X*P*(P*M*P) = P) : P*X = P*X*P := by
  calc P*X = P*X*P*(P*M*P)*X := by rw [l]
    _ = P*X*P*(P*(M*X)) := by rw [← c]; simp only [mul_assoc]
    _ = _ := by rw [h, mul_one, mul_assoc, i]

end ring

/-! ### Matrices -/

/-- The projection to the coordinates in J. -/
def ind (J : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => if i ∈ J then 1 else 0

/-- The inverse of the block M[J,J]. -/
def block (J : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ind J*(ind J*M*ind J+(1-ind J))⁻¹*ind J

variable {J O : Finset (Fin n)} {M X : Matrix (Fin n) (Fin n) ℂ}

lemma ind_mul_apply (i j : Fin n) : (ind J*M) i j = if i ∈ J then M i j else 0 := by simp [ind, diagonal_mul]
lemma mul_ind_apply (i j : Fin n) : (M*ind J) i j = if j ∈ J then M i j else 0 := by simp [ind, mul_diagonal]

lemma ind_mul_ind : ind J*ind J = ind J := by
  simp only [ind, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

lemma ind_disjoint (h : Disjoint J O) : ind J*ind O = 0 := by
  simp only [ind, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext i
  by_cases a : i ∈ J
  · simp [disjoint_left.1 h a]
  · simp [a]

lemma ind_conj : (ind J)ᴴ = ind J := by
  simp only [ind, diagonal_conjTranspose]; congr 1; ext i; simp only [Pi.star_apply]; split_ifs <;> simp

lemma block_left : ind J*block J M = block J M := by simp only [block, ← mul_assoc, ind_mul_ind]
lemma block_right : block J M*ind J = block J M := by simp only [block, mul_assoc, ind_mul_ind]

/-- The block depends only on the entries in J × J. -/
lemma block_congr {N : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i ∈ J, ∀ j ∈ J, M i j = N i j) : block J M = block J N := by
  have : ind J*M*ind J = ind J*N*ind J := by
    ext i j; simp only [mul_ind_apply, ind_mul_apply]
    split_ifs with a b
    · exact h i b j a
    · rfl
    · rfl
  rw [block, this, block]

/-- A right inverse on the block. -/
lemma block_eq (h : ind J*M*ind J*(ind J*X*ind J) = ind J) :
    block J M = ind J*X*ind J ∧ ind J*X*ind J*(ind J*M*ind J) = ind J := by
  have i := ind_mul_ind (J := J)
  have a := ring_complete i h
  refine ⟨?_, ring_restrict i (mul_eq_one_comm.1 a)⟩
  have i' (Y : Matrix (Fin n) (Fin n) ℂ) : ind J*(ind J*Y) = ind J*Y := by rw [← mul_assoc, i]
  rw [block, inv_eq_right_inv a]
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one, mul_assoc, i, i']
  simp

/-- The rows of O in M have their entries in O. -/
lemma ind_closed (hO : ∀ i ∈ O, ∀ j ∉ O, M i j = 0) : ind O*M = ind O*M*ind O := by
  ext i j; rw [mul_ind_apply, ind_mul_apply]
  by_cases a : i ∈ O <;> by_cases b : j ∈ O <;> simp [a, b]; exact hO i a j b

variable (hX : M*X = 1) (hO : ∀ i ∈ O, ∀ j ∉ O, M i j = 0)
include hX hO

/-- **The outer block.** -/
theorem outer_block : block O M = ind O*X*ind O ∧ ind O*X = ind O*X*ind O := by
  obtain ⟨a, b⟩ := block_eq (ring_first ind_mul_ind (ind_closed hO) hX)
  exact ⟨a, ring_first_row ind_mul_ind (ind_closed hO) hX b⟩

end SparseEdge.Giant
