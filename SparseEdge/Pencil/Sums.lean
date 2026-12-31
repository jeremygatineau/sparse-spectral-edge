module

public import SparseEdge.Pencil.Bounds

@[expose] public section


/-! # Words of direct sums

The Hermitization of a direct sum of two matrices is, up to the order of the indices, the direct sum `dsum` of the
Hermitizations. Words, traces and Frobenius norms are computed on each summand. A common factor of all letters M_q in a
word gives its power with the degree of the word as exponent. -/

open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw

variable {ι : Type} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The direct sum of two matrices of Hermitized size. -/
def dsum (X : Big n) (Y : Big m) : Big (n ⊕ m) :=
  (fromBlocks X 0 0 Y).submatrix (Equiv.sumSumSumComm n n m m).symm (Equiv.sumSumSumComm n n m m).symm

lemma dsum_mul (X X' : Big n) (Y Y' : Big m) : dsum X Y*dsum X' Y' = dsum (X*X') (Y*Y') := by
  rw [dsum, dsum, submatrix_mul_equiv, fromBlocks_multiply]; simp [dsum]

lemma dsum_smul (c : ℂ) (X : Big n) (Y : Big m) : c • dsum X Y = dsum (c • X) (c • Y) := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;> simp [dsum]

lemma dsum_neg (X : Big n) (Y : Big m) : -dsum X Y = dsum (-X) (-Y) := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;> simp [dsum]

lemma dsum_one : dsum (1 : Big n) (1 : Big m) = 1 := by simp [dsum]

lemma dsum_trace (X : Big n) (Y : Big m) : (dsum X Y).trace = X.trace+Y.trace := by
  rw [show X.trace+Y.trace = (fromBlocks X 0 0 Y).trace by simp [trace]]
  exact (Equiv.sumSumSumComm n n m m).symm.sum_comp fun i => fromBlocks X 0 0 Y i i

lemma dsum_norm (X : Big n) (Y : Big m) : ‖dsum X Y‖ ≤ ‖X‖+‖Y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have : ‖dsum X Y‖^2 = ‖X‖^2+‖Y‖^2 := by
    rw [frobenius_sq, frobenius_sq, frobenius_sq]
    simp only [Fintype.sum_sum_type, dsum, submatrix_apply]
    simp [sum_add_distrib]; ring
  nlinarith [norm_nonneg X, norm_nonneg Y]

lemma dsum_half (b : Bool) : dsum (half n b) (half m b) = half (n ⊕ m) b := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [dsum, half, diagonal_apply]

lemma dsum_herm (A : Matrix n n ℂ) (B : Matrix m m ℂ) : herm (fromBlocks A 0 0 B) = dsum (herm A) (herm B) := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;> simp [dsum, herm]

lemma ev_dsum (A : ι → Big n) (B : ι → Big m) (y : Word ι) :
    ev (fun q => dsum (A q) (B q)) y = dsum (ev A y) (ev B y) := by
  induction y with
  | nil => simp [dsum_one]
  | cons l y ih => cases l <;> simp [ih, dsum_mul, ← dsum_half]

lemma ev_smul (c : ℂ) (A : ι → Big n) (y : Word ι) : ev (fun q => c • A q) y = c^deg y • ev A y := by
  induction y with
  | nil => simp
  | cons l y ih => cases l <;> simp [ih, smul_smul, pow_succ, mul_comm]

end SparseEdge.Pencil
