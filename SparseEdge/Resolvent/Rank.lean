module

public import SparseEdge.Resolvent.Core

@[expose] public section


/-! # The regularized count under changes of small rank

If `Q'ᴴQ' = QᴴQ + u uᴴ`, then `reg η Q - 1 ≤ reg η Q' ≤ reg η Q`, whatever the size of `u` (`reg_rank_one`). This
is the Sherman–Morrison formula: with `w = K η Q u` the trace of `K` falls by `‖w‖²/(1 + uᴴw)`, and
`uᴴw = ‖Qw‖² + η²‖w‖²`. The following changes of the matrix are built from such steps.

* Setting `|L|` rows to zero increases the count by at most `|L|` (`reg_clear`). So a change of one row moves it by
  at most one (`reg_row`).
* Adding one vector to all rows moves it by at most one (`reg_shiftRows`). Indeed, write `Q = H + 1vᵀ`, where the
  columns of `H` have the sum zero. Then the Gram matrix is `HᴴH + n v̄vᵀ`, a change of rank one of a matrix that
  does not depend on `v`. This applies to the centering of a matrix with independent entries.
* Adding `|m|` rows and columns moves it by at most `|m|` (`reg_block_bound`), so deleting one vertex moves it by at
  most one (`reg_deleted`). -/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace SparseEdge.Resolvent

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {η : ℝ}

omit [DecidableEq n] in
lemma star_dotProduct_self (w : n → ℂ) : star w ⬝ᵥ w = ((∑ i, ‖w i‖^2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- **A change of rank one of the Gram matrix** lowers the count by a number between `0` and `1`. -/
theorem reg_rank_one (he : 0 < η) {Q Q' : Matrix n n ℂ} {u : n → ℂ} (h : Q'ᴴ*Q' = Qᴴ*Q+vecMulVec u (star u)) :
    reg η Q' ≤ reg η Q ∧ reg η Q ≤ reg η Q'+1 := by
  set w := K η Q *ᵥ u with hw
  have Sw : gram η Q *ᵥ w = u := by rw [hw, mulVec_mulVec, gram_K he, one_mulVec]
  have uK : star u ᵥ* K η Q = star w := by rw [hw, star_mulVec, K_star]
  set N : ℝ := ∑ i, ‖w i‖^2
  set r : ℝ := ∑ i, ‖(Q *ᵥ w) i‖^2
  have form : star u ⬝ᵥ w = ((r+η^2*N : ℝ) : ℂ) := by
    rw [← Sw, star_mulVec, show (gram η Q)ᴴ = gram η Q by simp [gram], ← dotProduct_mulVec, gram, add_mulVec,
      ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec _ Qᴴ, ← star_mulVec, smul_mulVec, one_mulVec, dotProduct_smul,
      star_dotProduct_self, star_dotProduct_self, smul_eq_mul]
    simp [N, r]
  have den : 0 < 1+(r+η^2*N) := by positivity
  have inv : K η Q' = K η Q-((1/(1+(r+η^2*N)) : ℝ) : ℂ) • vecMulVec w (star w) := by
    refine inv_eq_right_inv ?_
    have b : 1-((1/(1+(r+η^2*N)) : ℝ) : ℂ)*(1+((r+η^2*N : ℝ) : ℂ)) = 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, one_div_mul_cancel den.ne', sub_self]
    rw [show gram η Q' = gram η Q+vecMulVec u (star u) by rw [gram, gram, h]; abel, add_mul, mul_sub, mul_sub,
      gram_K he, mul_smul_comm, mul_smul_comm, mul_vecMulVec, Sw, vecMulVec_mul, uK, vecMulVec_mul_vecMulVec, form]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.smul_apply]
    linear_combination u i*star w j*b
  have e : reg η Q' = reg η Q-η^2*N/(1+(r+η^2*N)) := by
    rw [reg_trace he, reg_trace he, inv, trace_sub, trace_smul, trace_vecMulVec, dotProduct_comm, star_dotProduct_self,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    ring
  have b0 : 0 ≤ η^2*N/(1+(r+η^2*N)) := by positivity
  have b1 : η^2*N/(1+(r+η^2*N)) ≤ 1 := (div_le_one den).2 (by linarith [show 0 ≤ r by positivity])
  constructor <;> linarith

/-! ### Rows -/

/-- The matrix with the rows in `L` set to zero. -/
def clearRows (L : Finset n) (Q : Matrix n n ℂ) : Matrix n n ℂ := Matrix.of fun i j => if i ∈ L then 0 else Q i j

/-- Setting `|L|` rows to zero increases the count by at most `|L|`. -/
theorem reg_clear (he : 0 < η) (L : Finset n) (Q : Matrix n n ℂ) :
    reg η Q ≤ reg η (clearRows L Q) ∧ reg η (clearRows L Q) ≤ reg η Q+L.card := by
  induction L using Finset.induction_on with
  | empty => rw [show clearRows ∅ Q = Q by ext; simp [clearRows]]; simp
  | insert k L hk ih =>
    have gram : (clearRows L Q)ᴴ*clearRows L Q =
        (clearRows (insert k L) Q)ᴴ*clearRows (insert k L) Q+vecMulVec (star (Q k)) (star (star (Q k))) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, clearRows, of_apply,
        ← add_sum_erase _ _ (mem_univ k), hk, mem_insert_self, ite_true, ite_false, star_zero, zero_mul, zero_add,
        star_star, Pi.star_apply]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      simp [mem_insert, (mem_erase.1 hi).1]
    have r := reg_rank_one he gram
    rw [card_insert_of_notMem hk]
    push_cast
    constructor <;> linarith [ih.1, ih.2, r.1, r.2]

/-- A change of one row moves the count by at most one. -/
theorem reg_row (he : 0 < η) {Q Q' : Matrix n n ℂ} {k : n} (h : ∀ i, i ≠ k → Q i = Q' i) :
    |reg η Q-reg η Q'| ≤ 1 := by
  have e : clearRows {k} Q = clearRows {k} Q' := by
    ext i j
    by_cases hi : i = k
    · simp [clearRows, hi]
    · simp [clearRows, hi, h i hi]
  have a := reg_clear he {k} Q
  have b := reg_clear he {k} Q'
  rw [e] at a
  simp only [card_singleton, Nat.cast_one] at a b
  exact abs_sub_le_iff.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-- Add the vector `v` to every row. -/
def shiftRows (Q : Matrix n n ℂ) (v : n → ℂ) : Matrix n n ℂ := Matrix.of fun i j => Q i j+v j

/-- Adding one vector to all rows moves the count by at most one. -/
theorem reg_shiftRows (he : 0 < η) (Q : Matrix n n ℂ) (w : n → ℂ) : |reg η (shiftRows Q w)-reg η Q| ≤ 1 := by
  let v j := (∑ i, Q i j)/(Fintype.card n : ℂ)
  let H : Matrix n n ℂ := Matrix.of fun i j => Q i j-v j
  have h (j) : ∑ i, H i j = 0 := by
    have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨j⟩).ne'
    simp [H, v, mul_div_cancel₀ _ hn]
  have step (v : n → ℂ) : (shiftRows H v)ᴴ*shiftRows H v =
      Hᴴ*H+vecMulVec (fun i => (√(Fintype.card n : ℝ) : ℂ)*star (v i))
        (star fun i => (√(Fintype.card n : ℝ) : ℂ)*star (v i)) := by
    ext a b
    have l : ∑ i, star (H i a) = 0 := by rw [← star_sum, h, star_zero]
    have s : (√(Fintype.card n : ℝ):ℂ)^2 = Fintype.card n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [Matrix.mul_apply, conjTranspose_apply, shiftRows, of_apply, star_add, add_mul, mul_add,
      sum_add_distrib, ← sum_mul, ← mul_sum, h, l, zero_mul, mul_zero, add_zero, zero_add, sum_const, card_univ,
      nsmul_eq_mul, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, star_mul, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← s]; ring
  have a := reg_rank_one he (step (v+w))
  have b := reg_rank_one he (step v)
  rw [show shiftRows H (v+w) = shiftRows Q w by ext; simp [shiftRows, H]; ring] at a
  rw [show shiftRows H v = Q by ext; simp [shiftRows, H]] at b
  exact abs_sub_le_iff.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-! ### Rows and columns -/

/-- Each empty row and column adds one to the count. -/
lemma reg_zero_block (he : 0 < η) (Q : Matrix n n ℂ) :
    reg η (fromBlocks (0 : Matrix m m ℂ) 0 0 Q) = reg η Q+Fintype.card m := by
  have e0 : ((η^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (pow_pos he 2).ne'
  have k : K η (fromBlocks (0 : Matrix m m ℂ) 0 0 Q) = fromBlocks (((η^2:ℝ):ℂ)⁻¹ • 1) 0 0 (K η Q) := by
    refine inv_eq_right_inv ?_
    have g : gram η (fromBlocks (0 : Matrix m m ℂ) 0 0 Q) = fromBlocks (((η^2:ℝ):ℂ) • 1) 0 0 (gram η Q) := by
      simp [gram, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    rw [g, fromBlocks_multiply, gram_K he, ← fromBlocks_one, smul_mul_smul_comm, mul_inv_cancel₀ e0]
    simp
  have t : (K η (fromBlocks (0 : Matrix m m ℂ) 0 0 Q)).trace.re = Fintype.card m*(η^2)⁻¹+(K η Q).trace.re := by
    rw [k, ← Complex.ofReal_inv]
    simp [Matrix.trace, Fintype.sum_sum_type, -Complex.ofReal_inv, -Complex.ofReal_pow]
  rw [reg_trace he, reg_trace he, t]
  field_simp; ring

/-- Adding `|m|` rows and columns moves the count by at most `|m|`. -/
theorem reg_block_bound (he : 0 < η) (P : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    |reg η (fromBlocks P x y Q)-reg η Q| ≤ Fintype.card m := by
  let L : Finset (m ⊕ n) := univ.map Function.Embedding.inl
  have hL (P : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
      clearRows L (fromBlocks P x y Q) = fromBlocks 0 0 y Q := by
    ext (i | i) (j | j) <;> simp [clearRows, L]
  have a := reg_clear he L (fromBlocks P x y Q)
  have b := reg_clear he L (fromBlocks 0 0 y Q)ᴴ
  rw [reg_star he, fromBlocks_conjTranspose, hL, conjTranspose_zero, reg_zero_block he, reg_star he] at b
  rw [hL] at a
  have c : (L.card : ℝ) = Fintype.card m := by simp [L]
  rw [c] at a b
  exact abs_sub_le_iff.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

/-- The matrix without the vertex `k`. -/
abbrev deleted {n : ℕ} (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Q.submatrix k.succAbove k.succAbove

/-- Deleting one vertex moves the count by at most one. -/
theorem reg_deleted (he : 0 < η) {n : ℕ} (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    |reg η Q-reg η (deleted k Q)| ≤ 1 := by
  let e : Unit ⊕ Fin n ≃ Fin (n+1) :=
    (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' k).symm)
  have := reg_block_bound he (toBlocks₁₁ (Q.submatrix e e)) (toBlocks₁₂ (Q.submatrix e e))
    (toBlocks₂₁ (Q.submatrix e e)) (toBlocks₂₂ (Q.submatrix e e))
  rw [fromBlocks_toBlocks, reg_submatrix] at this
  convert this using 4
  · ext i j; simp [deleted, e, toBlocks₂₂]
  · simp

end SparseEdge.Resolvent
