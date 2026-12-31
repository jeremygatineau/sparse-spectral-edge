module

public import SparseEdge.Gauss.Forms

@[expose] public section


/-! # The resolvent G = res κ P when one row of P changes

`row_update` is exact: the change r of the row i gives a sum of two products of rank one,

    G⁺ = G - (G e)(r G⁺) - (G rᴴ)(eᴴ G⁺),   e the unit vector of the upper index i.

All sizes come from the Ward identity: r G and G rᴴ have the same norm, and |r G yᴴ| ≤ κ ‖r G‖ ‖y G‖
(`low_col`, `low_form`). This bounds the change of a form y G J with any test matrix J (`form_change`) and of
the count (`reg_change`). The row i of P itself satisfies r G = eᴴ + iκ eᴴ G for r = P i (`own_row`). -/
open Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {n ι τ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype τ] {κ : ℝ}

/-- One row of a matrix. -/
def rowAt (X : Matrix ι τ ℂ) (a : ι) : Matrix Unit τ ℂ := X.submatrix (fun _ => a) id
/-- One column of a matrix. -/
def colAt (X : Matrix ι τ ℂ) (b : τ) : Matrix ι Unit ℂ := X.submatrix id fun _ => b
/-- A row on the lower copy. -/
def low (r : n → ℂ) : Matrix Unit (n ⊕ n) ℂ := of fun _ => Sum.elim 0 r
/-- The unit row of the upper index i. -/
def up (i : n) : Matrix Unit (n ⊕ n) ℂ := of fun _ => Sum.elim (Pi.single i 1) 0
/-- The matrix with the row r at i. -/
def rowAdd (i : n) (r : n → ℂ) : Matrix n n ℂ := of fun a j => if a = i then r j else 0

/-- The lower row of a difference. -/
lemma low_sub (r y : n → ℂ) : low (r-y) = low r-low y := by ext _ (a | a) <;> simp [low]

/-- The norm of a row. -/
lemma rowAt_sq (X : Matrix ι τ ℂ) (a : ι) : ‖rowAt X a‖^2 = ∑ b, ‖X a b‖^2 := by rw [frobenius_sq]; simp [rowAt]
lemma colAt_sq (X : Matrix ι τ ℂ) (b : τ) : ‖colAt X b‖^2 = ∑ a, ‖X a b‖^2 := by rw [frobenius_sq]; simp [colAt]
/-- The squares of the rows add up to the square of the matrix. -/
lemma sum_rowAt (X : Matrix ι τ ℂ) : ∑ a, ‖rowAt X a‖^2 = ‖X‖^2 := by
  rw [frobenius_sq]; exact sum_congr rfl fun a _ => rowAt_sq X a
/-- The squares of the columns add up to the square of the matrix. -/
lemma sum_colAt (X : Matrix ι τ ℂ) : ∑ b, ‖colAt X b‖^2 = ‖X‖^2 := by
  rw [frobenius_sq, sum_comm]; exact sum_congr rfl fun a _ => colAt_sq X a

/-- A row of a product. -/
lemma rowAt_mul (X : Matrix ι τ ℂ) {σ : Type*} [Fintype σ] (Y : Matrix τ σ ℂ) (a : ι) : rowAt (X*Y) a =
    rowAt X a*Y := by
  ext u b; simp [rowAt, Matrix.mul_apply]

/-- A block of a matrix has a smaller norm. -/
lemma norm_block_le {σ θ : Type*} [Fintype σ] [Fintype θ] (X : Matrix ι τ ℂ) {f : σ → ι} {g : θ → τ}
    (hf : Injective f) (hg : Injective g) : ‖X.submatrix f g‖ ≤ ‖X‖ := by
  have s : ∀ a, ∑ b, ‖X a (g b)‖^2 ≤ ∑ b, ‖X a b‖^2 := fun a => by
    simpa using sum_le_univ_sum_of_nonneg (s := univ.map ⟨g, hg⟩) fun b => sq_nonneg ‖X a b‖
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_sq, frobenius_sq]
  refine (sum_le_sum fun a _ => s (f a)).trans ?_
  simpa using sum_le_univ_sum_of_nonneg (s := univ.map ⟨f, hf⟩) (f := fun a => ∑ b, ‖X a b‖^2) fun a => by positivity

/-- The norm of a weighted matrix. -/
lemma weight_norm {c : ℝ} (hc : 0 ≤ c) (X : Matrix ι τ ℂ) : ‖(c:ℂ) • X‖ = c*‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

lemma herm_rowAdd (i : n) (r : n → ℂ) : herm (rowAdd i r) = (up i)ᴴ*low r+(low r)ᴴ*up i := by
  ext (a | a) (b | b) <;> by_cases h : a = i <;> by_cases h' : b = i <;>
    simp [herm, rowAdd, low, up, Matrix.mul_apply, h, h']

/-- **The exact change of the resolvent with one row.** -/
theorem row_update (hk : 0 < κ) (P : Matrix n n ℂ) (i : n) (r : n → ℂ) :
    res κ (P+rowAdd i r) = res κ P-(colAt (res κ P) (.inl i)*(low r*res κ (P+rowAdd i r))
      +res κ P*(low r)ᴴ*rowAt (res κ (P+rowAdd i r)) (.inl i)) := by
  have e1 : res κ P*(up i)ᴴ = colAt (res κ P) (.inl i) := by
    ext a u; simp [colAt, up, Matrix.mul_apply, Pi.single_apply]
  have e2 : up i*res κ (P+rowAdd i r) = rowAt (res κ (P+rowAdd i r)) (.inl i) := by
    ext u b; simp [rowAt, up, Matrix.mul_apply, Pi.single_apply]
  nth_rw 1 [res_add hk P (rowAdd i r)]
  rw [herm_rowAdd, ← e1, ← e2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- The change of G J. -/
lemma row_update_mul (hk : 0 < κ) (P : Matrix n n ℂ) (i : n) (r : n → ℂ) (J : Matrix (n ⊕ n) τ ℂ) :
    res κ (P+rowAdd i r)*J-res κ P*J = -(colAt (res κ P) (.inl i)*(low r*(res κ (P+rowAdd i r)*J))
      +res κ P*(low r)ᴴ*rowAt (res κ (P+rowAdd i r)*J) (.inl i)) := by
  nth_rw 1 [row_update hk P i r]
  rw [Matrix.sub_mul, Matrix.add_mul, rowAt_mul]
  simp only [Matrix.mul_assoc]; abel

section ward
variable (hk : 0 < κ) (P : Matrix n n ℂ)
include hk

/-- The rows of G and the columns of G have the same norms, the root of the diagonal. -/
lemma rowAt_diag (a : n ⊕ n) : κ*‖rowAt (res κ P) a‖^2 = (res κ P a a).im := by
  rw [rowAt_sq]; exact (Resolvent.ward (herm_isHermitian P) hk a).2
lemma colAt_diag (a : n ⊕ n) : κ*‖colAt (res κ P) a‖^2 = (res κ P a a).im := by
  rw [colAt_sq]; exact (Resolvent.ward (herm_isHermitian P) hk a).1
/-- A row and the column at the same index of the resolvent have the same norm. -/
lemma colAt_rowAt (a : n ⊕ n) : ‖colAt (res κ P) a‖ = ‖rowAt (res κ P) a‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (mul_left_cancel₀ hk.ne' ?_)
  rw [rowAt_diag hk, colAt_diag hk]

/-- r G and G rᴴ have the same norm. -/
lemma low_col (r : n → ℂ) : ‖res κ P*(low r)ᴴ‖ = ‖low r*res κ P‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (mul_left_cancel₀ hk.ne' ?_)
  have a := Resolvent.ward_col (herm_isHermitian P) hk (low r)ᴴ ()
  have b := Resolvent.ward_row (herm_isHermitian P) hk (low r)ᴴ ()
  rw [conjTranspose_conjTranspose] at a b
  rw [frobenius_sq, frobenius_sq, sum_comm]
  have := a.trans b.symm
  simp only [univ_unique, sum_singleton]
  exact this

/-- The energy of a row. -/
lemma low_energy (r : n → ℂ) : κ*‖res κ P*(low r)ᴴ‖^2 = ((low r*res κ P*(low r)ᴴ) () ()).im := by
  have a := Resolvent.ward_col (herm_isHermitian P) hk (low r)ᴴ ()
  rw [conjTranspose_conjTranspose] at a
  rw [frobenius_sq, sum_comm]
  simp only [univ_unique, sum_singleton]
  exact a

/-- On the lower copy G is iκ G Gᴴ. -/
lemma low_ward (r y : n → ℂ) : low r*res κ P*(low y)ᴴ = ((κ:ℂ)*Complex.I) • (low r*res κ P*(low y*res κ P)ᴴ) := by
  have z (B : Matrix n n ℂ) : low r*herm B*(low y)ᴴ = 0 := by
    ext u v; simp [low, herm, Matrix.mul_apply, Fintype.sum_sum_type]
  conv_lhs => rw [res_decompose hk P]
  simp only [Matrix.mul_add, Matrix.add_mul, z, add_zero, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    Matrix.mul_assoc]

/-- A form in two rows. -/
lemma low_form (r y : n → ℂ) : ‖low r*res κ P*(low y)ᴴ‖ ≤ κ*(‖low r*res κ P‖*‖low y*res κ P‖) := by
  rw [low_ward hk, norm_smul, show ‖((κ:ℂ)*Complex.I)‖ = κ by simp [abs_of_pos hk]]
  refine mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans_eq ?_) hk.le
  rw [Matrix.frobenius_norm_conjTranspose]

/-- **The change of the count.** -/
theorem reg_change (i : n) (r : n → ℂ) : |reg κ (P+rowAdd i r)-reg κ P| ≤
    κ/2*(‖rowAt (res κ P) (.inl i)‖*‖low r*res κ (P+rowAdd i r)‖+‖low r*res κ P‖*‖rowAt (res κ (P+rowAdd i r))
    (.inl i)‖) := by
  have tr (X : Matrix (n ⊕ n) Unit ℂ) (Y : Matrix Unit (n ⊕ n) ℂ) : ‖(X*Y).trace‖ ≤ ‖X‖*‖Y‖ := by
    rw [Matrix.trace_mul_comm, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, mul_comm]
    refine (?_ : _ ≤ ‖Y*X‖).trans (Matrix.frobenius_norm_mul _ _)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [frobenius_sq]; simp
  have e : reg κ (P+rowAdd i r)-reg κ P = κ/2*(-(colAt (res κ P) (.inl i)*(low r*res κ (P+rowAdd i r))
      +res κ P*(low r)ᴴ*rowAt (res κ (P+rowAdd i r)) (.inl i)).trace).im := by
    unfold reg
    nth_rw 1 [row_update hk P i r]
    rw [Matrix.trace_sub, Complex.sub_im, Complex.neg_im]; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (by positivity)
  rw [norm_neg, Matrix.trace_add]
  refine (norm_add_le _ _).trans (add_le_add ((tr _ _).trans_eq ?_) ((tr _ _).trans_eq ?_))
  · rw [colAt_rowAt hk]
  · rw [low_col hk]

/-- **The change of a form in the row y**, for any test J. -/
theorem form_change (i : n) (y r : n → ℂ) (J : Matrix (n ⊕ n) τ ℂ) :
    ‖low y*(res κ (P+rowAdd i r)*J)-low y*(res κ P*J)‖ ≤
      ‖low y*colAt (res κ P) (.inl i)‖*‖low r*(res κ (P+rowAdd i r)*J)‖
        +κ*(‖low y*res κ P‖*‖low r*res κ P‖)*‖rowAt (res κ (P+rowAdd i r)*J) (.inl i)‖ := by
  rw [← Matrix.mul_sub, row_update_mul hk, Matrix.mul_neg, norm_neg, Matrix.mul_add, ← Matrix.mul_assoc (low y),
    ← Matrix.mul_assoc (low y), ← Matrix.mul_assoc (low y) (res κ P)]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) ((Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (low_form hk P y r) (norm_nonneg _))))

/-- The equation of the row i, on the left of G. -/
lemma own_row (i : n) : low (P i)*res κ P = up i+((κ:ℂ)*Complex.I) • rowAt (res κ P) (.inl i) := by
  ext u b
  have h := congrFun (congrFun (res_right hk P) (.inl i)) b
  simp only [shift, Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_mul, one_mul, Matrix.smul_apply] at h
  have u' : up i u b = (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) (.inl i) b := by
    cases b <;> simp [up, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [Matrix.add_apply, Matrix.smul_apply, u', ← h, rowAt, submatrix_apply, id, sub_add_cancel]
  simp [low, herm, Matrix.mul_apply, Fintype.sum_sum_type]

end ward
end SparseEdge.MicroLaw.Replace.Decor
