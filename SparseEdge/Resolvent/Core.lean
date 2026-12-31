module

public import Mathlib.Analysis.Matrix.PosDef
public import SparseEdge.Tools.Positivity

@[expose] public section


/-! # The resolvent of the Hermitization

Every spectral quantity of a square matrix `Q` in this library is a function of one resolvent at a point `iη`
with `η > 0`. This file defines it and proves the rules which are used everywhere.

| name | object |
|---|---|
| `gram η Q`, `K η Q` | the matrix `QᴴQ + η²` and its inverse |
| `shift H η`, `G H η` | the matrix `H - iη` and the resolvent `(H - iη)⁻¹` of a Hermitian matrix `H` |
| `herm Q`, `res η Q` | the Hermitization `[[0, Q], [Qᴴ, 0]]` and its resolvent `G (herm Q) η` |
| `imagDiag η Q j` | the diagonal entry `Im ⟨eⱼ, (herm Q - iη)⁻¹ eⱼ⟩` of the first half, written `Xⱼ` |
| `reg η Q` | the regularized count `(η/2) Im tr (res η Q)` of singular values below `η` |
| `normTrace N η Q` | the trace per vertex `reg η Q/(Nη) = N⁻¹ ∑ⱼ Xⱼ`, written `b` |
| `diagSq N η Q` | the mean square `N⁻¹ ∑ⱼ Xⱼ²` of the diagonal |

*Gram matrix.* One unitary change of basis diagonalizes `gram η Q` for all `η` (`exists_diagonal`). So it is
invertible, and the traces of the powers of `K` are sums over the eigenvalues of `QᴴQ`.

*Hermitian matrices.* `G H η = (H + iη) K η H`. The Ward identity `G - Gᴴ = 2iη GᴴG = 2iη GGᴴ` bounds all
entries by `1/η` (`entry_bound`) and makes the diagonal positive (`diagonal_pos`).

*Hermitization.* `res_blocks` expresses the four blocks of the resolvent through `K`:

    res η Q = [[iη K(Qᴴ), Q K(Q)], [Qᴴ K(Qᴴ), iη K(Q)]].

*Count.* `reg_eigen` says `reg η Q = ∑ᵢ η²/(λᵢ + η²)` with the eigenvalues `λᵢ` of `QᴴQ`. So the count is
nonnegative, increases with `η`, and is the same for `Q` and `Qᴴ`. -/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace SparseEdge.Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {η : ℝ}

/-- The regularized Gram matrix `QᴴQ + η²`. -/
def gram (η : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ := Qᴴ*Q+((η^2:ℝ):ℂ) • 1

/-- The Gram resolvent `(QᴴQ + η²)⁻¹`. -/
def K (η : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ := (gram η Q)⁻¹

/-- The matrix `H - iη`. -/
def shift (H : Matrix n n ℂ) (η : ℝ) : Matrix n n ℂ := H-((η:ℂ)*Complex.I) • 1

/-- The resolvent `(H - iη)⁻¹`. -/
def G (H : Matrix n n ℂ) (η : ℝ) : Matrix n n ℂ := (shift H η)⁻¹

/-- The Hermitization `[[0, Q], [Qᴴ, 0]]`. -/
def herm (Q : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 Q Qᴴ 0

/-- The resolvent `(H - iη)⁻¹` of the Hermitization `H` of `Q`. -/
def res (η : ℝ) (Q : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := G (herm Q) η

/-- The diagonal entries `Im ⟨eⱼ, (H - iη)⁻¹ eⱼ⟩` in the first half. -/
def imagDiag (η : ℝ) (Q : Matrix n n ℂ) (j : n) : ℝ := (res η Q (.inl j) (.inl j)).im

/-- The regularized count `(η/2) Im tr (H - iη)⁻¹`. -/
def reg (η : ℝ) (Q : Matrix n n ℂ) : ℝ := η/2*(res η Q).trace.im

/-- The trace per vertex `(2N)⁻¹ Im tr (H - iη)⁻¹`, with the normalization `N`. -/
def normTrace (N η : ℝ) (Q : Matrix n n ℂ) : ℝ := reg η Q/(N*η)

/-- The mean square of the diagonal entries in the first half, with the normalization `N`. -/
def diagSq (N η : ℝ) (Q : Matrix n n ℂ) : ℝ := (∑ j, imagDiag η Q j^2)/N

/-! ### The Gram matrix and its inverse -/

local notation:max "σ²" Q:max => IsHermitian.eigenvalues (isHermitian_conjTranspose_mul_self Q)

private lemma sq_nonneg (Q : Matrix n n ℂ) (i : n) : 0 ≤ σ² Q i := eigenvalues_conjTranspose_mul_self_nonneg Q i

/-- One unitary change of basis `φ` diagonalizes `gram η Q` for all `η`. -/
theorem exists_diagonal (Q : Matrix n n ℂ) : ∃ φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ,
    (∀ X, (φ X).trace = X.trace) ∧ (∀ X, (φ X).det = X.det) ∧
      ∀ η : ℝ, gram η Q = φ (diagonal fun i => ((σ² Q i+η^2 : ℝ) : ℂ)) := by
  set H := isHermitian_conjTranspose_mul_self Q
  let U := H.eigenvectorUnitary
  refine ⟨Unitary.conjStarAlgAut ℂ _ U, fun X => ?_, fun X => ?_, fun η => ?_⟩
  · rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  · rw [Unitary.conjStarAlgAut_apply, det_mul_right_comm, mem_unitaryGroup_iff.mp U.2, one_mul]
  · have : diagonal (fun i => ((H.eigenvalues i+η^2 : ℝ) : ℂ)) =
        diagonal (RCLike.ofReal ∘ H.eigenvalues)+((η^2:ℝ):ℂ) • 1 := by
      simp [← diagonal_one, ← diagonal_smul, diagonal_add]
    rw [this, map_add, map_smul, map_one, ← H.spectral_theorem, gram]

/-- The determinant of the Gram matrix as a product over the singular values. -/
theorem gram_det (η : ℝ) (Q : Matrix n n ℂ) : (gram η Q).det = ((∏ i, (σ² Q i+η^2) : ℝ) : ℂ) := by
  obtain ⟨φ, -, det, h⟩ := exists_diagonal Q
  rw [h, det, det_diagonal, Complex.ofReal_prod]

/-- The Gram resolvent is Hermitian. -/
lemma K_star (η : ℝ) (Q : Matrix n n ℂ) : (K η Q)ᴴ = K η Q := by
  simp [K, gram, conjTranspose_nonsing_inv]

section
variable (he : 0 < η) (Q : Matrix n n ℂ)
include he

private lemma gram_pos (i : n) : 0 < σ² Q i+η^2 := by have := sq_nonneg Q i; positivity

omit [DecidableEq n] in
/-- The Gram matrix is positive definite, also for singular `Q`. -/
lemma gram_posDef [DecidableEq n] : (gram η Q).PosDef :=
  PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self Q) (PosDef.one.smul (by exact_mod_cast pow_pos he 2))

lemma gram_unit : IsUnit (gram η Q).det := (Matrix.isUnit_iff_isUnit_det _).1 (gram_posDef he Q).isUnit

/-- `K` is the inverse of `gram`, also for singular `Q`. -/
lemma gram_K : gram η Q*K η Q = 1 := mul_nonsing_inv _ (gram_unit he Q)
lemma K_gram : K η Q*gram η Q = 1 := nonsing_inv_mul _ (gram_unit he Q)

/-- The traces of all powers of the Gram resolvent. -/
theorem K_trace_pow (j : ℕ) : (K η Q^j).trace = ((∑ i, (σ² Q i+η^2)⁻¹^j : ℝ) : ℂ) := by
  obtain ⟨φ, tr, -, h⟩ := exists_diagonal Q
  have k : K η Q = φ (diagonal fun i => (((σ² Q i+η^2)⁻¹ : ℝ) : ℂ)) := inv_eq_right_inv <| by
    have (i : n) : ((σ² Q i+η^2 : ℝ) : ℂ)*(((σ² Q i+η^2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (gram_pos he Q i).ne', Complex.ofReal_one]
    simp only [h, ← map_mul, diagonal_mul_diagonal, this, diagonal_one, map_one]
  rw [k, ← map_pow, tr, diagonal_pow, trace_diagonal]
  push_cast; rfl

/-- `K` passes through `Q`: `K(Qᴴ) Q = Q K(Q)`. -/
lemma K_push : K η Qᴴ*Q = Q*K η Q := by
  have comm : gram η Qᴴ*Q = Q*gram η Q := by simp [gram, mul_add, add_mul, Matrix.mul_assoc]
  calc K η Qᴴ*Q = K η Qᴴ*(Q*gram η Q)*K η Q := by simp only [Matrix.mul_assoc, gram_K he, mul_one]
    _ = Q*K η Q := by rw [← comm, ← Matrix.mul_assoc, K_gram he, one_mul]

/-- `QᴴQ K = 1 - η² K`. -/
theorem gram_split : Qᴴ*(Q*K η Q) = 1-((η^2:ℝ):ℂ) • K η Q := by
  refine eq_sub_of_add_eq ?_
  rw [← Matrix.mul_assoc, ← gram_K he Q, gram, add_mul, smul_mul_assoc, one_mul]

/-- The two Gram resolvents have the same trace. -/
lemma trace_K_star : (K η Qᴴ).trace = (K η Q).trace := by
  have a := congrArg trace (gram_split he Q)
  have b := congrArg trace (gram_split he Qᴴ)
  rw [conjTranspose_conjTranspose, ← K_push he Qᴴ, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_cycle, Matrix.mul_assoc, a] at b
  simpa [he.ne'] using b.symm

end

/-! ### The resolvent of a Hermitian matrix -/

section
variable {H : Matrix n n ℂ} (h : H.IsHermitian)

omit [Fintype n] in
include h in
lemma shift_star (η : ℝ) : (shift H η)ᴴ = H+((η:ℂ)*Complex.I) • 1 := by
  simp [shift, conjTranspose_sub, h.eq, conjTranspose_smul]

/-- A permutation of the indices. -/
lemma G_submatrix {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix n n ℂ) (e : m ≃ n) (η : ℝ) :
    G (H.submatrix e e) η = (G H η).submatrix e e := by
  rw [G, G, ← inv_submatrix_equiv]
  congr 1
  ext i j
  simp [shift, Matrix.one_apply, e.injective.eq_iff]

variable (he : 0 < η)
include h he

/-- `H - iη` is invertible. -/
lemma shift_unit : IsUnit (shift H η).det := isUnit_det_of_right_inverse (B := (shift H η)ᴴ*K η H) <| by
  have : shift H η*(shift H η)ᴴ = gram η H := by
    rw [shift_star h, shift, gram, h.eq, sub_mul, mul_add, mul_add, smul_mul_smul_comm, mul_mul_mul_comm,
      Complex.I_mul_I]
    simp [sq]; abel
  rw [← Matrix.mul_assoc, this, gram_K he]

lemma shift_G : shift H η*G H η = 1 := mul_nonsing_inv _ (shift_unit h he)
lemma G_shift : G H η*shift H η = 1 := nonsing_inv_mul _ (shift_unit h he)

/-- The adjoint of the resolvent is, up to the sign, the resolvent of `-H`. -/
lemma G_neg : G (-H) η = -(G H η)ᴴ := inv_eq_right_inv <| by
  rw [show shift (-H) η = -(shift H η)ᴴ by rw [shift_star h, shift]; abel, neg_mul_neg, ← conjTranspose_mul,
    G_shift h he, conjTranspose_one]

/-- **The Ward identity** `2iη GᴴG = 2iη GGᴴ = G - Gᴴ`. -/
theorem ward_mul : (2*(η:ℂ)*Complex.I) • ((G H η)ᴴ*G H η) = G H η-(G H η)ᴴ ∧
    (2*(η:ℂ)*Complex.I) • (G H η*(G H η)ᴴ) = G H η-(G H η)ᴴ := by
  have e : (2*(η:ℂ)*Complex.I) • 1 = (shift H η)ᴴ-shift H η := by
    rw [shift_star h, shift, add_sub_sub_cancel, ← add_smul]; ring_nf
  have l : (G H η)ᴴ*(shift H η)ᴴ = 1 := by rw [← conjTranspose_mul, shift_G h he, conjTranspose_one]
  have r : (shift H η)ᴴ*(G H η)ᴴ = 1 := by rw [← conjTranspose_mul, G_shift h he, conjTranspose_one]
  constructor
  · calc _ = (G H η)ᴴ*((2*(η:ℂ)*Complex.I) • 1)*G H η := by simp
      _ = _ := by rw [e, mul_sub, sub_mul, l, one_mul, Matrix.mul_assoc, shift_G h he, mul_one]
  · calc _ = G H η*((2*(η:ℂ)*Complex.I) • 1)*(G H η)ᴴ := by simp
      _ = _ := by rw [e, mul_sub, sub_mul, G_shift h he, one_mul, Matrix.mul_assoc, r, mul_one]

omit h he in
private lemma ward_im {m : Type*} {A : Matrix n n ℂ} (e : (2*(η:ℂ)*Complex.I) • A = G H η-(G H η)ᴴ)
    (J : Matrix n m ℂ) (i : m) : η*((Jᴴ*A*J) i i).re = ((Jᴴ*G H η*J) i i).im := by
  have := congrArg (fun M => ((Jᴴ*M*J) i i).im) e
  rw [Matrix.mul_sub, Matrix.sub_mul, show Jᴴ*(G H η)ᴴ*J = (Jᴴ*G H η*J)ᴴ by simp [Matrix.mul_assoc],
    Matrix.sub_apply, conjTranspose_apply] at this
  simp [Complex.mul_im, Complex.mul_re] at this
  linarith

/-- The Ward identity for a vector that enters from the right: a column of `J`. -/
theorem ward_col {m : Type*} (J : Matrix n m ℂ) (i : m) :
    η*(∑ j, ‖(G H η*J) j i‖^2) = ((Jᴴ*G H η*J) i i).im := by
  rw [← ward_im (ward_mul h he).1, show Jᴴ*((G H η)ᴴ*G H η)*J = (G H η*J)ᴴ*(G H η*J) by simp [Matrix.mul_assoc],
    Matrix.mul_apply, Complex.re_sum]
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The Ward identity for a vector that enters from the left: a row of `Jᴴ`. -/
theorem ward_row {m : Type*} (J : Matrix n m ℂ) (i : m) :
    η*(∑ j, ‖(Jᴴ*G H η) i j‖^2) = ((Jᴴ*G H η*J) i i).im := by
  rw [← ward_im (ward_mul h he).2, show Jᴴ*(G H η*(G H η)ᴴ)*J = Jᴴ*G H η*(Jᴴ*G H η)ᴴ by simp [Matrix.mul_assoc],
    Matrix.mul_apply, Complex.re_sum]
  simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The Ward identity for the columns and the rows of the resolvent. -/
theorem ward (k : n) : η*(∑ i, ‖G H η i k‖^2) = (G H η k k).im ∧ η*(∑ i, ‖G H η k i‖^2) = (G H η k k).im :=
  ⟨by simpa using ward_col h he 1 k, by simpa using ward_row h he 1 k⟩

/-- The Frobenius norm of the resolvent is the imaginary part of its trace. -/
theorem frobenius : η*(∑ k, ∑ i, ‖G H η i k‖^2) = (G H η).trace.im := by
  simp only [trace, diag_apply, Complex.im_sum, mul_sum, (ward h he _).1]

/-- The entries of the resolvent are at most `1/η`. -/
theorem entry_bound (i k : n) : ‖G H η i k‖ ≤ 1/η := by
  have w (i) : η*‖G H η i k‖^2 ≤ ‖G H η k k‖ :=
    (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖G H η i k‖^2) (fun _ _ => by positivity)
      (mem_univ i)) he.le).trans ((ward h he k).1.trans_le (Complex.im_le_norm _))
  have d : ‖G H η k k‖ ≤ 1/η := by
    rw [le_div_iff₀' he]
    by_contra! c
    nlinarith [w k, norm_nonneg (G H η k k)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, one_pow, sq η, ← div_div, le_div_iff₀' he]
  exact (w i).trans d

/-- The diagonal of the resolvent lies in the upper half plane. -/
theorem diagonal_pos (k : n) : 0 < (G H η k k).im := by
  rw [← (ward h he k).1]
  refine mul_pos he ((sum_nonneg fun _ _ => by positivity).lt_of_ne fun z => ?_)
  have zero (i) : G H η i k = 0 := by
    simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 z.symm i (mem_univ i)
  have := congrFun (congrFun (shift_G h he) k) k
  simp [Matrix.mul_apply, zero] at this

/-- The resolvent identity for two widths. -/
lemma G_sub {u : ℝ} (hu : 0 < u) : G H η-G H u = (((η-u : ℝ) : ℂ)*Complex.I) • (G H η*G H u) := by
  have e : shift H u-shift H η = (((η-u : ℝ) : ℂ)*Complex.I) • 1 := by
    rw [shift, shift, Complex.ofReal_sub, sub_mul, sub_smul]; abel
  calc _ = G H η*(shift H u-shift H η)*G H u := by
        rw [mul_sub, sub_mul, G_shift h he, one_mul, Matrix.mul_assoc, shift_G h hu, mul_one]
    _ = _ := by rw [e]; simp

/-- Multiplication of the matrix by `a` changes the width by the same factor. -/
lemma G_smul {a : ℝ} (ha : 0 < a) : G ((a:ℂ) • H) (a*η) = (a:ℂ)⁻¹ • G H η := by
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have s : shift ((a:ℂ) • H) (a*η) = (a:ℂ) • shift H η := by simp [shift, smul_sub, smul_smul, mul_assoc]
  refine inv_eq_right_inv ?_
  rw [s, smul_mul_smul_comm, mul_inv_cancel₀ a0, shift_G h he, one_smul]

end

/-! ### The Hermitized resolvent -/

omit [Fintype n] [DecidableEq n] in
/-- The Hermitization is Hermitian. -/
lemma herm_isHermitian (Q : Matrix n n ℂ) : (herm Q).IsHermitian := by
  simp [herm, IsHermitian, fromBlocks_conjTranspose]

section
variable (he : 0 < η) (Q : Matrix n n ℂ)
include he

/-- The four blocks of the resolvent `(H - iη)⁻¹`. -/
theorem res_blocks :
    res η Q = fromBlocks ((η*Complex.I) • K η Qᴴ) (Q*K η Q) (Qᴴ*K η Qᴴ) ((η*Complex.I) • K η Q) := by
  refine inv_eq_right_inv ?_
  have square : (η*Complex.I)*(η*Complex.I) = -((η^2:ℝ):ℂ) := by
    push_cast; linear_combination (η:ℂ)^2*Complex.I_mul_I
  have w := gram_split he Qᴴ
  rw [conjTranspose_conjTranspose] at w
  have blocks : shift (herm Q) η = fromBlocks (-(η*Complex.I) • 1) Q Qᴴ (-(η*Complex.I) • 1) := by
    simp [shift, herm, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [blocks, fromBlocks_multiply, w, gram_split he Q, ← fromBlocks_one]
  simp [smul_smul, square]

/-- The resolvent as an inverse, and its Ward identity. -/
lemma res_left : res η Q*shift (herm Q) η = 1 := G_shift (herm_isHermitian Q) he
lemma res_right : shift (herm Q) η*res η Q = 1 := shift_G (herm_isHermitian Q) he
lemma res_ward : res η Q-(res η Q)ᴴ = (2*(η:ℂ)*Complex.I) • (res η Q*(res η Q)ᴴ) :=
  (ward_mul (herm_isHermitian Q) he).2.symm

/-- Passing to `Qᴴ` exchanges the two halves of the index. -/
lemma res_star : res η Qᴴ = (res η Q).submatrix Sum.swap Sum.swap := by
  rw [res_blocks he, res_blocks he, conjTranspose_conjTranspose]
  ext (i | i) (j | j) <;> simp

/-- The adjoint of the resolvent, for the two halves and between them. -/
lemma res_conj (i j : n ⊕ n) : star (res η Q i j) =
    (if i.isLeft = j.isLeft then -1 else 1)*res η Q j i := by
  have k (Q : Matrix n n ℂ) (i j) : star (K η Q i j) = K η Q j i := congrFun (congrFun (K_star η Q) j) i
  have m (Q : Matrix n n ℂ) (i j) : star ((Q*K η Q) i j) = (Qᴴ*K η Qᴴ) j i := by
    rw [← conjTranspose_apply, conjTranspose_mul, K_star, ← K_push he, conjTranspose_conjTranspose]
  rw [res_blocks he]
  rcases i with i | i <;> rcases j with j | j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, m, k, star_smul] <;> simp

/-- The diagonal of the resolvent is purely imaginary. -/
lemma res_diag (j : n ⊕ n) : res η Q j j = ((res η Q j j).im : ℂ)*Complex.I := by
  have := congrArg Complex.re (res_conj he Q j j)
  simp at this
  rw [← Complex.re_add_im (res η Q j j), show (res η Q j j).re = 0 by linarith]; simp

/-- The diagonal entries of the first half are nonnegative and at most `1/η`. -/
lemma imagDiag_nonneg (j : n) : 0 ≤ imagDiag η Q j := (diagonal_pos (herm_isHermitian Q) he _).le
lemma imagDiag_le (j : n) : imagDiag η Q j ≤ 1/η :=
  (Complex.im_le_norm _).trans (entry_bound (herm_isHermitian Q) he _ _)

/-! ### The regularized count -/

/-- The regularized count through the trace of `K`. -/
lemma reg_trace : reg η Q = η^2*(K η Q).trace.re := by
  have blocks (A B C D : Matrix n n ℂ) : (fromBlocks A B C D).trace = A.trace+D.trace := by simp [trace]
  rw [reg, res_blocks he, blocks, trace_smul, trace_smul, trace_K_star he]
  simp; ring

/-- The regularized count is `∑ᵢ η²/(λᵢ + η²)`, with the eigenvalues `λᵢ` of `QᴴQ`. -/
theorem reg_eigen : reg η Q = ∑ i, η^2/(σ² Q i+η^2) := by
  have := K_trace_pow he Q 1
  simp only [pow_one] at this
  rw [reg_trace he, this, Complex.ofReal_re, mul_sum]; rfl

lemma reg_nonneg : 0 ≤ reg η Q := by
  rw [reg_eigen he]; exact sum_nonneg fun i _ => div_nonneg (by positivity) (gram_pos he Q i).le

lemma reg_le_card : reg η Q ≤ Fintype.card n := by
  rw [reg_eigen he]
  exact (sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ (by simp [sq_nonneg]) (gram_pos he Q i).le).trans
    (by simp)

/-- `Q` and `Qᴴ` have the same regularized count. -/
lemma reg_star : reg η Qᴴ = reg η Q := by rw [reg_trace he, reg_trace he, trace_K_star he]

/-- The count is `η` times the sum of the diagonal entries of the first half. -/
lemma reg_diag : reg η Q = η*∑ j, imagDiag η Q j := by
  rw [← reg_star he, reg_trace he, sq, mul_assoc]
  simp [imagDiag, res_blocks he, trace, mul_sum]

/-- The second half of the diagonal has the same sum. -/
lemma reg_diag' : reg η Q = η*∑ j, (res η Q (.inr j) (.inr j)).im := by
  rw [← reg_star he, reg_diag he]; simp [imagDiag, res_star he]

/-- The trace of the resolvent is twice the sum over the first half. -/
lemma trace_im : (res η Q).trace.im = 2*∑ j, imagDiag η Q j :=
  mul_left_cancel₀ he.ne' (by have := reg_diag he Q; rw [reg] at this; linear_combination 2*this)

/-- The trace per vertex is the sum of the diagonal entries of the first half, divided by `N`. -/
lemma normTrace_diag (N : ℝ) : normTrace N η Q = (∑ j, imagDiag η Q j)/N := by
  rw [normTrace, reg_diag he, mul_comm N, mul_div_mul_left _ _ he.ne']

/-- The count is the trace per vertex, without its normalization. -/
lemma reg_normTrace {N : ℝ} (hN : 0 < N) : reg η Q = N*(η*normTrace N η Q) := by
  rw [normTrace]; field_simp

lemma normTrace_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ normTrace N η Q :=
  div_nonneg (reg_nonneg he Q) (mul_nonneg hN he.le)

/-- The square sum of the entries of the resolvent is a multiple of the count. -/
lemma res_sq : ∑ k, ∑ i, ‖res η Q i k‖^2 = 2*reg η Q/η^2 := by
  have : η*(∑ k, ∑ i, ‖res η Q i k‖^2) = (res η Q).trace.im := frobenius (herm_isHermitian Q) he
  rw [reg, eq_div_iff (by positivity), ← this]; ring

/-- Multiplication of the matrix by `a` changes the width by the same factor. -/
lemma scale_res {a : ℝ} (ha : 0 < a) :
    res (a*η) ((a:ℂ) • Q) = (a:ℂ)⁻¹ • res η Q ∧ reg (a*η) ((a:ℂ) • Q) = reg η Q := by
  have e : res (a*η) ((a:ℂ) • Q) = (a:ℂ)⁻¹ • res η Q := by
    rw [res, show herm ((a:ℂ) • Q) = (a:ℂ) • herm Q by simp [herm, fromBlocks_smul],
      G_smul (herm_isHermitian Q) he ha]; rfl
  refine ⟨e, ?_⟩
  rw [reg, reg, e, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  field_simp

end
positivity_lemma reg_nonneg
positivity_lemma imagDiag_nonneg
positivity_lemma normTrace_nonneg

/-- The count increases with the width. -/
lemma reg_mono (he : 0 < η) {ζ : ℝ} (h : η ≤ ζ) (Q : Matrix n n ℂ) : reg η Q ≤ reg ζ Q := by
  rw [reg_eigen he, reg_eigen (he.trans_le h)]
  refine sum_le_sum fun i _ => ?_
  rw [div_le_div_iff₀ (gram_pos he Q i) (gram_pos (he.trans_le h) Q i)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h 2) (sq_nonneg Q i)]

section relabel
variable {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n) (η : ℝ) (Q : Matrix n n ℂ)

/-- A permutation of the indices of `Q`. -/
lemma res_submatrix : res η (Q.submatrix e e) = (res η Q).submatrix (e.sumCongr e) (e.sumCongr e) := by
  rw [res, res, ← G_submatrix]
  congr 1
  ext (i | i) (j | j) <;> rfl

lemma imagDiag_submatrix (j : m) : imagDiag η (Q.submatrix e e) j = imagDiag η Q (e j) := by
  rw [imagDiag, res_submatrix]; rfl

/-- The count does not depend on the order of the indices. -/
lemma reg_submatrix : reg η (Q.submatrix e e) = reg η Q := by
  rw [reg, reg, res_submatrix]
  congr 2
  exact (e.sumCongr e).sum_comp fun i => res η Q i i

end relabel

end SparseEdge.Resolvent
