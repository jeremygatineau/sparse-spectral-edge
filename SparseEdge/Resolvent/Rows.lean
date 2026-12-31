module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import SparseEdge.Resolvent.Rank

@[expose] public section


/-! # The rows of the square root of the resolvent weight

For a matrix `Q` and a width `η > 0` let `W = η² (QᴴQ + η²)⁻¹` (`gramWeight`), and let `Dᵢ` be the rows of `√W`
(`weightRow`). The entry `Wᵢᵢ` is `‖Dᵢ‖²`, and `∑ ‖Dᵢ‖² = tr W` is the regularized count. Three facts make the `Dᵢ`
useful.

* The rows of `Q√W` have length at most `η` (`weightedRow_self`). So `∑ⱼ Qᵢⱼ Dⱼ` is small for every `i`, and this is an
  approximate eigenvector equation for the vector-valued function `D`.
* Setting rows of `Q` to zero increases every combination `∑ xᵢ Dᵢ` (`weightRow_clear`). So `D` is dominated by a
  family that does not depend on the rows in question.
* Setting `|L|` rows to zero increases `tr W` by at most `|L|` (`reg_clear`).

`HighRow` is the event that some `‖Dᵢ‖²` is large, and `HighDiag` is the same event for `Q` and `Qᴴ`. -/

noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
namespace SparseEdge.Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {η : ℝ}

/-- The weight `W = η² (QᴴQ + η²)⁻¹`. -/
def gramWeight (η : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ := ((η^2:ℝ):ℂ) • K η Q

/-- The row `Dᵢ` of `√W`. -/
def weightRow (η : ℝ) (Q : Matrix n n ℂ) (i : n) : EuclideanSpace ℂ n := WithLp.toLp 2 (CFC.sqrt (gramWeight η Q) i)

/-- The row `i` of `M√W`. -/
def weightedRow (η : ℝ) (M Q : Matrix n n ℂ) (i : n) := ∑ j, M i j • weightRow η Q j

variable (he : 0 < η) (Q : Matrix n n ℂ)
include he

/-- Setting rows to zero decreases `QᴴQ`, hence increases `W`. -/
theorem gramWeight_clear (L : Finset n) : (gramWeight η (clearRows L Q)-gramWeight η Q).PosSemidef := by
  have e : gram η Q-gram η (clearRows L Q) = (Q-clearRows L Q)ᴴ*(Q-clearRows L Q) := by
    rw [gram, gram, add_sub_add_right_eq_sub]
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, ← sum_sub_distrib, conjTranspose_apply, clearRows, of_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ L <;> simp [hi]
  have le : gram η (clearRows L Q) ≤ gram η Q := by
    rw [Matrix.le_iff, e]; exact posSemidef_conjTranspose_mul_self _
  rw [gramWeight, gramWeight, ← smul_sub]
  refine PosSemidef.smul ?_ (show 0 ≤ ((η^2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg η)
  rw [← Matrix.le_iff]
  open scoped Matrix.Norms.L2Operator in
  have := CStarAlgebra.inv_le_inv (a := (gram_posDef he (clearRows L Q)).isUnit.unit)
    (b := (gram_posDef he Q).isUnit.unit) (gram_posDef he _).posSemidef.nonneg le
  simpa [K] using this

/-- The rows of `√W` represent the quadratic form of `W`. -/
theorem weightRow_form (x : n → ℂ) : ‖∑ i, x i • weightRow η Q i‖^2 = (x ⬝ᵥ gramWeight η Q *ᵥ star x).re := by
  set R := CFC.sqrt (gramWeight η Q)
  have prod : R*Rᴴ = gramWeight η Q := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ ((gram_posDef he Q).inv.posSemidef.smul
      (show 0 ≤ ((η^2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg η)).nonneg
  have v : (∑ i, x i • weightRow η Q i).ofLp = x ᵥ* R := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [weightRow, vecMul, dotProduct, R]
  have h := star_dotProduct_self (x ᵥ* R)
  rw [dotProduct_comm, star_vecMul, ← dotProduct_mulVec, mulVec_mulVec, prod] at h
  rw [EuclideanSpace.norm_sq_eq, v, h, Complex.ofReal_re]

/-- Setting rows to zero increases every combination of the rows of `√W`. -/
theorem weightRow_clear (L : Finset n) (x : n → ℂ) :
    ‖∑ i, x i • weightRow η Q i‖ ≤ ‖∑ i, x i • weightRow η (clearRows L Q) i‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [weightRow_form he, weightRow_form he, ← sub_nonneg, ← Complex.sub_re, ← dotProduct_sub, ← sub_mulVec]
  have h := (gramWeight_clear he Q L).dotProduct_mulVec_nonneg (star x)
  rw [star_star] at h
  exact (Complex.nonneg_iff.mp h).1

/-- The squared lengths of the rows are the entries of the second half of the diagonal of the resolvent. -/
theorem weightRow_sq (i : n) : ‖weightRow η Q i‖^2 = η*(res η Q (.inr i) (.inr i)).im := by
  have h := weightRow_form he Q (Pi.single i 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true] at h
  rw [h, ← Pi.single_star, star_one, mulVec_single_one, single_one_dotProduct, res_blocks he]
  simp [gramWeight, sq, mul_assoc]

/-- The squared lengths of the rows add up to the regularized count. -/
theorem sum_weightRow_sq : ∑ i, ‖weightRow η Q i‖^2 = reg η Q := by
  simp only [weightRow_sq he, ← mul_sum, reg_diag' he]

/-- The rows of `Q√W` have length at most `η`, since `QWQᴴ = η²(1 - W')` with `W' = gramWeight η Qᴴ ≥ 0`. -/
theorem weightedRow_self (i : n) : ‖weightedRow η Q Q i‖ ≤ η := by
  have sandwich : Q*gramWeight η Q*Qᴴ = ((η^2 : ℝ) : ℂ) • (1-gramWeight η Qᴴ) := by
    have a := K_push he Qᴴ
    have b := gram_split he Qᴴ
    rw [conjTranspose_conjTranspose] at a b
    rw [gramWeight, gramWeight, ← b, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, a]
  have form : Q i ⬝ᵥ gramWeight η Q *ᵥ star (Q i) = (Q*gramWeight η Q*Qᴴ) i i := by rw [Matrix.mul_assoc]; rfl
  refine le_of_sq_le_sq ?_ he.le
  have pos := weightRow_form he Qᴴ (Pi.single i 1)
  rw [← Pi.single_star, star_one, mulVec_single_one, single_one_dotProduct] at pos
  rw [weightedRow, weightRow_form he, form, sandwich, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (pos ▸ sq_nonneg _))

/-! ### Large diagonal entries -/

/-- Some entry of the second half of the diagonal of the resolvent exceeds `c` times its natural size
`(1 + reg η Q)/(Nη) + η`. -/
def HighRow (Q : Matrix n n ℂ) (η N c : ℝ) : Prop := ∃ i, c*((1+reg η Q)/(N*η)+η) < (res η Q (.inr i) (.inr i)).im

/-- The same for both halves of the diagonal. -/
def HighDiag (Q : Matrix n n ℂ) (η N c : ℝ) : Prop := ∃ i, c*((1+reg η Q)/(N*η)+η) < (res η Q i i).im

/-- The first half of the diagonal belongs to the adjoint. -/
lemma highDiag_iff {N c : ℝ} : HighDiag Q η N c ↔ HighRow Q η N c ∨ HighRow Qᴴ η N c := by
  rw [HighDiag, HighRow, HighRow, reg_star he, res_star he, Sum.exists, or_comm]; rfl

end SparseEdge.Resolvent
