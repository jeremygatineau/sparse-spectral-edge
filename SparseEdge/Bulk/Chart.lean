module

public import SparseEdge.Bulk.Marked
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


/-! # A continuous unitary completion of a marked eigenvector -/

noncomputable section
open Matrix Polynomial
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def chartScale (x : ι → ℂ) : ℝ := (Real.sqrt (1 + ∑ i, ‖x i‖ ^ 2))⁻¹

omit [DecidableEq ι] in
theorem chartScale_pos (x : ι → ℂ) : 0 < chartScale x := by
  unfold chartScale
  positivity

omit [DecidableEq ι] in
theorem chartScale_sq (x : ι → ℂ) :
    chartScale x ^ 2 = (1 + ∑ i, ‖x i‖ ^ 2)⁻¹ := by
  rw [chartScale, inv_pow, Real.sq_sqrt (by positivity)]

def tailCol (x : ι → ℂ) : Matrix ι Unit ℂ :=
  (chartScale x : ℂ) • replicateCol Unit x

def tailBlock (x : ι → ℂ) : Matrix ι ι ℂ :=
  1 - (1 + (chartScale x : ℂ))⁻¹ • (tailCol x * (tailCol x)ᴴ)

def chartU (x : ι → ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  fromBlocks ((chartScale x : ℂ) • 1) (-(tailCol x)ᴴ) (tailCol x) (tailBlock x)

def chartV (x : ι → ℂ) : Matrix (Unit ⊕ ι) ι ℂ :=
  (chartU x).submatrix id Sum.inr

def chartVec (x : ι → ℂ) : Unit ⊕ ι → ℂ := (chartU x).col (.inl ())

theorem chartVec_eq (x : ι → ℂ) :
    chartVec x = (chartScale x : ℂ) • Sum.elim (1 : Unit → ℂ) x := by
  ext (i|i) <;> simp [chartVec, chartU, tailCol, Matrix.col]

omit [DecidableEq ι] in
private theorem scale_ne (x : ι → ℂ) : 1 + (chartScale x : ℂ) ≠ 0 := by
  exact_mod_cast (show 1 + chartScale x ≠ 0 by have := chartScale_pos x; positivity)

omit [DecidableEq ι] in
private theorem tailGram (x : ι → ℂ) :
    (tailCol x)ᴴ * tailCol x = (1 - (chartScale x : ℂ) ^ 2) • 1 := by
  have h : (chartScale x : ℂ) ^ 2 * (∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ)) =
      1 - (chartScale x : ℂ) ^ 2 := by
    norm_cast
    rw [chartScale_sq]
    field_simp
    ring
  ext i j
  simp [tailCol, Matrix.mul_apply]
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

omit [DecidableEq ι] in
private theorem scale_prod (x : ι → ℂ) :
    (1 + (chartScale x : ℂ))⁻¹ * (1 - (chartScale x : ℂ) ^ 2) = 1 - chartScale x := by
  have := scale_ne x
  field_simp
  ring

private theorem tail_mul (x : ι → ℂ) :
    tailBlock x * tailCol x = (chartScale x : ℂ) • tailCol x := by
  rw [tailBlock, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    tailGram, Matrix.mul_smul, Matrix.mul_one, smul_smul, scale_prod, sub_smul, one_smul,
    sub_sub_cancel]

private theorem tail_star (x : ι → ℂ) : (tailBlock x)ᴴ = tailBlock x := by
  simp [tailBlock]

theorem chartU_star_mul (x : ι → ℂ) : (chartU x)ᴴ * chartU x = 1 := by
  have ht := congrArg Matrix.conjTranspose (tail_mul x)
  simp only [conjTranspose_mul, tail_star, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal] at ht
  rw [chartU, fromBlocks_conjTranspose, fromBlocks_multiply, tail_star,
    conjTranspose_neg, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, ← fromBlocks_one]
  congr 1
  · rw [tailGram, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq,
      ← add_smul, add_sub_cancel, one_smul]
  · rw [ht, Matrix.smul_mul, Matrix.one_mul, smul_neg, neg_add_cancel]
  · rw [tail_mul, Matrix.mul_smul, Matrix.mul_one, smul_neg, neg_add_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, show tailBlock x * tailBlock x =
        tailBlock x - (1 + (chartScale x : ℂ))⁻¹ •
          ((chartScale x : ℂ) • (tailCol x * (tailCol x)ᴴ)) by
          conv => lhs; rhs; unfold tailBlock
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
            tail_mul, Matrix.smul_mul]]
    have e : (1 + (chartScale x : ℂ))⁻¹ + (1 + (chartScale x : ℂ))⁻¹ * chartScale x = 1 := by
      simpa [mul_add] using inv_mul_cancel₀ (scale_ne x)
    rw [tailBlock, smul_smul, sub_sub, ← add_smul, e, one_smul, add_sub_cancel]

theorem chartU_mul_star (x : ι → ℂ) : chartU x * (chartU x)ᴴ = 1 :=
  mul_eq_one_comm.mp (chartU_star_mul x)

theorem chartV_det (x : ι → ℂ) :
    ‖((chartV x).submatrix Sum.inr id).det‖ ^ 2 = (1 + ∑ i, ‖x i‖ ^ 2)⁻¹ := by
  change ‖(tailBlock x).det‖ ^ 2 = _
  rw [tailBlock, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, tailGram,
    smul_smul, scale_prod, det_unique]
  simp [Complex.norm_real, abs_of_pos (chartScale_pos x), chartScale_sq]

omit [DecidableEq ι] in
theorem continuous_chartScale : Continuous (chartScale (ι := ι)) := by
  unfold chartScale
  apply Continuous.inv₀
  · fun_prop
  · intro x
    positivity

theorem continuous_chartU : Continuous (chartU (ι := ι)) := by
  have ha := continuous_chartScale (ι := ι)
  have hi : Continuous (fun x : ι → ℂ => (1 + (chartScale x : ℂ))⁻¹) :=
    Continuous.inv₀ (by fun_prop) scale_ne
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> simp [chartU, tailBlock, tailCol, Matrix.mul_apply] <;> fun_prop

theorem continuous_chartV : Continuous (chartV (ι := ι)) := by
  have := continuous_chartU (ι := ι)
  apply continuous_matrix
  intro i j
  simp only [chartV, submatrix_apply]
  fun_prop

theorem continuous_chartVec : Continuous (chartVec (ι := ι)) := by
  have := continuous_chartScale (ι := ι)
  apply continuous_pi
  intro i
  cases i <;> simp [chartVec_eq] <;> fun_prop

theorem chartV_star_mul (x : ι → ℂ) : (chartV x)ᴴ * chartV x = 1 := by
  ext i j
  simpa [chartV, Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun M => M (Sum.inr i) (Sum.inr j)) (chartU_star_mul x)

theorem chart_resolution (x : ι → ℂ) :
    vecMulVec (chartVec x) (star (chartVec x)) + chartV x * (chartV x)ᴴ = 1 := by
  ext i j
  simpa [chartVec, chartV, vecMulVec, Matrix.col, Matrix.mul_apply, Fintype.sum_sum_type] using
    congrArg (fun M => M i j) (chartU_mul_star x)

/-- Matrices with a prescribed action on the first column, parameterized by the
images of all remaining columns. -/
def chartMatrix (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :=
  z • vecMulVec (chartVec x) (star (chartVec x)) + b * (chartV x)ᴴ

theorem chart_reconstruct (x : ι → ℂ) (z : ℂ) (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (h : A *ᵥ chartVec x = z • chartVec x) : chartMatrix x z (A * chartV x) = A := by
  rw [chartMatrix, ← smul_vecMulVec, ← h, ← Matrix.mul_vecMulVec, Matrix.mul_assoc,
    ← Matrix.mul_add, chart_resolution, Matrix.mul_one]

theorem chartV_star_mulVec (x : ι → ℂ) : (chartV x)ᴴ *ᵥ chartVec x = 0 := by
  ext i
  simpa [chartVec, chartV, Matrix.col, mulVec, dotProduct, Matrix.mul_apply] using
    congrArg (fun M => M (Sum.inr i) (.inl ())) (chartU_star_mul x)

theorem chartMatrix_mulVec (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :
    chartMatrix x z b *ᵥ chartVec x = z • chartVec x := by
  have hn : star (chartVec x) ⬝ᵥ chartVec x = 1 := by
    simpa [chartVec, Matrix.col, dotProduct, Matrix.mul_apply] using
      congrArg (fun M => M (.inl ()) (.inl ())) (chartU_star_mul x)
  rw [chartMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, hn, MulOpposite.op_one, one_smul,
    ← mulVec_mulVec, chartV_star_mulVec, mulVec_zero, add_zero]

theorem chartMatrix_mul_chartV (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :
    chartMatrix x z b * chartV x = b := by
  have hz : star (chartVec x) ᵥ* chartV x = 0 := by
    ext i
    simpa [chartVec, chartV, Matrix.col, vecMul, dotProduct, Matrix.mul_apply] using
      congrArg (fun M => M (.inl ()) (.inr i)) (chartU_star_mul x)
  rw [chartMatrix, Matrix.add_mul, Matrix.smul_mul, vecMulVec_mul, hz,
    Matrix.mul_assoc, chartV_star_mul, Matrix.mul_one]
  ext i j
  simp [vecMulVec]

theorem chartMatrix_compression (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :
    (chartV x)ᴴ * chartMatrix x z b * chartV x = (chartV x)ᴴ * b := by
  rw [Matrix.mul_assoc, chartMatrix_mul_chartV]

/-- Any unitary frame whose first column is an eigenvector splits off
one characteristic factor, even at a multiple root. -/
theorem frame_charpoly (U A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (z : ℂ)
    (hu : Uᴴ * U = 1) (h : A *ᵥ U.col (.inl ()) = z • U.col (.inl ())) :
    A.charpoly = (X - C z) *
      ((U.submatrix id Sum.inr)ᴴ * A * U.submatrix id Sum.inr).charpoly := by
  let B := Uᴴ * A * U
  have he : B.col (.inl ()) = z • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ).col (.inl ()) := by
    unfold B
    rw [Matrix.mul_assoc, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, h,
      mulVec_smul, ← col_mul_eq_mulVec_col, hu]
  have hzero : B.toBlocks₂₁ = 0 := by
    ext i j
    simpa [Matrix.col, toBlocks₂₁] using congrFun he (.inr i)
  have htop : B.toBlocks₁₁.charpoly = X - C z := by
    rw [Matrix.charpoly, det_unique]
    have hz : B (.inl ()) (.inl ()) = z := by
      simpa [Matrix.col] using congrFun he (.inl ())
    simp [charmatrix, toBlocks₁₁, hz]
  have hbottom : B.toBlocks₂₂ = (U.submatrix id Sum.inr)ᴴ * A * U.submatrix id Sum.inr := by
    ext i j
    simp [B, toBlocks₂₂, Matrix.mul_apply]
  have hc : B.charpoly = A.charpoly := by
    rw [show B = Uᴴ * A * U from rfl, charpoly_mul_comm, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp hu, Matrix.one_mul]
  rw [← hc, ← fromBlocks_toBlocks B, hzero, charpoly_fromBlocks_zero₂₁, htop, hbottom]

theorem chart_charpoly (x : ι → ℂ) (z : ℂ) (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (h : A *ᵥ chartVec x = z • chartVec x) :
    A.charpoly = (X - C z) * ((chartV x)ᴴ * A * chartV x).charpoly :=
  frame_charpoly (chartU x) A z (chartU_star_mul x) h

theorem chart_derivative (x : ι → ℂ) (z : ℂ) (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (h : A *ᵥ chartVec x = z • chartVec x) :
    A.charpoly.derivative.eval z = ((chartV x)ᴴ * A * chartV x).charpoly.eval z := by
  rw [chart_charpoly x z A h]
  simp [derivative_mul]

theorem chartMatrix_charpoly (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :
    (chartMatrix x z b).charpoly = (X - C z) * ((chartV x)ᴴ * b).charpoly := by
  rw [chart_charpoly x z _ (chartMatrix_mulVec x z b), chartMatrix_compression]

theorem chartMatrix_derivative (x : ι → ℂ) (z : ℂ) (b : Matrix (Unit ⊕ ι) ι ℂ) :
    (chartMatrix x z b).charpoly.derivative.eval z = ((chartV x)ᴴ * b).charpoly.eval z := by
  rw [chart_derivative x z _ (chartMatrix_mulVec x z b), chartMatrix_compression]

section Marked

variable (r x : ι → ℂ) (D : Matrix ι ι ℂ) (z : ℂ)

local notation "M" => marked (z - r ⬝ᵥ x) r ((z • 1 - D) *ᵥ x) D

theorem marked_chart_mulVec : M *ᵥ chartVec x = z • chartVec x := by
  rw [chartVec_eq, mulVec_smul, marked_mulVec, smul_comm]

theorem marked_chart_charpoly :
    (M).charpoly = (X - C z) * ((chartV x)ᴴ * M * chartV x).charpoly :=
  chart_charpoly x z M (marked_chart_mulVec r x D z)

theorem marked_chart_derivative :
    (M).charpoly.derivative.eval z = ((chartV x)ᴴ * M * chartV x).charpoly.eval z :=
  chart_derivative x z M (marked_chart_mulVec r x D z)

theorem marked_chart_reconstruct :
    chartMatrix x z (M * chartV x) = M :=
  chart_reconstruct x z M (marked_chart_mulVec r x D z)

end Marked

end SparseEdge.Bulk
