module

public import SparseEdge.Bulk.Chart
public import SparseEdge.Bulk.GaussianLawDensity
public import SparseEdge.Bulk.Volume
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section


/-! # Gaussian weight in the Schur chart -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk

section Unitary

variable {m n : Type} [Fintype m] [Fintype n]

theorem norm_sq_det_of_star_mul [DecidableEq m] (U : Matrix m m ℂ) (hu : Uᴴ * U = 1) :
    ‖U.det‖ ^ 2 = 1 := by
  simpa [det_mul, det_conjTranspose, norm_mul, sq] using
    congrArg (fun A => ‖Matrix.det A‖) hu

theorem frobenius_sq_trace (A : Matrix m n ℂ) :
    ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

theorem frobenius_sq_mul_unitary [DecidableEq n] (A : Matrix m n ℂ)
    (U : Matrix n n ℂ) (hu : Uᴴ * U = 1) :
    ∑ i, ∑ j, ‖(A * U) i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_sq_trace, frobenius_sq_trace, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc A U, mul_eq_one_comm.mp hu, Matrix.mul_one]

theorem frobenius_sq_unitary_mul [DecidableEq m] (U : Matrix m m ℂ)
    (hu : Uᴴ * U = 1) (A : Matrix m n ℂ) :
    ∑ i, ∑ j, ‖(U * A) i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_sq_trace, frobenius_sq_trace, conjTranspose_mul, Matrix.mul_assoc,
    trace_mul_comm U, Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem prod_weight_sq_eq (A : Matrix m n ℂ) :
    (∏ i, ∏ j, weight (A i j) ^ 2) =
      Real.exp (-(∑ i, ∑ j, ‖A i j‖ ^ 2)) / (π ^ Fintype.card n) ^ Fintype.card m := by
  simp only [weight_sq, prod_div_distrib, ← Real.exp_sum, sum_neg_distrib, prod_const,
    card_univ]

end Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι

theorem prod_weight_sq_chartMatrix (M : Matrix J J ℂ) (x : ι → ℂ) (z : ℂ)
    (b : Matrix J ι ℂ) :
    (∏ i, ∏ j, weight (chartMatrix x z b i j - M i j) ^ 2) =
      (∏ i, weight (z * chartVec x i - (M *ᵥ chartVec x) i) ^ 2) *
      ∏ i, ∏ j, weight (b i j - (M * chartV x) i j) ^ 2 := by
  let A := chartMatrix x z b - M
  have hfirst (i : J) : (A * chartU x) i (.inl ()) =
      z * chartVec x i - (M *ᵥ chartVec x) i := by
    change (A *ᵥ chartVec x) i = _
    unfold A
    rw [sub_mulVec, chartMatrix_mulVec]
    rfl
  have htail (i : J) (j : ι) : (A * chartU x) i (.inr j) = b i j - (M * chartV x) i j := by
    change (A * chartV x) i j = _
    unfold A
    rw [Matrix.sub_mul, chartMatrix_mul_chartV]
    rfl
  change (∏ i, ∏ j, weight (A i j) ^ 2) = _
  rw [prod_weight_sq_eq, ← frobenius_sq_mul_unitary A _ (chartU_star_mul x),
    ← prod_weight_sq_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type]
  simp [hfirst, htail]

theorem chartV_star_mul_rotated (x : ι → ℂ) (b : Matrix J ι ℂ) :
    (chartV x)ᴴ * (chartU x * b) = b.submatrix Sum.inr id := by
  ext i j
  change ((chartU x)ᴴ * (chartU x * b)) (.inr i) j = b (.inr i) j
  rw [← Matrix.mul_assoc, chartU_star_mul, Matrix.one_mul]

omit [DecidableEq ι] in
theorem gaussMat_bottom (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun b : Unit ⊕ ι → κ → ℂ => fun i => b (.inr i))
      (gaussMat (Unit ⊕ ι) κ) (gaussMat ι κ) :=
  (measurePreserving_snd (μ := gaussMat Unit κ) (ν := gaussMat ι κ)).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ ι => gaussVec κ))


/-- Rotate each free column about its prescribed center. -/
theorem lintegral_unitary_gaussMat {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (U : Matrix m m ℂ) (hu : Uᴴ * U = 1) (D : Matrix m n ℂ)
    {F : Matrix m n ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ b : m → n → ℂ, ENNReal.ofReal (∏ i, ∏ j, weight (b i j - D i j) ^ 2) *
      F (Matrix.of b)) = ∫⁻ b, F (U * Matrix.of b + D) ∂gaussMat m n := by
  have hd := norm_sq_det_of_star_mul U hu
  have hn : U.det ≠ 0 := by
    intro h
    simp [h] at hd
  have hm : Measurable (fun b : m → n → ℂ => F (U * Matrix.of b + D)) := by
    apply hF.comp (f := fun b => U * Matrix.of b + D)
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  rw [lintegral_cols_add U (fun i j => D i j) hn (by unfold weight; fun_prop),
    hd, ENNReal.ofReal_one, one_pow, one_mul, gaussMat_density,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop)
      hm]
  refine lintegral_congr fun b => ?_
  simp only [add_sub_cancel_right]
  have hw : (∏ i, ∏ j, weight ((U * Matrix.of b) i j) ^ 2) =
      ∏ i, ∏ j, weight (Matrix.of b i j) ^ 2 := by
    rw [prod_weight_sq_eq, prod_weight_sq_eq, frobenius_sq_unitary_mul U hu]
  rw [hw]
  rfl

/-- Integrate the Gaussian weight on the free Schur columns against a test of
the compression. Only the residual in the prescribed direction remains. -/
theorem lintegral_schurGaussian (M : Matrix J J ℂ) (x : ι → ℂ) (z : ℂ)
    {H : Matrix ι ι ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ b : J → ι → ℂ, ENNReal.ofReal (∏ i, ∏ j,
      weight (chartMatrix x z (Matrix.of b) i j - M i j) ^ 2) * H ((chartV x)ᴴ * Matrix.of b)) =
      ENNReal.ofReal (∏ i, weight (z * chartVec x i - (M *ᵥ chartVec x) i) ^ 2) *
      ∫⁻ G, H ((chartV x)ᴴ * M * chartV x + Matrix.of G) ∂gaussMat ι ι := by
  simp_rw [prod_weight_sq_chartMatrix, ENNReal.ofReal_mul (prod_nonneg fun _ _ => sq_nonneg _),
    mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine (lintegral_unitary_gaussMat (chartU x) (chartU_star_mul x) (M * chartV x)
    (F := fun b => H ((chartV x)ᴴ * b)) (by
      apply hH.comp (f := fun b => (chartV x)ᴴ * b)
      apply Measurable.of_eval_matrix
      intro i j
      simp only [Matrix.mul_apply]
      fun_prop)).trans ?_
  have hm : Measurable (fun G : ι → ι → ℂ =>
      H ((chartV x)ᴴ * M * chartV x + Matrix.of G)) :=
    hH.comp (measurable_const.add (Matrix.measurable_of ι ι ℂ))
  rw [← (gaussMat_bottom ι ι).lintegral_comp hm]
  refine lintegral_congr fun b => ?_
  rw [Matrix.mul_add, chartV_star_mul_rotated, ← Matrix.mul_assoc, add_comm]
  rfl

end SparseEdge.Bulk
