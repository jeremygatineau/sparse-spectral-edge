module

public import SparseEdge.Bulk.OverlapDefs
public import SparseEdge.Bulk.OrderedFront

@[expose] public section


/-! # One Schur step for a test of the whole matrix

In the line chart the matrix is unitarily similar to a triangular matrix with
Gaussian first row and Gaussian lower block. A test that is invariant under
the chart unitaries therefore depends on the triangular matrix only. -/

noncomputable section
open MeasureTheory Matrix Polynomial Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk.Overlap
open Assembly

theorem triangular_roots {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) (r : ι → ℂ) (D : Matrix ι ι ℂ) :
    eigenvalues (marked z r 0 D) = z ::ₘ eigenvalues D := by
  have e : (marked z r 0 D).charpoly = (X - C z) * D.charpoly := by
    rw [marked, show (Matrix.of fun (i : ι) (_ : Unit) => (0 : ι → ℂ) i) = 0 from rfl,
      charpoly_fromBlocks_zero₂₁]
    congr 1
    rw [Matrix.charpoly, det_unique]
    simp [charmatrix]
  have h := (marked z r 0 D).charpoly_monic.ne_zero
  rw [e] at h
  rw [eigenvalues, e, roots_mul h, roots_X_sub_C, Multiset.singleton_add]
  rfl

theorem conjugate_roots {ι : Type} [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) :
    eigenvalues (U * A * Uᴴ) = eigenvalues A := by
  rw [eigenvalues, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rfl

theorem reindex_roots {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) : eigenvalues (A.submatrix e e) = eigenvalues A :=
  congrArg Polynomial.roots (Matrix.charpoly_reindex e.symm A)

section chart
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι

/-- The chart matrix with rotated free columns is unitarily triangular. -/
lemma chartMatrix_rotated (x : ι → ℂ) (z : ℂ) (b : Matrix J ι ℂ) :
    chartMatrix x z (chartU x * b) =
      chartU x * marked z (b (.inl ())) 0 (b.submatrix Sum.inr id) * (chartU x)ᴴ := by
  set T := marked z (b (.inl ())) 0 (b.submatrix Sum.inr id)
  have h : chartU x * T * (chartU x)ᴴ * chartU x = chartU x * T := by
    rw [Matrix.mul_assoc, chartU_star_mul, Matrix.mul_one]
  have hl : (chartU x * T * (chartU x)ᴴ) *ᵥ chartVec x = z • chartVec x := by
    ext i
    change (chartU x * T * (chartU x)ᴴ * chartU x) i (.inl ()) = _
    rw [h]
    simp [T, marked, Matrix.mul_apply, chartVec, Matrix.col, mul_comm]
  have hr : chartU x * T * (chartU x)ᴴ * chartV x = chartU x * b := by
    ext i j
    change (chartU x * T * (chartU x)ᴴ * chartU x) i (.inr j) = _
    rw [h]
    simp [T, marked, Matrix.mul_apply]
  rw [← hr, chart_reconstruct x z _ hl]

omit [DecidableEq ι] in
/-- The first row and the other rows of a Gaussian array are independent. -/
lemma gaussMat_rows : MeasurePreserving (fun b : J → ι → ℂ => (b (.inl ()),fun i => b (.inr i)))
    (gaussMat J ι) ((gaussVec ι).prod (gaussMat ι ι)) :=
  ((measurePreserving_funUnique (gaussVec ι) Unit).prod (MeasurePreserving.id (gaussMat ι ι))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : J => gaussVec ι))

lemma zero_line (z : ℂ) (x : ι → ℂ) :
    ENNReal.ofReal ((1 + ∑ i, ‖x i‖ ^ 2)⁻¹) ^ (Fintype.card ι + 1) *
      ENNReal.ofReal (∏ i, weight (z * chartVec x i - ((0 : Matrix J J ℂ) *ᵥ chartVec x) i) ^ 2) =
    ENNReal.ofReal (chartDensity x) *
      (ENNReal.ofReal (1/(π * (Fintype.card ι).factorial)) * ENNReal.ofReal (Real.exp (-‖z‖^2))) := by
  have e := sum_norm_sq_smul_chartVec x z
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (chartDensity_pos x).le]
  congr 1
  simp only [zero_mulVec, Pi.zero_apply, sub_zero, weight_sq, prod_div_distrib, ← Real.exp_sum,
    prod_const, card_univ, Fintype.card_sum, Fintype.card_unit, sum_neg_distrib, chartDensity, e]
  have fac : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  rw [add_comm 1 (Fintype.card ι), pow_succ π]
  field_simp

/-- The free columns at a fixed line, for a test F with triangular form H. -/
lemma free_columns {F : Matrix J J ℂ → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (z : ℂ) (x : ι → ℂ) {H : (ι → ℂ) → Matrix ι ι ℂ → ℝ≥0∞}
    (h : ∀ᵐ G ∂gaussMat ι ι, (Matrix.of G).charpoly.eval z ≠ 0 → ∀ r,
      F (chartU x * marked z r 0 (Matrix.of G) * (chartU x)ᴴ) z = H r (Matrix.of G)) :
    (∫⁻ b : J → ι → ℂ, ENNReal.ofReal (‖((chartV x)ᴴ * Matrix.of b).charpoly.eval z‖ ^ 2) *
      (ENNReal.ofReal (∏ i, ∏ j, weight (chartMatrix x z (Matrix.of b) i j -
        (0 : Matrix J J ℂ) i j) ^ 2) * F (chartMatrix x z (Matrix.of b)) z)) =
      ENNReal.ofReal (∏ i, weight (z * chartVec x i - ((0 : Matrix J J ℂ) *ᵥ chartVec x) i) ^ 2) *
        ∫⁻ r, ∫⁻ G, ENNReal.ofReal (‖(Matrix.of G).charpoly.eval z‖^2) * H r (Matrix.of G)
          ∂gaussMat ι ι ∂gaussVec ι := by
  let K (b : Matrix J ι ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (‖((chartV x)ᴴ * b).charpoly.eval z‖ ^ 2) * F (chartMatrix x z b) z
  have mp : Continuous fun A : Matrix ι ι ℂ => A.charpoly.eval z := by
    have := (continuous_eval_charpoly (ι := ι)).comp (continuous_id.prodMk (continuous_const (y := z)))
    exact this
  have mF : Measurable fun A : Matrix J J ℂ => F A z :=
    hF.comp (measurable_id.prodMk (measurable_const (a := z)))
  have mK : Measurable K := by
    refine Measurable.mul ?_ (mF.comp ?_)
    · exact ((mp.comp (continuous_const.matrix_mul continuous_id)).norm.pow
        2).measurable.ennreal_ofReal
    · exact (continuous_const.add (continuous_id.matrix_mul continuous_const)).measurable
  let L (p : (ι → ℂ) × (ι → ι → ℂ)) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(Matrix.of p.2).charpoly.eval z‖^2) *
      F (chartU x * marked z p.1 0 (Matrix.of p.2) * (chartU x)ᴴ) z
  have mL : Measurable L := by
    refine Measurable.mul ?_ (mF.comp ?_)
    · exact (mp.norm.pow 2).measurable.ennreal_ofReal.comp
        ((Matrix.measurable_of ι ι ℂ).comp measurable_snd)
    · have c : Continuous fun T : Matrix J J ℂ => chartU x * T * (chartU x)ᴴ :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      refine c.measurable.comp (f := fun p : (ι → ℂ) × (ι → ι → ℂ) =>
        marked z p.1 0 (Matrix.of p.2)) ?_
      apply Measurable.of_eval_matrix
      rintro (i|i) (j|j) <;> simp only [marked, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply] <;> fun_prop
  simp_rw [prod_weight_sq_chartMatrix, ENNReal.ofReal_mul (prod_nonneg fun _ _ => sq_nonneg _)]
  have a (b : J → ι → ℂ) (u v : ℝ≥0∞) :
      ENNReal.ofReal (‖((chartV x)ᴴ * Matrix.of b).charpoly.eval z‖ ^ 2) *
        (u * v * F (chartMatrix x z (Matrix.of b)) z) = u * (v * K (Matrix.of b)) := by
    simp only [K]; ring
  simp_rw [a]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine (lintegral_unitary_gaussMat (chartU x) (chartU_star_mul x)
    ((0 : Matrix J J ℂ) * chartV x) mK).trans ?_
  have e (b : J → ι → ℂ) : K (chartU x * Matrix.of b + (0 : Matrix J J ℂ) * chartV x) =
      L (b (.inl ()),fun i => b (.inr i)) := by
    simp only [K, L, Matrix.zero_mul, add_zero, chartV_star_mul_rotated, chartMatrix_rotated]
    rfl
  simp_rw [e]
  rw [gaussMat_rows.lintegral_comp mL, lintegral_prod _ mL.aemeasurable]
  refine lintegral_congr fun r => lintegral_congr_ae (h.mono fun G hG => ?_)
  by_cases h0 : (Matrix.of G).charpoly.eval z = 0
  · simp [L, h0]
  · simp only [L, hG h0 r]

end chart

/-- One Schur step for a test of the whole matrix that is invariant under the chart unitaries. -/
theorem schur_step {n : ℕ} {F : Square (n+1) → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (H : ℂ → (Fin n → ℂ) → Square n → ℝ≥0∞)
    (h : ∀ᵐ z : ℂ, ∀ᵐ G ∂gaussMat (Fin n) (Fin n), (Matrix.of G).charpoly.eval z ≠ 0 →
      ∀ (x r : Fin n → ℂ), F ((chartU x * marked z r 0 (Matrix.of G) * (chartU x)ᴴ).submatrix
        (front n) (front n)) z = H z r (Matrix.of G)) :
    (∫⁻ G, ((eigenvalues (Matrix.of G)).map (F (Matrix.of G))).sum
        ∂gaussMat (Fin (n+1)) (Fin (n+1))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * n.factorial)) * ENNReal.ofReal (Real.exp (-‖z‖^2)) *
        ∫⁻ r, ∫⁻ G, ENNReal.ofReal (‖(Matrix.of G).charpoly.eval z‖^2) * H z r (Matrix.of G)
          ∂gaussMat (Fin n) (Fin n) ∂gaussVec (Fin n) := by
  let F' (A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) (z : ℂ) := F (A.submatrix (front n) (front n)) z
  have mF : Measurable (Function.uncurry F') := by
    refine hF.comp (Measurable.prodMk ?_ measurable_snd)
    exact ((continuous_id.matrix_submatrix _ _).measurable).comp measurable_fst
  let W (A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) (z : ℂ) :=
    ENNReal.ofReal (∏ i, ∏ j, weight (A i j - (0 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) i j) ^ 2) *
      F' A z
  have mW : Measurable (Function.uncurry W) := by
    apply Measurable.mul _ mF
    unfold weight
    fun_prop
  have s : (∫⁻ G, ((eigenvalues (Matrix.of G)).map (F (Matrix.of G))).sum
      ∂gaussMat (Fin (n+1)) (Fin (n+1))) =
      ∫⁻ G, ((Matrix.of G).charpoly.roots.map (F' (Matrix.of G))).sum
        ∂gaussMat (Unit ⊕ Fin n) (Unit ⊕ Fin n) := by
    rw [← (gaussMat_reindex (front n)).lintegral_comp (measurable_marked_sum mF)]
    refine lintegral_congr fun G => ?_
    have e : (Matrix.of fun i j => G ((front n).symm i) ((front n).symm j)).submatrix
        (front n) (front n) = Matrix.of G := by ext i j; simp
    have q := reindex_roots (front n) (Matrix.of fun i j => G ((front n).symm i) ((front n).symm j))
    rw [e] at q
    simp only [F', e]
    rw [q]; rfl
  have t := lintegral_gaussMat_shift
    (fun i j => (0 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) i j) (measurable_marked_sum mF)
  have z0 : (fun i j => (0 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) i j) = 0 := rfl
  simp only [z0, zero_add] at t
  rw [s, t]
  refine Eq.trans (lintegral_congr fun _ => Multiset.sum_map_mul_left.symm)
    ((lintegral_flatSchur mW).trans ?_)
  refine lintegral_congr_ae (h.mono fun z hz => ?_)
  dsimp only
  simp_rw [W, free_columns mF z _ (hz.mono fun G hG h0 r => hG h0 _ r), ← mul_assoc, zero_line,
    mul_assoc]
  rw [lintegral_mul_const _ continuous_chartDensity.measurable.ennreal_ofReal]
  have o := lintegral_chartLaw (ι := Fin n) (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one, lintegral_const, measure_univ] at o
  rw [← o, one_mul, Fintype.card_fin]

end SparseEdge.Bulk.Overlap
