module

public import SparseEdge.Bulk.Frame

@[expose] public section


/-! # Unitarity and integration for successive line frames -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace SparseEdge.Bulk

variable {n k : ℕ}

private lemma emptyFrame_eq (n : ℕ) :
    emptyFrame n = (1 : Square n).submatrix (Equiv.refl _) (Equiv.emptySum (Fin 0) (Fin n)) := by
  ext i (j | j)
  · exact Fin.elim0 j
  · rfl

lemma emptyFrame_star_mul (n : ℕ) : (emptyFrame n)ᴴ * emptyFrame n = 1 := by
  rw [emptyFrame_eq, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_one, Matrix.one_mul, submatrix_one_equiv]

lemma emptyFrame_mul_star (n : ℕ) : emptyFrame n * (emptyFrame n)ᴴ = 1 := by
  rw [emptyFrame_eq, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_one, Matrix.one_mul, submatrix_one_equiv]

variable (x : Fin (n+k) → ℂ) (U : Frame n k)

lemma joinFrame_star_mul (h : Uᴴ * U = 1) : (joinFrame x U)ᴴ * joinFrame x U = 1 := by
  rw [joinFrame, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (chartU x)ᴴ, chartU_star_mul, Matrix.one_mul,
    fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [h, submatrix_one_equiv]

lemma joinFrame_mul_star (h : U * Uᴴ = 1) : joinFrame x U * (joinFrame x U)ᴴ = 1 := by
  rw [joinFrame, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks _ _ _ _),
    fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [h, chartU_mul_star, submatrix_one_equiv]

/-- Include the old column indices after adjoining a new first column. -/
def tailColumn (n k : ℕ) (j : Fin k ⊕ Fin n) : Fin (k+1) ⊕ Fin n :=
  (firstColumn n k).symm (.inr j)

@[simp] lemma tailColumn_inl (j : Fin k) :
    tailColumn n k (.inl j) = .inl j.succ := rfl

@[simp] lemma tailColumn_inr (j : Fin n) :
    tailColumn n k (.inr j) = .inr j := rfl

lemma joinFrame_zero (i : Fin (n+(k+1))) :
    joinFrame x U i (.inl 0) = chartVec x (front (n+k) i) := by
  simp [joinFrame, show firstColumn n k (.inl 0) = .inl () from rfl,
    Matrix.mul_apply, Fintype.sum_sum_type, chartVec, Matrix.col]

lemma joinFrame_tail (i : Fin (n+(k+1))) (j : Fin k ⊕ Fin n) :
    joinFrame x U i (tailColumn n k j) = (chartV x * U) (front (n+k) i) j := by
  simp [joinFrame, tailColumn, Matrix.mul_apply, Fintype.sum_sum_type, chartV]

lemma joinFrame_succ (i : Fin (n+(k+1))) (j : Fin k) :
    joinFrame x U i (.inl j.succ) = (chartV x * U) (front (n+k) i) (.inl j) :=
  joinFrame_tail x U i (.inl j)

lemma joinFrame_inr (i : Fin (n+(k+1))) (j : Fin n) :
    joinFrame x U i (.inr j) = (chartV x * U) (front (n+k) i) (.inr j) :=
  joinFrame_tail x U i (.inr j)

lemma remaining_joinFrame :
    remaining (joinFrame x U) = (chartV x * remaining U).submatrix (front (n+k)) id := by
  ext i j
  exact joinFrame_inr x U i j

private lemma restrict_conj {α β γ : Type} [Fintype α] (M : Matrix α α ℂ)
    (A : Matrix α β ℂ) (e : γ → β) :
    (Aᴴ * M * A).submatrix e e = (A.submatrix id e)ᴴ * M * A.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply]

lemma joinFrame_conj_tail (M : Square (n+(k+1))) (x : Fin (n+k) → ℂ) (U : Frame n k) :
    ((joinFrame x U)ᴴ * M * joinFrame x U).submatrix (tailColumn n k) (tailColumn n k) =
      Uᴴ * compress (frontMatrix M) x * U := by
  have ht : (joinFrame x U).submatrix id (tailColumn n k) =
      (chartV x * U).submatrix (front (n+k)) id := by
    ext i j
    exact joinFrame_tail x U i j
  have hm : M = (frontMatrix M).submatrix (front (n+k)) (front (n+k)) := by
    ext i j
    simp [frontMatrix]
  rw [restrict_conj, ht, conjTranspose_submatrix]
  conv_lhs => rw [hm, submatrix_mul_equiv, submatrix_mul_equiv]
  simp [compress, conjTranspose_mul, Matrix.mul_assoc]

lemma reduced_joinFrame (M : Square (n+(k+1))) (x : Fin (n+k) → ℂ) (U : Frame n k) :
    reduced M (joinFrame x U) = reduced (compress (frontMatrix M) x) U := by
  have h := congrArg (fun A => A.submatrix Sum.inr Sum.inr) (joinFrame_conj_tail M x U)
  rw [restrict_conj, restrict_conj, submatrix_submatrix] at h
  have he : tailColumn n k ∘ Sum.inr = Sum.inr := by funext j; rfl
  rw [he] at h
  exact h

lemma continuous_joinFrame : Continuous (Function.uncurry (@joinFrame n k)) := by
  have hv := continuous_chartV (ι := Fin (n+k))
  have hc := continuous_chartVec (ι := Fin (n+k))
  apply continuous_matrix
  intro i j
  cases j with
  | inl j =>
    cases j using Fin.cases with
    | zero => simp only [Function.uncurry, joinFrame_zero]; fun_prop
    | succ j => simp only [Function.uncurry, joinFrame_succ, Matrix.mul_apply]; fun_prop
  | inr j => simp only [Function.uncurry, joinFrame_inr, Matrix.mul_apply]; fun_prop

instance (n k : ℕ) : IsProbabilityMeasure (frameLaw n k) := by
  induction k with
  | zero => rw [frameLaw]; infer_instance
  | succ k ih =>
    rw [frameLaw, Measure.isProbabilityMeasure_map_iff continuous_joinFrame.measurable.aemeasurable]
    infer_instance

lemma ae_frameLaw_unitary (n k : ℕ) :
    ∀ᵐ U ∂frameLaw n k, Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  induction k with
  | zero => simp [frameLaw, emptyFrame_star_mul, emptyFrame_mul_star]
  | succ k ih =>
    rw [frameLaw, ae_map_iff continuous_joinFrame.measurable.aemeasurable]
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae ih] with p hp
      exact ⟨joinFrame_star_mul p.1 p.2 hp.1, joinFrame_mul_star p.1 p.2 hp.2⟩
    · apply IsClosed.measurableSet
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)

lemma lintegral_frameLaw_zero (F : Frame n 0 → ℝ≥0∞) :
    (∫⁻ U, F U ∂frameLaw n 0) = F (emptyFrame n) := by
  rw [frameLaw, lintegral_dirac]

lemma lintegral_frameLaw_succ {F : Frame n (k+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ U, F U ∂frameLaw n (k+1)) =
      ∫⁻ x, ∫⁻ U, F (joinFrame x U) ∂frameLaw n k ∂chartLaw (Fin (n+k)) := by
  rw [frameLaw, lintegral_map hF continuous_joinFrame.measurable]
  exact lintegral_prod _ (hF.comp continuous_joinFrame.measurable).aemeasurable

end SparseEdge.Bulk
