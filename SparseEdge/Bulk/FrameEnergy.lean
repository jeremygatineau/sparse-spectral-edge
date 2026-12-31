module

public import SparseEdge.Bulk.FrameLaw

@[expose] public section


/-! # Squared residuals in Schur coordinates -/

noncomputable section
open Matrix Finset
namespace SparseEdge.Bulk

variable {n k : ℕ}

@[simp] theorem schurEnergy_zero (M : Square (n+0)) (z : Fin 0 → ℂ) (U : Frame n 0) :
    schurEnergy M z U = 0 := by simp [schurEnergy]

theorem schurEnergy_nonneg (M : Square (n+k)) (z : Fin k → ℂ) (U : Frame n k) :
    0 ≤ schurEnergy M z U := by
  unfold schurEnergy
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

@[fun_prop] theorem continuous_schurEnergy {X : Type*} [TopologicalSpace X]
    {M : X → Square (n+k)} {z : X → Fin k → ℂ} {U : X → Frame n k}
    (hM : Continuous M) (hz : Continuous z) (hU : Continuous U) :
    Continuous (fun t => schurEnergy (M t) (z t) (U t)) := by
  unfold schurEnergy
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split
  · split <;> simp only [Matrix.mul_apply, conjTranspose_apply] <;> fun_prop
  · exact continuous_const

private theorem rotate_sq (U : Frame n k) (hv : U * Uᴴ = 1) (v : Fin (n+k) → ℂ) :
    ∑ a, ‖v a‖ ^ 2 = ∑ j, ‖(Uᴴ *ᵥ v) j‖ ^ 2 := by
  have h {α : Type} [Fintype α] (y : α → ℂ) :
      ((∑ a, ‖y a‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
    simp [dotProduct, ← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [h, h, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
    vecMul_vecMul, hv, vecMul_one]

private theorem residual_sq (M : Square (n+k)) (w : ℂ) (U : Frame n k)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (i : Fin k) (c : Fin k ⊕ Fin n → ℂ) :
    ∑ a, ‖((M - w • (1 : Square (n+k))) *ᵥ U.col (.inl i) - U *ᵥ c) a‖ ^ 2 =
      ∑ j, ‖(Uᴴ * M * U) j (.inl i) - (if j = .inl i then w else 0) - c j‖ ^ 2 := by
  rw [rotate_sq U hv, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hu, one_mulVec,
    ← col_mul_eq_mulVec_col, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_mul, Matrix.smul_mul, hu]
  refine sum_congr rfl fun j _ => ?_
  change ‖(Uᴴ * M * U - w • (1 : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℂ))
    j (.inl i) - c j‖ ^ 2 = _
  simp [Matrix.one_apply, mul_ite]

/-- Completing the square in the strictly lower triangular coefficients of
the marked columns. Each earlier component has its own independent center. -/
theorem schurEnergy_complete_square (M : Square (n+k)) (z : Fin k → ℂ) (U : Frame n k)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (D : Fin k → Fin k → ℂ)
    (hD : ∀ i j, i ≤ j → D i j = 0) :
    ∑ i, ∑ a, ‖((M - z i • (1 : Square (n+k))) * markedFrame U) a i -
        ∑ j, D i j * markedFrame U a j‖ ^ 2 =
      schurEnergy M z U + ∑ i, ∑ j ∈ univ.filter (· < i),
        ‖D i j - (Uᴴ * M * U) (.inl j) (.inl i)‖ ^ 2 := by
  rw [schurEnergy, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let c : Fin k ⊕ Fin n → ℂ := Sum.elim (D i) (fun _ => 0)
  have hc (a : Fin (n+k)) : ∑ j, D i j * markedFrame U a j = (U *ᵥ c) a := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, c, markedFrame, mul_comm]
  simp_rw [hc]
  refine (residual_sq M (z i) U hu hv i c).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_right_comm, sum_filter,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : i ≤ j
    · simp [c, hD i j h, Fin.le_def.mp h, not_lt.mpr h]
    · simp [c, lt_of_not_ge h, (lt_of_not_ge h).ne, show ¬ i.val ≤ j.val from h,
        norm_sub_rev (D i j)]
  · refine sum_congr rfl fun j _ => ?_
    simp [c, i.isLt.le]

private theorem first_sq (M : Square (n+(k+1))) (w : ℂ) (x : Fin (n+k) → ℂ)
    (U : Frame n k) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    ∑ j, ‖((joinFrame x U)ᴴ * M * joinFrame x U) j (.inl 0) -
        (if j = .inl 0 then w else 0)‖ ^ 2 =
      ∑ a, ‖w * chartVec x a - (frontMatrix M *ᵥ chartVec x) a‖ ^ 2 := by
  have hr := residual_sq M w (joinFrame x U) (joinFrame_star_mul x U hu)
    (joinFrame_mul_star x U hv) 0 0
  simp only [mulVec_zero, sub_zero, Pi.zero_apply, sub_mulVec, smul_mulVec, one_mulVec] at hr
  rw [← hr, ← Equiv.sum_comp (front (n+k))]
  have hc : (joinFrame x U).col (.inl 0) = chartVec x ∘ front (n+k) :=
    funext (joinFrame_zero x U)
  refine sum_congr rfl fun a _ => ?_
  rw [hc, frontMatrix, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply,
    show (front (n.add k)).symm (front (n+k) a) = a from (front (n+k)).symm_apply_apply a,
    norm_sub_rev]
  rfl

/-- The first marked column contributes its line weight. The remaining
columns use the source compressed to the orthogonal complement. -/
theorem schurEnergy_join (M : Square (n+(k+1))) (w : ℂ) (z : Fin k → ℂ)
    (x : Fin (n+k) → ℂ) (U : Frame n k) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    Real.exp (-schurEnergy M (Fin.cons w z) (joinFrame x U)) =
      lineWeight (frontMatrix M) w x * Real.exp (-schurEnergy (compress (frontMatrix M) x) z U) := by
  rw [schurEnergy, Fin.sum_univ_succ, neg_add, Real.exp_add, lineWeight]
  apply congrArg₂ (· * ·)
  · simp only [Fin.val_zero, Nat.zero_le, ite_true, Fin.cons_zero, first_sq M w x U hu hv]
    rfl
  · rw [schurEnergy, ← joinFrame_conj_tail]
    apply congrArg Real.exp
    apply congrArg Neg.neg
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fintype.sum_sum_type]
    simp [i.isLt.le]

end SparseEdge.Bulk
