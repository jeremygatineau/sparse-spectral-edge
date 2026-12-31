module

public import SparseEdge.Resolvent.Deletion

@[expose] public section


/-! # Deleting one vertex: the squared diagonal

Let `A` and `C` be the inputs of the row and the column of the vertex `k`. The block formula `res_split` expresses the
change of the resolvent by the inverse of a 2 by 2 matrix, which is bounded if the mixed entry is not small. By the
Ward identity the diagonal entries then change by `O((A+C)/η)` in total. So the sum of their squares changes by
`O(M (A+C)/η)` if all entries are at most `M` (`paired_square_change`). -/

noncomputable section
open Matrix Finset
namespace SparseEdge.Green.Micro
open Resolvent

variable {n : ℕ} {η : ℝ} (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)

lemma regular_inverse {w : ℂ} {A C : ℝ} (hw : 1/2 ≤ ‖w‖)
    (ha : A ∈ Set.Icc (0:ℝ) 1) (hc : C ∈ Set.Icc (0:ℝ) 1) (i j : Fin 2) : ‖(approx w A C)⁻¹ i j‖ ≤ 4 := by
  have hd : 1/4 ≤ ‖w‖^2 + A*C := by nlinarith [mul_nonneg ha.1 hc.1]
  have h : 0 < ‖w‖^2 + A*C := by linarith
  have real {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |x/(‖w‖^2+A*C)| ≤ 4 := by
    rw [abs_div, abs_of_nonneg hx.1, abs_of_pos h, div_le_iff₀ h]
    linarith [hx.2]
  have a := real ha
  have c := real hc
  have b : ‖w/(↑(‖w‖^2+A*C) : ℂ)‖ ≤ 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_iff₀ h]
    nlinarith [mul_nonneg ha.1 hc.1]
  rw [approx_inv]
  generalize ‖w‖^2 + A*C = r at a b c ⊢
  fin_cases i <;> fin_cases j
  · simpa [approx, abs_div] using c
  · simpa [approx] using b
  · simpa [approx] using b
  · simpa [approx, abs_div] using a

/-- The change of the retained diagonal is a product of three small matrices. -/
lemma diagonal_change (he : 0 < η) (hs : ∀ i j, ‖(schur k Q η)⁻¹ i j‖ ≤ 4) :
    let a := schurInput (herm (deleted k Q)) η (incident k Q)
    η*(∑ j, ‖res η Q (keep k j) (keep k j)-res η (deleted k Q) j j‖) ≤ 8*(a 0+a 1-2*η) := by
  intro a
  let U := res η (deleted k Q)*incident k Q
  let V := (incident k Q)ᴴ*res η (deleted k Q)
  have e (j : Copy n) : ‖res η Q (keep k j) (keep k j) - res η (deleted k Q) j j‖ ≤
      ∑ i, 4 * (‖U j i‖^2 + ‖V i j‖^2) := by
    have t := congrFun (congrFun (congrArg toBlocks₂₂ (res_split k Q he).2) j) j
    rw [toBlocks_fromBlocks₂₂, Matrix.add_apply, Matrix.mul_assoc (_*_*_)] at t
    rw [show res η Q (keep k j) (keep k j) = _ from t, add_sub_cancel_left]
    change ‖(U * (schur k Q η)⁻¹ * V) j j‖ ≤ _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have b (i l : Fin 2) : ‖U j i * (schur k Q η)⁻¹ i l * V l j‖ ≤ 2*(‖U j i‖^2 + ‖V l j‖^2) := by
      rw [norm_mul, norm_mul, mul_right_comm]
      refine (mul_le_mul_of_nonneg_left (hs i l) (by positivity)).trans ?_
      linarith only [sq_nonneg (‖U j i‖ - ‖V l j‖)]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_mul]
    linarith only [norm_add_le (U j 0 * (schur k Q η)⁻¹ 0 0 * V 0 j) (U j 1 * (schur k Q η)⁻¹ 1 0 * V 0 j),
      norm_add_le (U j 0 * (schur k Q η)⁻¹ 0 1 * V 1 j) (U j 1 * (schur k Q η)⁻¹ 1 1 * V 1 j),
      b 0 0, b 0 1, b 1 0, b 1 1]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => e j) he.le).trans_eq ?_
  have c (i : Fin 2) : η * ∑ j, ‖U j i‖^2 = a i-η := by
    change _ = η+_-η; rw [add_sub_cancel_left]; exact ward_col (herm_isHermitian _) he _ i
  have r (i : Fin 2) : η * ∑ j, ‖V i j‖^2 = a i-η := by
    change _ = η+_-η; rw [add_sub_cancel_left]; exact ward_row (herm_isHermitian _) he _ i
  rw [sum_comm]
  simp only [Fin.sum_univ_two, ← mul_sum, sum_add_distrib]
  linear_combination 4*c 0 + 4*c 1 + 4*r 0 + 4*r 1

/-- The change of the sum of the squared diagonal entries, including the entry of the deleted vertex. -/
theorem paired_square_change (he : 0 < η) (hw : 1/2 ≤ ‖schurShift k Q η‖)
    (small : ∀ i, schurInput (herm (deleted k Q)) η (incident k Q) i ≤ 1) {M : ℝ} (hm : 0 ≤ M)
    (x : ∀ j, imagDiag η Q j ≤ M) (y : ∀ j, imagDiag η (deleted k Q) j ≤ M) :
    let a := schurInput (herm (deleted k Q)) η (incident k Q)
    η*|(∑ j, imagDiag η Q j^2)-∑ j, imagDiag η (deleted k Q) j^2| ≤ η*M^2+16*M*(a 0+a 1-2*η) := by
  intro a
  let E j := ‖res η Q (keep k j) (keep k j) - res η (deleted k Q) j j‖
  have bound : η * (∑ j, E (Sum.inl j)) ≤ 8 * (a 0 + a 1 - 2*η) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ he.le) (diagonal_change k Q he fun i j => ?_)
    · rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
    · rw [(paired_parameters k Q he).1]
      have pos (i) := he.le.trans (le_schurInput (herm_isHermitian (deleted k Q)) he (incident k Q) i)
      exact regular_inverse hw ⟨pos 0, small 0⟩ ⟨pos 1, small 1⟩ i j
  have step (j : Fin n) : |imagDiag η Q (k.succAbove j)^2-imagDiag η (deleted k Q) j^2| ≤ 2*M*E (.inl j) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (imagDiag_nonneg he _ _) (imagDiag_nonneg he _ _))]
    exact mul_le_mul (by rw [two_mul]; exact add_le_add (x _) (y _)) (Complex.abs_im_le_norm
      (res η Q (keep k (.inl j)) (keep k (.inl j)) - res η (deleted k Q) (.inl j) (.inl j)))
      (abs_nonneg _) (by positivity)
  rw [Fin.sum_univ_succAbove _ k, add_sub_assoc, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    ((abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (imagDiag_nonneg he _ _) (x k) 2))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => step j)))) he.le).trans ?_
  rw [mul_add, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*M)]

end SparseEdge.Green.Micro
