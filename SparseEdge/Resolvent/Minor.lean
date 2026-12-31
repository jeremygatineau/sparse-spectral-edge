module

public import SparseEdge.Resolvent.Core

@[expose] public section


/-! # The resolvent of a Hermitian matrix without some coordinates

*Block inversion.* For a Hermitian block matrix `[[A, V], [Vᴴ, D]]` the resolvent is given by the resolvent of `D` and
the Schur complement `S = A - iη - V G(D) Vᴴ` (`G_fromBlocks`). The trace changes by `tr S⁻¹(1 + V G(D)² Vᴴ)`
(`trace_G_fromBlocks`).

*One coordinate.* Deleting the coordinate `k` of a Hermitian matrix `H` subtracts `Gᵢₖ Gₖⱼ / Gₖₖ` from the entry
`Gᵢⱼ` of `G = (H - iη)⁻¹` (`reduced_minor`). By the Ward identity the sum of these corrections along any injective list
of entries is at most `1/η` (`deletion_bound`). So the size of the matrix does not enter. Two matrices that differ in
one row and its column have the same minor, hence their resolvents differ by at most `2/η` in this sense
(`change_bound`). -/
noncomputable section
open Matrix Finset
namespace SparseEdge.Resolvent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {H H' : Matrix ι ι ℂ} {η : ℝ}

/-! ### Block inversion -/

section
variable {A : Matrix ι ι ℂ} {V : Matrix ι κ ℂ} {D : Matrix κ κ ℂ} (hA : A.IsHermitian) (hD : D.IsHermitian) (he : 0 < η)
include hA hD he

/-- **The resolvent of a Hermitian block matrix**, with the Schur complement `S` of the second block. -/
theorem G_fromBlocks :
    let S := shift A η-V*G D η*Vᴴ
    IsUnit S.det ∧ G (fromBlocks A V Vᴴ D) η =
      fromBlocks S⁻¹ (-(S⁻¹*V*G D η)) (-(G D η*Vᴴ*S⁻¹)) (G D η+G D η*Vᴴ*S⁻¹*V*G D η) := by
  have e : shift (fromBlocks A V Vᴴ D) η = fromBlocks (shift A η) V Vᴴ (shift D η) := by
    ext (i | i) (j | j) <;> simp [shift, Matrix.one_apply]
  have h : (fromBlocks A V Vᴴ D).IsHermitian := by simp [IsHermitian, fromBlocks_conjTranspose, hA.eq, hD.eq]
  let := (shift D η).invertibleOfIsUnitDet (shift_unit hD he)
  let := (fromBlocks (shift A η) V Vᴴ (shift D η)).invertibleOfIsUnitDet (e ▸ shift_unit h he)
  let := invertibleOfFromBlocks₂₂Invertible (shift A η) V Vᴴ (shift D η)
  have u := isUnit_det_of_invertible (shift A η-V*⅟(shift D η)*Vᴴ)
  have b := invOf_fromBlocks₂₂_eq (shift A η) V Vᴴ (shift D η)
  simp only [invOf_eq_nonsing_inv] at u b
  exact ⟨u, by rw [G, e, b]; rfl⟩

/-- The trace of the resolvent of a Hermitian block matrix. -/
theorem trace_G_fromBlocks : (G (fromBlocks A V Vᴴ D) η).trace =
    (G D η).trace+((shift A η-V*G D η*Vᴴ)⁻¹*(1+V*(G D η*G D η)*Vᴴ)).trace := by
  rw [(G_fromBlocks hA hD he).2]
  set S := (shift A η-V*G D η*Vᴴ)⁻¹
  have b (A B C E) : (fromBlocks A B C E : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).trace = A.trace+E.trace := by simp [trace]
  have c : (G D η*Vᴴ*S*V*G D η).trace = (S*(V*(G D η*G D η)*Vᴴ)).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ S, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [b, trace_add, c, Matrix.mul_add, Matrix.mul_one, trace_add]
  ring

end

/-! ### Deletion of one coordinate -/

private lemma pivot (h : H.IsHermitian) (he : 0 < η) (k : ι) : G H η k k ≠ 0 :=
  fun z => by simpa [z] using diagonal_pos h he k

/-- The resolvent after deleting the coordinate `k`, extended by zeros. -/
def reduced (H : Matrix ι ι ℂ) (η : ℝ) (k : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => G H η i j-G H η i k*G H η k j/G H η k k

/-- `reduced` is the resolvent of the matrix without row and column `k`. -/
theorem reduced_minor (h : H.IsHermitian) (he : 0 < η) {e : κ → ι} (inj : Function.Injective e) {k : ι}
    (range : ∀ i, i ∉ Set.range e ↔ i = k) : (reduced H η k).submatrix e e = G (H.submatrix e e) η := by
  refine (inv_eq_right_inv ?_).symm
  ext i j
  have hi : e i ≠ k := fun hi => (range _).2 hi ⟨i, rfl⟩
  have eq : (shift H η*reduced H η k) (e i) (e j) = (1 : Matrix ι ι ℂ) (e i) (e j) := by
    simp only [Matrix.mul_apply, reduced, of_apply, mul_sub, sum_sub_distrib, ← mul_div_assoc, ← mul_assoc,
      ← sum_div, ← sum_mul]
    simp only [← Matrix.mul_apply, shift_G h he]
    simp [Matrix.one_apply, hi]
  rw [show (1 : Matrix κ κ ℂ) i j = (1 : Matrix ι ι ℂ) (e i) (e j) by simp [Matrix.one_apply, inj.eq_iff], ← eq,
    Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective e inj _ _ (fun b hb => ?_) fun b => ?_
  · simp [(range b).1 hb, reduced, pivot h he k]
  · simp [shift, Matrix.one_apply, inj.eq_iff]

variable {α : Type*} (s : Finset α) {u v : α → ι}

/-- Deleting one coordinate changes the entries along injective lists by at most `1/η` in total. -/
theorem deletion_bound (h : H.IsHermitian) (he : 0 < η) (k : ι) (hu : Function.Injective u)
    (hv : Function.Injective v) : ∑ j ∈ s, ‖G H η (u j) (v j)-reduced H η k (u j) (v j)‖ ≤ 1/η := by
  have c : ∑ j ∈ s, ‖G H η (u j) k‖^2 ≤ ∑ j, ‖G H η j k‖^2 :=
    sum_le_sum_of_injOn u hu.injOn (subset_univ _) (fun _ _ => le_rfl) fun _ _ _ => by positivity
  have r : ∑ j ∈ s, ‖G H η k (v j)‖^2 ≤ ∑ j, ‖G H η k j‖^2 :=
    sum_le_sum_of_injOn v hv.injOn (subset_univ _) (fun _ _ => le_rfl) fun _ _ _ => by positivity
  have w := ward h he k
  simp only [reduced, of_apply, sub_sub_cancel, norm_div, norm_mul, ← sum_div]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (pivot h he k)) he, one_mul]
  have p : 2*∑ j ∈ s, ‖G H η (u j) k‖*‖G H η k (v j)‖ ≤
      (∑ j ∈ s, ‖G H η (u j) k‖^2)+∑ j ∈ s, ‖G H η k (v j)‖^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith [two_mul_le_add_sq ‖G H η (u j) k‖ ‖G H η k (v j)‖]
  linarith only [mul_le_mul_of_nonneg_left (p.trans (add_le_add c r)) he.le,
    w.1, w.2, (le_abs_self _).trans (Complex.abs_im_le_norm (G H η k k))]

/-- Changing one row together with its column changes the entries by at most `2/η` in total. -/
theorem change_bound (h : H.IsHermitian) (h' : H'.IsHermitian) (he : 0 < η) (k : ι)
    (same : ∀ i, i ≠ k → ∀ j, j ≠ k → H i j = H' i j) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∑ j ∈ s, ‖G H η (u j) (v j)-G H' η (u j) (v j)‖ ≤ 2/η := by
  have eq : reduced H η k = reduced H' η k := by
    ext i j
    by_cases hi : i = k
    · subst hi; simp [reduced, pivot h he, pivot h' he]
    by_cases hj : j = k
    · subst hj; simp [reduced, pivot h he, pivot h' he]
    have r (i) : i ∉ Set.range (Subtype.val : {i // i ≠ k} → ι) ↔ i = k := by simp
    have e := (reduced_minor h he Subtype.val_injective r).trans
      ((congrArg (G · η) (by ext i j; exact same _ i.2 _ j.2)).trans (reduced_minor h' he Subtype.val_injective r).symm)
    exact congrFun (congrFun e ⟨i, hi⟩) ⟨j, hj⟩
  have q := deletion_bound s h' he k hu hv
  rw [← eq] at q
  refine le_trans ?_ ((add_le_add (deletion_bound s h he k hu hv) q).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [norm_sub_rev (G H' η _ _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end SparseEdge.Resolvent
