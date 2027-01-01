module

public import SparseEdge.Giant.Form
public import SparseEdge.Resolvent.Core

@[expose] public section


/-! # The inverse and the resolvent

Let X be the inverse of Q and s its least singular value. Then X = QᴴK(Qᴴ)+η²K(Q)X, so a combination uᵀX of the rows is
bounded by the same combination of the rows of the resolvent of the Hermitization at iη, with the factor 1+(η/s)²
(`inverse_row`). For one row the Ward identity gives a diagonal entry of the resolvent (`inverse_one`). -/
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace SparseEdge.Giant
open Resolvent
variable {n : ℕ} {Q X : Matrix (Fin n) (Fin n) ℂ} {η s : ℝ}

section
variable (hs : 0 < s) (low : ∀ v, s*‖v‖ ≤ ‖lift Q v‖) (hX : Q*X = 1)
include hs low hX

/-- The norm of the adjoint of the inverse. -/
lemma inverse_adj (v : EuclideanSpace ℂ (Fin n)) : ‖lift Xᴴ v‖ ≤ s⁻¹*‖v‖ := by
  rcases eq_or_ne (lift Xᴴ v) 0 with e | e
  · rw [e, norm_zero]; positivity
  have p : 0 < ‖lift Xᴴ v‖ := norm_pos_iff.2 e
  have a : ‖lift Xᴴ v‖^2 ≤ ‖v‖*‖lift X (lift Xᴴ v)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v (lift X (lift Xᴴ v))
    rwa [← lift_adj, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
  have b := low (lift X (lift Xᴴ v))
  rw [← lift_mul Q X, hX, show lift (1 : Matrix (Fin n) (Fin n) ℂ) (lift Xᴴ v) = lift Xᴴ v from
    WithLp.ofLp_injective _ (by simp [lift])] at b
  rw [← inv_mul_le_iff₀ (by positivity), inv_inv, mul_comm]
  have c : s*(‖lift Xᴴ v‖*‖lift Xᴴ v‖) ≤ ‖v‖*‖lift Xᴴ v‖ := by
    calc _ ≤ s*(‖v‖*‖lift X (lift Xᴴ v)‖) := by rw [← sq]; gcongr
      _ = ‖v‖*(s*‖lift X (lift Xᴴ v)‖) := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right (by linarith) p

lemma inverse_apply (b : Fin n → ℂ) : ∑ j, ‖∑ i, b i*X i j‖^2 ≤ (s⁻¹)^2*∑ i, ‖b i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (inverse_adj hs low hX (WithLp.toLp 2 fun i => star (b i))) 2
  rw [mul_pow, norm_lift, EuclideanSpace.norm_sq_eq] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by simp))
  refine sum_congr rfl fun j _ => ?_
  rw [← norm_star, star_sum]; congr 2
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- **A combination of the rows of the inverse.** -/
theorem inverse_row (he : 0 < η) (u : Fin n → ℂ) :
    ∑ j, ‖∑ i, u i*X i j‖^2 ≤ (1+(η/s)^2)*∑ j, ‖∑ i, u i*res η Q (.inr i) j‖^2 := by
  have e : X = Qᴴ*K η Qᴴ+((η^2:ℝ):ℂ) • (K η Q*X) := by
    have p := K_push he Qᴴ
    rw [conjTranspose_conjTranspose] at p
    calc X = K η Q*gram η Q*X := by rw [K_gram he, Matrix.one_mul]
      _ = K η Q*Qᴴ*(Q*X)+((η^2:ℝ):ℂ) • (K η Q*X) := by
        simp only [Resolvent.gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; simp
      _ = _ := by rw [hX, Matrix.mul_one, p]
  let a (j : Fin n) := ∑ i, u i*res η Q (.inr i) (.inl j)
  let b (j : Fin n) := ∑ i, u i*res η Q (.inr i) (.inr j)
  let c (j : Fin n) := ∑ i, b i*X i j
  have r (j) : ∑ i, u i*X i j = a j-(η*Complex.I)*c j := by
    have k : ∑ i, u i*((η^2:ℝ):ℂ)*(K η Q*X) i j = -((η*Complex.I)*c j) := by
      simp only [c, b, res_blocks he, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum,
        sum_mul]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      linear_combination (η:ℂ)^2*u i*K η Q i l*X l j*Complex.I_mul_I
    rw [sub_eq_add_neg, ← k, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [e]
    simp only [res_blocks he, fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have t0 : 0 < (η/s)^2 := by positivity
  have pt (j) : ‖∑ i, u i*X i j‖^2 ≤ (1+(η/s)^2)*‖a j‖^2+(1+((η/s)^2)⁻¹)*(η^2*‖c j‖^2) := by
    rw [r]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a j) ((η*Complex.I)*c j)) 2
    have n1 : ‖(η*Complex.I)*c j‖^2 = η^2*‖c j‖^2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
    have amgm : 2*‖a j‖*‖(η*Complex.I)*c j‖ ≤ (η/s)^2*‖a j‖^2+((η/s)^2)⁻¹*‖(η*Complex.I)*c j‖^2 := by
      have e : (η/s)^2*‖a j‖^2+((η/s)^2)⁻¹*‖(η*Complex.I)*c j‖^2-2*‖a j‖*‖(η*Complex.I)*c j‖ =
          ((η/s)*‖a j‖-(η/s)⁻¹*‖(η*Complex.I)*c j‖)^2 := by field_simp; ring
      linarith [sq_nonneg ((η/s)*‖a j‖-(η/s)⁻¹*‖(η*Complex.I)*c j‖)]
    rw [← n1]; linarith
  have C := inverse_apply hs low hX b
  rw [Fintype.sum_sum_type]
  calc _ ≤ (1+(η/s)^2)*∑ j, ‖a j‖^2+(1+((η/s)^2)⁻¹)*(η^2*∑ j, ‖c j‖^2) := by
        refine (sum_le_sum fun j _ => pt j).trans_eq ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ (1+(η/s)^2)*∑ j, ‖a j‖^2+(1+((η/s)^2)⁻¹)*(η^2*((s⁻¹)^2*∑ i, ‖b i‖^2)) := by gcongr
    _ = _ := by simp only [a, b]; field_simp; ring

/-- **One row of the inverse.** -/
theorem inverse_one (he : 0 < η) (i : Fin n) :
    ∑ j, ‖X i j‖^2 ≤ (1+(η/s)^2)*((res η Q (.inr i) (.inr i)).im/η) := by
  have h := inverse_row hs low hX he (Pi.single i 1)
  have w := (ward (H := herm Q) (herm_isHermitian Q) he (.inr i)).2
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
  rw [eq_div_iff he.ne', mul_comm]; exact w

end
/-! ### The Cauchy-Schwarz inequality for the resolvent -/

lemma form_eq {η : ℝ} (he : 0 < η) (Q : Matrix (Fin n) (Fin n) ℂ) (w v : EuclideanSpace ℂ (Fin n)) :
    ⟪w, v⟫_ℂ = ⟪lift Q (lift (K η Q) w), lift Q v⟫_ℂ+((η^2:ℝ):ℂ)*⟪lift (K η Q) w, v⟫_ℂ := by
  have hw : w = lift Qᴴ (lift Q (lift (K η Q) w))+((η^2:ℝ):ℂ) • lift (K η Q) w := by
    have : lift (gram η Q*K η Q) w = w := by rw [gram_K he]; exact WithLp.ofLp_injective _ (by simp [lift])
    rw [← lift_mul]
    conv_lhs => rw [← this, lift_mul]
    generalize lift (K η Q) w = x
    simp only [Resolvent.gram, lift, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    congr 2; exact WithLp.ofLp_injective _ (by simp)
  conv_lhs => rw [hw]
  rw [inner_add_left, lift_adj, inner_smul_left, Complex.conj_ofReal]

/-- The value of the inverse form. -/
lemma form_self {η : ℝ} (he : 0 < η) (Q : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    (⟪w, lift (K η Q) w⟫_ℂ).re = ‖lift Q (lift (K η Q) w)‖^2+η^2*‖lift (K η Q) w‖^2 := by
  have a (x : EuclideanSpace ℂ (Fin n)) : ⟪x, x⟫_ℂ = ((‖x‖^2:ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [form_eq he, a, a, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- **The Cauchy-Schwarz inequality** for the form QᴴQ+η². -/
lemma form_le {η : ℝ} (he : 0 < η) (Q : Matrix (Fin n) (Fin n) ℂ) (w v : EuclideanSpace ℂ (Fin n)) :
    ‖⟪w, v⟫_ℂ‖^2 ≤ (⟪w, lift (K η Q) w⟫_ℂ).re*(‖lift Q v‖^2+η^2*‖v‖^2) := by
  rw [form_self he, form_eq he Q w v]
  set x := lift (K η Q) w
  have a := norm_inner_le_norm (𝕜 := ℂ) (lift Q x) (lift Q v)
  have b := norm_inner_le_norm (𝕜 := ℂ) x v
  have c : ‖⟪lift Q x, lift Q v⟫_ℂ+((η^2:ℝ):ℂ)*⟪x, v⟫_ℂ‖ ≤ ‖lift Q x‖*‖lift Q v‖+(η*‖x‖)*(η*‖v‖) := by
    refine (norm_add_le _ _).trans (add_le_add a ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ η^2*(‖x‖*‖v‖) := by gcongr
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) c 2).trans ?_
  nlinarith [sq_nonneg (‖lift Q x‖*(η*‖v‖)-(η*‖x‖)*‖lift Q v‖)]

/-- The unit vectors give the diagonal. -/
lemma form_diag {η : ℝ} (he : 0 < η) (Q : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ⟪EuclideanSpace.single i (1:ℂ), lift (K η Q) (EuclideanSpace.single i 1)⟫_ℂ = K η Q i i ∧
      (res η Q (.inr i) (.inr i)).im = η*(K η Q i i).re ∧ 0 ≤ (K η Q i i).re := by
  have k : ⟪EuclideanSpace.single i (1:ℂ), lift (K η Q) (EuclideanSpace.single i 1)⟫_ℂ = K η Q i i := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]; simp [lift, toLpLin_apply]
  refine ⟨k, ?_, ?_⟩
  · rw [res_blocks he, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]; simp [Complex.mul_im]
  · rw [← k, form_self he]; positivity

/-- **The comparison of two diagonals.** It is enough to compare the forms at one vector with the right entry. -/
lemma diag_le {η C : ℝ} (he : 0 < η) {Q N : Matrix (Fin n) (Fin n) ℂ} {i : Fin n} (hC : 0 ≤ C)
    {v : EuclideanSpace ℂ (Fin n)} (hi : v i = K η Q i i)
    (hv : ‖lift N v‖^2+η^2*‖v‖^2 ≤ C*(‖lift Q (lift (K η Q) (EuclideanSpace.single i 1))‖^2+
      η^2*‖lift (K η Q) (EuclideanSpace.single i 1)‖^2)) :
    (res η Q (.inr i) (.inr i)).im ≤ C*(res η N (.inr i) (.inr i)).im := by
  obtain ⟨q1, q2, q3⟩ := form_diag he Q i
  obtain ⟨n1, n2, n3⟩ := form_diag he N i
  have h := form_le he N (EuclideanSpace.single i 1) v
  rw [n1, EuclideanSpace.inner_single_left, map_one, one_mul, hi] at h
  rw [← form_self he, q1] at hv
  rw [q2, n2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  rcases q3.eq_or_lt with z | z
  · rw [← z]; positivity
  refine le_of_mul_le_mul_right ?_ z
  calc _ = (K η Q i i).re^2 := (sq _).symm
    _ ≤ ‖K η Q i i‖^2 := by gcongr; exact Complex.re_le_norm _
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hv n3)
    _ = _ := by ring

/-- A perturbation below the width changes the diagonal by a bounded factor. -/
lemma diag_near {η : ℝ} (he : 0 < η) {Q N : Matrix (Fin n) (Fin n) ℂ} (h : ∀ u, ‖lift N u-lift Q u‖ ≤ η*‖u‖) (i : Fin n) :
    (res η Q (.inr i) (.inr i)).im ≤ 3*(res η N (.inr i) (.inr i)).im := by
  refine diag_le he (by norm_num) (v := lift (K η Q) (EuclideanSpace.single i 1)) (by simp [lift, toLpLin_apply]) ?_
  set x := lift (K η Q) (EuclideanSpace.single i 1)
  have a := (norm_le_norm_add_norm_sub' (lift N x) (lift Q x)).trans (add_le_add_right (h x) _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) a 2, sq_nonneg (‖lift Q x‖-η*‖x‖), sq_nonneg ‖lift Q x‖]

end SparseEdge.Giant
