module

public import SparseEdge.Giant.Coordinates
public import SparseEdge.Giant.Inverse

@[expose] public section


/-! # The left approximate null vectors of a block, and their extension

Let N be block triangular on K ∪ O, with S the inverse of N[O,O], and L = N[K,O]S. If y is supported on K, then
N*(y-L*y) = (N[K,K])*y (`Cut.ext`), so approximate null vectors of the block extend to those of N. All of them lie, up to
a small error, in the range of W = b²(N[K,K]N[K,K]*+b²)⁻¹, if b is larger than the width (`smooth_near`). The columns of W are
small if the diagonal entries of the resolvent of N are bounded (`smooth_col`). -/
open Finset Matrix Real Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open Resolvent
variable {n : ℕ} {N S : Matrix (Fin n) (Fin n) ℂ} {K O : Finset (Fin n)} {s a b : ℝ}

/-! ### The extension -/

/-- S is the inverse of the block of N on O, and N is block triangular on K ∪ O. -/
structure Cut (N S : Matrix (Fin n) (Fin n) ℂ) (K O : Finset (Fin n)) (s : ℝ) : Prop where
  dis : Disjoint K O
  left : S*N = ind O
  right : ind O*N*S = ind O
  sup : ind O*S = S
  sup' : S*ind O = S
  out : ∀ i ∈ K, ∀ j ∉ K, j ∉ O → N i j = 0
  closed : ∀ i ∈ O, ∀ j ∉ O, N i j = 0
  one_le : 1 ≤ s
  bound : ∀ u, ‖lift Sᴴ u‖ ≤ s*‖u‖
  norm : ∀ u, ‖lift Nᴴ u‖ ≤ s*‖u‖

namespace Cut
variable (c : Cut N S K O s)
include c

/-- The part of the extension in O is supported there. -/
lemma part_off (u : EuclideanSpace ℂ (Fin n)) {i : Fin n} (hi : i ∉ O) : lift (ind K*N*S)ᴴ u i = 0 := by
  have : (ind K*N*S)ᴴ = ind O*(ind K*N*S)ᴴ := by
    nth_rw 1 [← c.sup']
    rw [← Matrix.mul_assoc, conjTranspose_mul, ind_conj]
  rw [this, lift_ind_mul, ite_eq_right hi]

lemma part_norm (u : EuclideanSpace ℂ (Fin n)) : ‖lift (ind K*N*S)ᴴ u‖ ≤ s*s*‖u‖ := by
  have s0 : 0 ≤ s := by linarith [c.one_le]
  rw [conjTranspose_mul, conjTranspose_mul, ind_conj, lift_mul, lift_mul]
  calc _ ≤ s*(s*‖lift (ind K) u‖) := (c.bound _).trans (by gcongr; exact c.norm _)
    _ ≤ s*(s*‖u‖) := by gcongr; exact ind_norm _ _
    _ = _ := by ring

/-- **The extension of an approximate null vector.** -/
theorem ext {y : EuclideanSpace ℂ (Fin n)} (hy : lift (ind K) y = y) :
    lift Nᴴ (y-lift (ind K*N*S)ᴴ y) = lift (ind K*Nᴴ) y := by
  have e : Nᴴ*(ind K*N*S)ᴴ = ind O*Nᴴ*ind K := by
    rw [← c.left]; simp only [conjTranspose_mul, ind_conj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Nᴴ, ← conjTranspose_mul, c.left, ind_conj, ← Matrix.mul_assoc S, c.left]
  rw [map_sub, ← lift_mul, e, lift_mul, hy]
  ext i
  rw [WithLp.ofLp_sub, Pi.sub_apply, lift_ind_mul, lift_ind_mul]
  by_cases k : i ∈ K
  · rw [ite_eq_left k, ite_eq_right (disjoint_left.1 c.dis k), sub_zero]
  · by_cases o : i ∈ O
    · rw [ite_eq_left o, ite_eq_right k, sub_self]
    · rw [ite_eq_right o, ite_eq_right k, sub_zero]
      have : lift Nᴴ y i = ∑ j, conj (N j i)*y j := by simp [lift, toLpLin_apply, mulVec, dotProduct]
      rw [this]
      refine sum_eq_zero fun j _ => ?_
      by_cases h : j ∈ K
      · rw [c.out j h i k o, map_zero, zero_mul]
      · rw [← hy, lift_ind, ite_eq_right h, mul_zero]

/-- The two parts of the extension are orthogonal. -/
lemma ext_norm {y : EuclideanSpace ℂ (Fin n)} (hy : lift (ind K) y = y) :
    ‖y-lift (ind K*N*S)ᴴ y‖^2 = ‖y‖^2+‖lift (ind K*N*S)ᴴ y‖^2 ∧ lift (ind K) (y-lift (ind K*N*S)ᴴ y) = y := by
  have a : lift (ind K) (lift (ind K*N*S)ᴴ y) = 0 := by
    ext i; rw [lift_ind]; split_ifs with h
    · exact c.part_off y (disjoint_left.1 c.dis h)
    · rfl
  have b : lift (ind K) (y-lift (ind K*N*S)ᴴ y) = y := by rw [map_sub, a, sub_zero, hy]
  refine ⟨?_, b⟩
  have o : ⟪y, lift (ind K*N*S)ᴴ y⟫_ℂ = 0 := by
    calc _ = ⟪lift (ind K)ᴴ y, lift (ind K*N*S)ᴴ y⟫_ℂ := by rw [ind_conj, hy]
      _ = 0 := by rw [lift_adj, a, inner_zero_right]
  rw [@norm_sub_sq ℂ, o]; simp

/-- **The restriction.** If v is supported on K ∪ O, then its part in O is determined by the part in K, up to N*v. -/
theorem rest {v : EuclideanSpace ℂ (Fin n)} (hv : ∀ i ∉ K, i ∉ O → v i = 0) :
    ‖v-(lift (ind K) v-lift (ind K*N*S)ᴴ (lift (ind K) v))‖ ≤ s*‖lift Nᴴ v‖ ∧
      lift (ind K*Nᴴ) (lift (ind K) v) = lift (ind K*Nᴴ) v := by
  have split : v = lift (ind K) v+lift (ind O) v := by
    ext i; rw [WithLp.ofLp_add, Pi.add_apply, lift_ind, lift_ind]
    by_cases k : i ∈ K
    · simp [k, disjoint_left.1 c.dis k]
    · by_cases o : i ∈ O
      · simp [k, o]
      · simp [k, o, hv i k o]
  constructor
  · have e1 : lift (ind K*N*S)ᴴ (lift (ind K) v) = lift Sᴴ (lift Nᴴ (lift (ind K) v)) := by
      rw [conjTranspose_mul, conjTranspose_mul, ind_conj, lift_mul, lift_mul, ind_idem]
    have e2 : lift (ind O) v = lift Sᴴ (lift Nᴴ (lift (ind O) v)) := by
      rw [← lift_mul, ← lift_mul, ← ind_conj, ← conjTranspose_mul, ← conjTranspose_mul]
      nth_rw 1 [← c.right]; rw [Matrix.mul_assoc]
    have : v-(lift (ind K) v-lift (ind K*N*S)ᴴ (lift (ind K) v)) = lift Sᴴ (lift Nᴴ v) := by
      conv_rhs => rw [split, map_add, map_add, ← e1, ← e2]
      nth_rw 1 [split]; abel
    rw [this]; exact c.bound _
  · conv_rhs => rw [split, map_add]
    have : lift (ind K*Nᴴ) (lift (ind O) v) = 0 := by
      have z : ind K*Nᴴ*ind O = 0 := by
        ext i j; rw [mul_ind_apply, ind_mul_apply]
        split_ifs with o k
        · rw [conjTranspose_apply, c.closed j o i (disjoint_left.1 c.dis k), star_zero]; rfl
        · rfl
        · rfl
      rw [← lift_mul, z]; simp
    rw [this, add_zero]

end Cut

/-! ### The smooth projection -/

/-- The matrix b²(N[K,K]N[K,K]*+b²)⁻¹ on K. -/
def smooth (b : ℝ) (K : Finset (Fin n)) (N : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((b^2:ℝ):ℂ) • (ind K*Resolvent.K b (ind K*Nᴴ*ind K))

/-- It depends only on the block. -/
lemma smooth_congr {N' : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i ∈ K, ∀ j ∈ K, N i j = N' i j) :
    smooth b K N = smooth b K N' := by
  have : ind K*Nᴴ*ind K = ind K*N'ᴴ*ind K := by
    ext i j; simp only [mul_ind_apply, ind_mul_apply, conjTranspose_apply]
    split_ifs with a c
    · rw [h j a i c]
    · rfl
    · rfl
  rw [smooth, this, smooth]

section
variable (hb : 0 < b)
include hb

lemma block_comm : ind K*Resolvent.K b (ind K*Nᴴ*ind K) = Resolvent.K b (ind K*Nᴴ*ind K)*ind K := by
  set Q := ind K*Nᴴ*ind K
  have i (Y : Matrix (Fin n) (Fin n) ℂ) : ind K*(ind K*Y) = ind K*Y := by rw [← Matrix.mul_assoc, ind_mul_ind]
  have h : ind K*Resolvent.gram b Q = Resolvent.gram b Q*ind K := by
    simp only [Resolvent.gram, Q, mul_add, add_mul, conjTranspose_mul, conjTranspose_conjTranspose, ind_conj,
      Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ind_mul_ind, i]
  calc _ = Resolvent.K b Q*(Resolvent.gram b Q*ind K)*Resolvent.K b Q := by rw [← Matrix.mul_assoc, K_gram hb, Matrix.one_mul]
    _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, gram_K hb, Matrix.mul_one]

lemma smooth_star : (smooth b K N)ᴴ = smooth b K N := by
  rw [smooth, conjTranspose_smul, conjTranspose_mul, K_star, ind_conj, ← block_comm hb]
  simp

lemma smooth_right : smooth b K N*ind K = smooth b K N := by
  rw [smooth, Matrix.smul_mul, Matrix.mul_assoc, ← block_comm hb, ← Matrix.mul_assoc, ind_mul_ind]

lemma smooth_apply (y : EuclideanSpace ℂ (Fin n)) :
    lift (smooth b K N) y = ((b^2:ℝ):ℂ) • lift (Resolvent.K b (ind K*Nᴴ*ind K)) (lift (ind K) y) := by
  rw [← lift_mul, ← block_comm hb]; simp only [smooth, lift, map_smul, LinearMap.smul_apply]

lemma K_norm (Q : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)) : b^2*‖lift (Resolvent.K b Q) w‖ ≤ ‖w‖ := by
  set x := lift (Resolvent.K b Q) w
  rcases eq_or_ne x 0 with h | h
  · rw [h, norm_zero, mul_zero]; exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 h)
  calc _ = b^2*‖x‖^2 := by ring
    _ ≤ ‖lift Q x‖^2+b^2*‖x‖^2 := by linarith [sq_nonneg ‖lift Q x‖]
    _ = _ := (form_self hb Q w).symm
    _ ≤ _ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

lemma smooth_norm (y : EuclideanSpace ℂ (Fin n)) : ‖lift (smooth b K N) y‖ ≤ ‖y‖ := by
  rw [smooth_apply hb, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (K_norm hb _ _).trans (ind_norm _ _)

/-- **Approximate null vectors are almost fixed**, and their image does not grow. -/
theorem smooth_near {y : EuclideanSpace ℂ (Fin n)} (hy : lift (ind K) y = y) (h : ‖lift (ind K*Nᴴ) y‖ ≤ a*‖y‖) :
    ‖y-lift (smooth b K N) y‖ ≤ a/b*‖y‖ ∧ ‖lift (ind K*Nᴴ) (lift (smooth b K N) y)‖ ≤ a*‖y‖ := by
  have hW : lift (ind K*Nᴴ) (lift (smooth b K N) y) = lift (ind K*Nᴴ*ind K) (lift (smooth b K N) y) := by
    have : ind K*smooth b K N = smooth b K N := by rw [smooth, Matrix.mul_smul, ← Matrix.mul_assoc, ind_mul_ind]
    rw [lift_mul _ (ind K), ← lift_mul (ind K) (smooth b K N), this]
  rw [hW, smooth_apply hb, hy]
  have hQ : lift (ind K*Nᴴ*ind K) y = lift (ind K*Nᴴ) y := by rw [lift_mul, hy]
  rw [← hQ] at h
  set Q := ind K*Nᴴ*ind K
  set x := lift (Resolvent.K b Q) y
  set r := y-((b^2:ℝ):ℂ) • x with hr
  have e : ⟪r, r⟫_ℂ = ⟪lift Q x, lift Q y⟫_ℂ-((b^2:ℝ):ℂ)*⟪lift Q x, lift Q x⟫_ℂ := by
    have h1 := form_eq hb Q y r
    have h2 : ⟪r, r⟫_ℂ = ⟪y, r⟫_ℂ-((b^2:ℝ):ℂ)*⟪x, r⟫_ℂ := by
      nth_rw 1 [hr]; rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    rw [h2, h1, add_sub_cancel_right, hr, map_sub, map_smul, inner_sub_right, inner_smul_right]
  have e' : ‖r‖^2 ≤ ‖lift Q x‖*‖lift Q y‖-b^2*‖lift Q x‖^2 := by
    have a (x : EuclideanSpace ℂ (Fin n)) : ⟪x, x⟫_ℂ = ((‖x‖^2:ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have := congrArg Complex.re e
    rw [a, a, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at this
    rw [this]; gcongr; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have f : (b*‖r‖)^2 ≤ ‖lift Q y‖^2 := by
    have := mul_le_mul_of_nonneg_left e' (sq_nonneg b)
    nlinarith [sq_nonneg (b^2*‖lift Q x‖-‖lift Q y‖/2), sq_nonneg ‖lift Q y‖]
  have g := (le_of_sq_le_sq f (norm_nonneg _)).trans h
  refine ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith, le_trans ?_ h⟩
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖lift Q x‖ 0 with q | q
  · rw [q, mul_zero]; positivity
  · have : 0 < ‖lift Q x‖ := (norm_nonneg _).lt_of_ne' q
    refine le_of_mul_le_mul_right ?_ this
    nlinarith [sq_nonneg ‖r‖]

/-- **The columns are small.** The extension compares the diagonal of the block with the one of the matrix. -/
theorem smooth_col (c : Cut N S K O s) (h : ∀ i, (res b Nᴴ (.inr i) (.inr i)).im ≤ 1) (j : Fin n) :
    colSq (smooth b K N) j ≤ b*(1+(s*s)^2) := by
  have col : colSq (smooth b K N) j = ‖lift (smooth b K N) (EuclideanSpace.single j 1)‖^2 := by
    rw [norm_lift, colSq]; simp
  rw [col, smooth_apply hb]
  by_cases hj : j ∈ K
  swap
  · have : lift (ind K) (EuclideanSpace.single j (1:ℂ)) = 0 := by
      ext i; rw [lift_ind]; split_ifs with k
      · have : i ≠ j := fun e => hj (e ▸ k)
        simp [this]
      · rfl
    rw [this, map_zero, smul_zero, norm_zero, zero_pow two_ne_zero]; positivity
  have ej : lift (ind K) (EuclideanSpace.single j (1:ℂ)) = EuclideanSpace.single j 1 := by
    ext i; rw [lift_ind]; split_ifs with k
    · rfl
    · have : i ≠ j := fun e => k (e ▸ hj)
      simp [this]
  rw [ej]
  set Q := ind K*Nᴴ*ind K with hQ
  obtain ⟨g1, g2, -⟩ := form_diag hb Q j
  have q := form_self hb Q (EuclideanSpace.single j 1)
  rw [g1] at q
  set x := lift (Resolvent.K b Q) (EuclideanSpace.single j 1) with hx
  have xK : lift (ind K) x = x := by rw [hx, ← lift_mul, block_comm hb, lift_mul, ej]
  have Qx : lift Q x = lift (ind K*Nᴴ) x := by rw [hQ, lift_mul, xK]
  have w := pow_le_pow_left₀ (norm_nonneg _) (c.part_norm x) 2
  rw [mul_pow] at w
  have l := diag_le hb (Q := Q) (N := Nᴴ) (i := j) (C := 1+(s*s)^2) (by positivity) (v := x-lift (ind K*N*S)ᴴ x)
    (by rw [WithLp.ofLp_sub, Pi.sub_apply, c.part_off x (disjoint_left.1 c.dis hj), sub_zero, hx]; simp [lift, toLpLin_apply])
    (by
      rw [← hx, c.ext xK, (c.ext_norm xK).1, ← Qx]
      calc _ ≤ ‖lift Q x‖^2+b^2*(‖x‖^2+(s*s)^2*‖x‖^2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (s*s)) (sq_nonneg ‖lift Q x‖)])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  calc _ = b*(b*(b^2*‖x‖^2)) := by ring
    _ ≤ b*(b*(Resolvent.K b Q j j).re) := by gcongr; linarith [sq_nonneg ‖lift Q x‖]
    _ ≤ b*((1+(s*s)^2)*1) := by rw [← g2]; gcongr; exact l.trans (by gcongr; exact h j)
    _ = _ := by ring

end
end SparseEdge.Giant
