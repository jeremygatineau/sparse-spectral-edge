module

public import SparseEdge.Giant.Concentration
public import SparseEdge.Giant.Constant
public import SparseEdge.Giant.Smooth

@[expose] public section


/-! # The extension multiplies all norms by the same factor

Let L = N[K,O]S, let W be the smooth projection of `Smooth`, and let N = Z+μ11ᵀ between K and O, where Z is centered and
independent of W and S. For every approximate null vector y of the block the norm of L*y is close to √τ‖y‖ (`even_of`). Put
P = Wy, which is close to y. Then L*P = (WZS)*y+μ̄(1ᵀP)S*1. The first term has the norm √τ‖P‖ up to a small error, for all y at
once, since (WZS)(WZS)* is close to its mean in operator norm (`Concentration`). In the second term 1ᵀP is o(√n)‖y‖. Indeed
x = P-L*P is an approximate null vector of N, so 1ᵀx is small (`Constant`), and 1ᵀx = (1-μ̄(1ᵀS1)‾)1ᵀP-1ᵀ(WZS)*y. -/
open Finset Matrix Real MeasureTheory Filter Topology Module
open scoped NNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro
variable {n : ℕ} {d p : ℝ} {O K : Finset (Fin n)} {N S W Z : Matrix (Fin n) (Fin n) ℂ}

/-- For every approximate null vector y of the block, ‖L*y‖² is close to τ‖y‖². -/
def Even (N S : Matrix (Fin n) (Fin n) ℂ) (K : Finset (Fin n)) (τ δ a : ℝ) : Prop :=
  ∀ y, lift (ind K) y = y → ‖lift (ind K*Nᴴ) y‖ ≤ a*‖y‖ → |‖lift (ind K*N*S)ᴴ y‖^2-τ*‖y‖^2| ≤ δ*‖y‖^2

/-- The difference of two squares. -/
lemma sq_near {x y e m : ℝ} (h : |x-y| ≤ e) (hx : |x| ≤ m) (hy : |y| ≤ m) : |x^2-y^2| ≤ e*(2*m) := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
  have : |x+y| ≤ 2*m := (abs_add_le _ _).trans (by linarith)
  exact mul_le_mul h this (abs_nonneg _) ((abs_nonneg _).trans h)

/-- The adjoint of the matrix with all entries one. -/
lemma ones_adj (P : EuclideanSpace ℂ (Fin n)) : lift (ones : Matrix (Fin n) (Fin n) ℂ)ᴴ P = (∑ i, P i) • constant := by
  ext i; simp [lift, toLpLin_apply, mulVec, dotProduct, ones, constant]

variable {s a b τ θ ϑ v ℓ D : ℝ} {μ : ℂ}

section
variable (c : Cut N S K O s) (hb : 0 < b) (hθ : 0 < θ) (θ1 : θ ≤ 1/2) (τ0 : 0 ≤ τ)
  (gram : ∀ y, |‖lift (smooth b K N*Z*S)ᴴ y‖^2-v*‖lift (smooth b K N)ᴴ y‖^2| ≤ θ*‖y‖^2) (tr : |v-τ| ≤ θ)

section
include hb hθ θ1 τ0 gram tr

/-- The norm of the first term of L*Wy. -/
lemma fresh_norm (y : EuclideanSpace ℂ (Fin n)) :
    |‖lift (smooth b K N*Z*S)ᴴ y‖^2-τ*‖lift (smooth b K N) y‖^2| ≤ 2*θ*‖y‖^2 ∧
      ‖lift (smooth b K N*Z*S)ᴴ y‖ ≤ (1+τ)*‖y‖ := by
  have Pn := smooth_norm (K := K) (N := N) hb y
  have quad := gram y
  rw [smooth_star hb] at quad
  set P := lift (smooth b K N) y
  set q := lift (smooth b K N*Z*S)ᴴ y
  have r1 : |v*‖P‖^2-τ*‖P‖^2| ≤ θ*‖y‖^2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖P‖)]; gcongr
  have r2 : |‖q‖^2-τ*‖P‖^2| ≤ 2*θ*‖y‖^2 := (abs_sub_le _ _ _).trans ((add_le_add quad r1).trans_eq (by ring))
  refine ⟨r2, le_of_sq_le_sq ?_ (by positivity)⟩
  have a3 : τ*‖P‖^2 ≤ τ*‖y‖^2 := by gcongr
  have a4 : θ*‖y‖^2 ≤ 1/2*‖y‖^2 := by gcongr
  nlinarith [(abs_le.1 r2).2, mul_nonneg τ0 (sq_nonneg ‖y‖), mul_nonneg (sq_nonneg τ) (sq_nonneg ‖y‖)]

end

variable (D0 : 0 ≤ D) (ϑ0 : 0 ≤ ϑ) (ℓ0 : 0 ≤ ℓ) (a0 : 0 ≤ a) (hn : 0 < n)
  (fresh : ∀ i ∈ K, ∀ j ∈ O, N i j = (Z+μ • (ones : Matrix (Fin n) (Fin n) ℂ)) i j)
  (dual : ∀ u, ‖∑ i, u i‖ ≤ √n*(ϑ*‖u‖+ℓ*‖lift Nᴴ u‖)) (total : 1/3 ≤ ‖1-μ*∑ i, ∑ j, S i j‖)
  (row : ‖lift (smooth b K N*Z*S) constant‖ ≤ √n*ϑ) (col : ‖μ‖*√n*‖lift Sᴴ constant‖ ≤ D)
  (small : 3*D*((4+τ+D)*ϑ) ≤ θ) (width : ℓ*a ≤ ϑ)
include c hb hθ θ1 τ0 gram tr D0 ϑ0 ℓ0 a0 hn fresh dual total row col small width

/-- **The second term of L*Wy is small**, since Wy is almost orthogonal to the constant vector. -/
theorem mean_part {y : EuclideanSpace ℂ (Fin n)} (yK : lift (ind K) y = y) (ya : ‖lift (ind K*Nᴴ) y‖ ≤ a*‖y‖) :
    ‖lift (ind K*N*S)ᴴ (lift (smooth b K N) y)-lift (smooth b K N*Z*S)ᴴ y‖ ≤ θ*‖y‖ := by
  have s1 := c.one_le
  have s0 : 0 ≤ s := by linarith
  have y0 := norm_nonneg y
  have r0 : 0 < √(n:ℝ) := sqrt_pos.2 (by exact_mod_cast hn)
  have t0 : 0 ≤ a/b := by positivity
  set W := smooth b K N with hW
  have Ws : Wᴴ = W := smooth_star hb
  have Wr : W*ind K = W := smooth_right hb
  set L := ind K*N*S with hL
  set P := lift W y with hP
  set q := lift (W*Z*S)ᴴ y with hq
  have Pn : ‖P‖ ≤ ‖y‖ := smooth_norm hb y
  have PK : lift (ind K) P = P := by
    have : ind K*W = W := by have := congrArg conjTranspose Wr; rwa [conjTranspose_mul, Ws, ind_conj] at this
    rw [hP, ← lift_mul, this]
  -- the two terms of L*P
  have LP : lift Lᴴ P = q+(conj μ*∑ i, P i) • lift Sᴴ constant := by
    have e1 : W*L = W*Z*S+μ • (W*ones*S) := by
      have : W*L = W*N*S := by rw [hL]; simp only [← Matrix.mul_assoc]; rw [Wr]
      rw [this, sandwich Wr c.sup fresh, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have e2 : lift Lᴴ P = lift (W*L)ᴴ y := by rw [conjTranspose_mul W L, Ws, lift_mul]
    have e3 : lift (W*ones*S)ᴴ y = (∑ i, P i) • lift Sᴴ constant := by
      rw [conjTranspose_mul, conjTranspose_mul, Ws, lift_mul, lift_mul, ← hP, ones_adj, map_smul]
    have : lift (W*Z*S+μ • (W*ones*S))ᴴ y = q+conj μ • lift (W*ones*S)ᴴ y := by
      simp only [lift, hq, conjTranspose_add, conjTranspose_smul, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply]; rfl
    rw [e2, e1, this, e3, smul_smul]
  have qn : ‖q‖ ≤ (1+τ)*‖y‖ := (fresh_norm hb hθ θ1 τ0 gram tr y).2
  -- the sum of the entries of P
  have sum1 (u : EuclideanSpace ℂ (Fin n)) : ∑ i, u i = ⟪constant, u⟫_ℂ := by simp [PiLp.inner_apply, constant]
  have Psum : ‖∑ i, P i‖ ≤ √n*‖y‖ := by
    rw [sum1]; refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_constant]; gcongr
  have second (u : ℝ) (hu : ‖∑ i, P i‖ ≤ √n*u) (u0 : 0 ≤ u) : ‖(conj μ*∑ i, P i) • lift Sᴴ constant‖ ≤ D*u := by
    rw [norm_smul, norm_mul, Complex.norm_conj]
    calc _ ≤ ‖μ‖*(√n*u)*‖lift Sᴴ constant‖ := by gcongr
      _ = ‖μ‖*√n*‖lift Sᴴ constant‖*u := by ring
      _ ≤ _ := by gcongr
  set x := P-lift Lᴴ P with hx
  have xn : ‖x‖ ≤ (2+τ+D)*‖y‖ := by
    have := second _ Psum y0
    rw [hx, LP]
    calc _ ≤ ‖P‖+(‖q‖+_) := (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ ‖y‖+((1+τ)*‖y‖+D*‖y‖) := by gcongr
      _ = _ := by ring
  have xN : ‖lift Nᴴ x‖ ≤ a*‖y‖ := by
    rw [hx, c.ext PK]; exact (smooth_near hb yK ya).2
  have xsum : ∑ i, x i = conj (1-μ*∑ i, ∑ j, S i j)*∑ i, P i-⟪lift (W*Z*S) constant, y⟫_ℂ := by
    have e1 : ⟪constant, q⟫_ℂ = ⟪lift (W*Z*S) constant, y⟫_ℂ := by
      rw [hq, ← lift_adj, conjTranspose_conjTranspose]
    have e2 : ⟪constant, lift Sᴴ constant⟫_ℂ = conj (∑ i, ∑ j, S i j) := by
      rw [← lift_adj, conjTranspose_conjTranspose, ← inner_conj_symm, ← sum1]
      congr 1; exact sum_congr rfl fun i _ => by simp [lift, toLpLin_apply, mulVec, dotProduct, constant]
    rw [sum1, hx, LP, inner_sub_right, inner_add_right, inner_smul_right, e1, e2, ← sum1, map_sub, map_mul, map_one]
    ring
  have Pfine : ‖∑ i, P i‖ ≤ √n*(3*((4+τ+D)*ϑ)*‖y‖) := by
    have e : conj (1-μ*∑ i, ∑ j, S i j)*∑ i, P i = ∑ i, x i+⟪lift (W*Z*S) constant, y⟫_ℂ := by rw [xsum]; ring
    have h1 : 1/3*‖∑ i, P i‖ ≤ ‖∑ i, x i+⟪lift (W*Z*S) constant, y⟫_ℂ‖ := by
      rw [← e, norm_mul, Complex.norm_conj]; gcongr
    have h2 : ‖⟪lift (W*Z*S) constant, y⟫_ℂ‖ ≤ √n*ϑ*‖y‖ := (norm_inner_le_norm _ _).trans (by gcongr)
    have h3 : ‖∑ i, x i‖ ≤ √n*((3+τ+D)*ϑ*‖y‖) := by
      refine (dual x).trans ?_
      gcongr
      calc _ ≤ ϑ*((2+τ+D)*‖y‖)+ℓ*(a*‖y‖) := by gcongr
        _ = ϑ*(2+τ+D)*‖y‖+ℓ*a*‖y‖ := by ring
        _ ≤ ϑ*(2+τ+D)*‖y‖+ϑ*‖y‖ := by gcongr
        _ = _ := by ring
    have h4 := h1.trans ((norm_add_le _ _).trans (add_le_add h3 h2))
    linarith
  rw [LP, add_sub_cancel_left]
  have h1 := second _ Pfine (by positivity)
  have h2 := mul_le_mul_of_nonneg_right small y0
  linarith

/-- **The estimate for fixed blocks.** -/
theorem even_of (near : s*s*(a/b) ≤ θ) : Even N S K τ (10*(1+τ)*θ) a := by
  intro y yK ya
  have m := mean_part c hb hθ θ1 τ0 gram tr D0 ϑ0 ℓ0 a0 hn fresh dual total row col small width yK ya
  obtain ⟨r1, qn⟩ := fresh_norm hb hθ θ1 τ0 gram tr y
  have Pn := smooth_norm (K := K) (N := N) hb y
  have yP := (smooth_near hb yK ya).1
  have s1 := c.one_le
  have y0 := norm_nonneg y
  have t0 : 0 ≤ a/b := by positivity
  set P := lift (smooth b K N) y
  set q := lift (smooth b K N*Z*S)ᴴ y
  set L := ind K*N*S
  have d1 : ‖lift Lᴴ y-q‖ ≤ 2*θ*‖y‖ := by
    rw [show lift Lᴴ y-q = lift Lᴴ (y-P)+(lift Lᴴ P-q) by rw [map_sub]; abel]
    have h1 : ‖lift Lᴴ (y-P)‖ ≤ θ*‖y‖ := by
      calc _ ≤ s*s*(a/b*‖y‖) := (c.part_norm _).trans (by gcongr)
        _ = s*s*(a/b)*‖y‖ := by ring
        _ ≤ _ := by gcongr
    linarith [norm_add_le (lift Lᴴ (y-P)) (lift Lᴴ P-q)]
  have r2 : |‖lift Lᴴ y‖^2-‖q‖^2| ≤ 2*θ*‖y‖*(2*((2+τ)*‖y‖)) := by
    have h1 := (abs_norm_sub_norm_le _ _).trans d1
    have h2 := mul_le_mul_of_nonneg_right θ1 y0
    have h3 := (abs_le.1 h1).2
    exact sq_near h1 (by rw [abs_of_nonneg (norm_nonneg _)]; linarith) (by rw [abs_of_nonneg (norm_nonneg _)]; linarith)
  have r3 : |‖P‖^2-‖y‖^2| ≤ θ*‖y‖*(2*‖y‖) := by
    have h1 : |‖P‖-‖y‖| ≤ θ*‖y‖ := by
      rw [abs_sub_comm]
      exact ((abs_norm_sub_norm_le _ _).trans yP).trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_left t0 (by nlinarith)).trans near) y0)
    exact sq_near h1 ((abs_of_nonneg (norm_nonneg P)).trans_le Pn) (abs_of_nonneg y0).le
  have r4 := mul_le_mul_of_nonneg_left r3 τ0
  rw [← abs_of_nonneg τ0, ← abs_mul, abs_of_nonneg τ0, mul_sub] at r4
  have t := (abs_sub_le (‖lift Lᴴ y‖^2) (‖q‖^2) (τ*‖y‖^2)).trans (add_le_add r2 ((abs_sub_le _ _ _).trans (add_le_add r1 r4)))
  refine t.trans ?_
  have : 0 ≤ 4*τ*θ*‖y‖^2 := by positivity
  linarith

end

end SparseEdge.Giant
