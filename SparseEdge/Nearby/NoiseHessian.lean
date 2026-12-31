module

public import SparseEdge.Noise.Bound

@[expose] public section


/-! # The second-order terms for shifts which share their noise

Let Λ index the shifts and let `o : Λ → Γ` name the noise of each shift. Shifts with the same `o` get the same Gaussian
matrix, and matrices with different names are independent. The case of `Noise/Hessian` is Λ = Γ and `o = id`.

The entries of the sparse matrix are common to all shifts. If W_l is the lower half of the resolvent at the shift l, then
the second-order terms of coins and noise differ by the products (`cross`)

* `‖1-κ‖ ‖W_lᵀ W_m‖` for shifts with the same noise, where κ = 0 for circular and κ = 1 for real noise,
* `‖W_lᴴ W_m‖ + ‖W_lᵀ W_m‖` for shifts with independent noises.

So with one circular noise the products of a derivative ∂ at one shift and ∂̄ at another one match exactly. The main
theorem is `hess_contract`. -/
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Resolvent MicroLaw MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ l, J l → ℝ} {F : (Slot J → ℝ) → ℝ}
  {L ρ : ℝ} (o : Λ → Γ)

/-- One matrix for each noise becomes one matrix for each shift. -/
def tie : Space Γ n →ₗ[ℝ] Space Λ n where
  toFun Q := (fun l => Q.1 (o l), Q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The directions of the Gaussian coordinates. Each one moves all shifts with this noise. -/
def basis (n : Type*) [DecidableEq n] [Fintype n] (Z : Γ → Noise) (p : Coord Γ n Z) : Space Λ n :=
  tie o (Replace.basis n Z p)

/-- The products of the lower rows at two slots which are not matched by the noise. -/
def cross (η : ∀ l, J l → ℝ) (Z : Γ → Noise) (Q : Space Λ n) (a b : Σ l, J l) : ℝ :=
  if o a.1 = o b.1 then ‖1-twist (Z (o a.1))‖*‖(lower (η a.1 a.2) (Q.1 a.1))ᵀ*lower (η b.1 b.2) (Q.1 b.1)‖
  else ‖(lower (η a.1 a.2) (Q.1 a.1))ᴴ*lower (η b.1 b.2) (Q.1 b.1)‖
    +‖(lower (η a.1 a.2) (Q.1 a.1))ᵀ*lower (η b.1 b.2) (Q.1 b.1)‖

lemma cross_nonneg (Z : Γ → Noise) (Q : Space Λ n) (a b : Σ l, J l) : 0 ≤ cross o η Z Q a b := by
  unfold cross; split_ifs <;> positivity

lemma basis_at (Z : Γ → Noise) (k : n × n) (q : Σ r, Fin (Z r).c) (l : Λ) :
    (basis o n Z ⟨q.1, k.1, k.2, q.2⟩).1 l = single k.1 k.2 (ray Z q (o l)) := Replace.basis_at Z k q (o l)

variable (he : ∀ l j, 0 < η l j)
include he

section compare
variable (Z : Γ → Noise) (σ : ℝ) (Q : Space Λ n) (sup : ∀ l : Σ l, J l, reg (η l.1 l.2) (Q.1 l.1) ≤ ρ)
include sup

/-- The covariances of the slopes of coins and shared noise. -/
lemma slope_compare (a b : Σ l, J l) : |∑ k, slopeJ η Q (dir Λ 1 σ k) (.inl a)*slopeJ η Q (dir Λ 1 σ k) (.inl b)
    -∑ p, slopeJ η Q (basis o n Z p) (.inl a)*slopeJ η Q (basis o n Z p) (.inl b)| ≤ (1+2*ρ)^2*cross o η Z Q a b := by
  let κ := if o a.1 = o b.1 then twist (Z (o a.1)) else 0
  let δ : ℂ := if o a.1 = o b.1 then 1 else 0
  let A (a : Σ l, J l) := coefA (η a.1 a.2) (Q.1 a.1)
  let W (a : Σ l, J l) := lower (η a.1 a.2) (Q.1 a.1)
  have cr : cross o η Z Q a b = ‖1-δ‖*‖(W a)ᴴ*W b‖+‖1-κ‖*‖(W a)ᵀ*W b‖ := by
    simp only [cross, δ, κ, W]; split_ifs <;> simp
  have h k := slope_cov he _ Q _ k (fun _ : Unit => coin_at σ k) a b
  simp only [univ_unique, sum_singleton, map_one, one_mul] at h
  rw [coord_sum, sum_congr rfl fun k _ => h k,
    sum_congr rfl fun k _ => slope_cov he (fun q l => ray Z q (o l)) Q _ k (basis_at o Z k) a b]
  simp only [ray_conj, ray_square]
  have e : ∑ k, (A a k*conj (A b k)-A a k*A b k).re/2-∑ k, (δ*(A a k*conj (A b k))-κ*(A a k*A b k)).re/2
      = ((1-δ)*∑ k, A a k*conj (A b k)-(1-κ)*∑ k, A a k*A b k).re/2 := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, Complex.re_sum, sum_div]
    exact sum_congr rfl fun k _ => by simp; ring
  refine (congrArg abs e).trans_le ?_
  obtain ⟨h1, h2⟩ := sum_AA (Q.1 a.1) (Q.1 b.1) (he a.1 a.2) (he b.1 b.2) (sup a) (sup b)
  rw [abs_div, abs_two, div_le_iff₀ two_pos, cr]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (1-κ))
  have h2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (1-δ))
  have : 0 ≤ (1+2*ρ)^2*(‖1-δ‖*‖(W a)ᴴ*W b‖+‖1-κ‖*‖(W a)ᵀ*W b‖) := by positivity
  linarith

/-- The total curvatures of coins and shared noise. -/
lemma curve_compare (a : Σ l, J l) : |∑ k, curveJ η Q (dir Λ 1 σ k) (dir Λ 1 σ k) (.inl a)
    -∑ p, curveJ η Q (basis o n Z p) (basis o n Z p) (.inl a)| ≤ (1+2*ρ)*cross o η Z Q a a := by
  have h k := curve_total he _ Q _ k (fun _ : Unit => coin_at σ k) a
  simp only [univ_unique, sum_singleton, map_one, one_mul, Complex.one_re] at h
  rw [coord_sum, sum_congr rfl fun k _ => h k,
    sum_congr rfl fun k _ => curve_total he (fun q l => ray Z q (o l)) Q _ k (basis_at o Z k) a]
  simp only [ray_conj, ray_square, ite_true, Complex.one_re, one_mul, sum_add_distrib, add_sub_add_right_eq_sub]
  rw [← Complex.im_sum, ← Complex.im_sum, ← mul_sum, ← Complex.sub_im, ← one_sub_mul]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, cross, ite_eq_left rfl, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_B _ (he a.1 a.2) (sup a)) (norm_nonneg _)

end compare

/-- **Contraction of the second-order terms** for the coins and the shared noise. -/
theorem hess_contract (hF : Tame F L ρ) (Z : Γ → Noise) (hρ : 0 ≤ ρ) {σ ν : ℝ} (hσ : 0 ≤ σ)
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1) (Q : Space Λ n) (sup : ∀ l : Σ l, J l, reg (η l.1 l.2) (Q.1 l.1) ≤ ρ) :
    |∑ k, quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k)-∑ p, quadJ η F Q (basis o n Z p) (basis o n Z p)| ≤
      L*(2*(1+2*ρ)^2*(∑ a, ∑ b, cross o η Z Q a b)+(1+∑ l : Σ l, J l, 2*(2*ρ/η l.1 l.2))*ν) := by
  have c2 := score_slope he σ Q sup hρ hσ hν
  have c4 : |∑ _k : n × n, σ*σ| ≤ ν := by
    have : 0 ≤ σ*Fintype.card n := by positivity
    simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  refine (quad_compare hF Q _ _).trans (mul_le_mul_of_nonneg_left ?_ hF.nonneg)
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, sum_add_distrib, sum_const_zero, sub_zero, abs_zero,
    add_zero, mul_zero, zero_mul, show ∀ (X : Space Λ n) u, slopeJ η Q X (.inr u) = X.2 from fun _ _ => rfl,
    show ∀ (X : Space Λ n) u, curveJ η Q X X (.inr u) = 0 from fun _ _ => rfl,
    show ∀ k, (dir (n := n) Λ 1 σ k).2 = σ from fun _ => rfl, show ∀ p, (basis o n Z p).2 = 0 from fun _ => rfl]
  calc _ ≤ ∑ a, ∑ b, (1+2*ρ)^2*cross o η Z Q a b+∑ a : Σ l, J l, 2*ρ/η a.1 a.2*ν
        +(∑ a : Σ l, J l, 2*ρ/η a.1 a.2*ν+ν)+∑ a, (1+2*ρ)^2*∑ b, cross o η Z Q a b := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ c4)) ?_ <;> refine sum_le_sum fun a _ => ?_
        · exact sum_le_sum fun b _ => slope_compare o he Z σ Q sup a b
        · exact (congrArg abs (sum_congr rfl fun k _ => mul_comm _ _)).trans_le (c2 a)
        · exact c2 a
        · refine (curve_compare o he Z σ Q sup a).trans ?_
          have := single_le_sum (f := cross o η Z Q a) (fun b _ => cross_nonneg o Z Q a b) (mem_univ a)
          have := cross_nonneg o (η := η) Z Q a a
          have : 1+2*ρ ≤ (1+2*ρ)^2 := by nlinarith
          gcongr
    _ = _ := by simp only [← mul_sum, ← sum_mul]; ring

end SparseEdge.Nearby.Shared
