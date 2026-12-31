module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section


/-! # Sums of products of tests are dense

A continuous function of finitely many groups of real variables with compact support is a uniform limit of finite sums of
products of smooth functions with compact support, each of one group of variables (`product_dense`). For the proof take a
polynomial which is close to F on a cube, by the theorem of Stone and Weierstrass, and multiply it by a product of
cutoffs. -/

open Filter Topology Metric Set
open scoped ContDiff
noncomputable section
namespace SparseEdge.Assembly
universe u₁ u₂
variable {Γ : Type u₁} {I : Type u₂} [Fintype Γ] [Fintype I]

/-- A continuous function is close to a polynomial on a ball. -/
lemma polynomial_dense {J : Type*} [Fintype J] {F : (J → ℝ) → ℝ} (hF : Continuous F) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial J ℝ, ∀ x ∈ closedBall (0 : J → ℝ) R, |MvPolynomial.eval x p-F x| < ε := by
  let c (j : J) : C(J → ℝ, ℝ) := ⟨fun x => x j, continuous_apply j⟩
  let A : Subalgebra ℝ C(J → ℝ, ℝ) := (MvPolynomial.aeval c).range
  have sep : A.SeparatesPoints := fun x y h => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨c j, ⟨c j, ⟨.X j, MvPolynomial.aeval_X c j⟩, rfl⟩, hj⟩
  obtain ⟨_, ⟨p, rfl⟩, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints sep
    ⟨F, hF⟩ (isCompact_closedBall (0 : J → ℝ) R) hε
  refine ⟨p, fun x hx => ?_⟩
  have e (p : MvPolynomial J ℝ) : (MvPolynomial.aeval c p : C(J → ℝ, ℝ)) x = MvPolynomial.eval x p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => rw [map_mul, map_mul, ContinuousMap.mul_apply, hp]; simp [c]
  have := h x hx
  rw [← e]; exact this

/-- **Sums of products are dense.** -/
theorem product_dense {F : (Γ × I → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type (max u₁ u₂)) (_ : Fintype J) (a : J → ℝ) (G : J → Γ → (I → ℝ) → ℝ),
      (∀ j r, ContDiff ℝ ∞ (G j r) ∧ HasCompactSupport (G j r)) ∧
      ∀ x, |F x-∑ j, a j*∏ r, G j r fun i => x (r, i)| ≤ ε := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
  let ρ := max R 0
  let χ : ContDiffBump (0 : I → ℝ) := ⟨ρ+1, ρ+2, by positivity, by linarith⟩
  obtain ⟨p, hp⟩ := polynomial_dense hF (ρ+2) hε
  let G (m : p.support) (r : Γ) (y : I → ℝ) : ℝ := (∏ i, y i^m.1 (r, i))*χ y
  have e (x : Γ × I → ℝ) : ∑ m : p.support, p.coeff m.1*∏ r, G m r (fun i => x (r, i)) =
      MvPolynomial.eval x p*∏ r, χ fun i => x (r, i) := by
    rw [MvPolynomial.eval_eq', Finset.sum_mul, ← Finset.sum_coe_sort p.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [G, Finset.prod_mul_distrib, Fintype.prod_prod_type, mul_assoc]
  refine ⟨p.support, inferInstance, fun m => p.coeff m.1, G, fun m r => ⟨?_, χ.hasCompactSupport.mul_left⟩, fun x => ?_⟩
  · exact (contDiff_prod fun i _ => (contDiff_apply ℝ (fun _ : I => ℝ) i).pow _).mul χ.contDiff
  rw [e]
  have X0 : 0 ≤ ∏ r, χ fun i => x (r, i) := Finset.prod_nonneg fun _ _ => χ.nonneg
  have X1 : ∏ r, χ (fun i => x (r, i)) ≤ 1 := 
    Finset.prod_le_one₀ (fun _ _ => χ.nonneg) fun _ _ => χ.le_one
  have eF : F x = F x*∏ r, χ fun i => x (r, i) := by
    by_cases h : F x = 0
    · simp [h]
    · have n : ‖x‖ ≤ ρ := (hR x (subset_tsupport _ h)).trans (le_max_left _ _)
      rw [Finset.prod_eq_one fun r _ => χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_), mul_one]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((norm_le_pi_norm x (r, i)).trans n).trans ?_
      simp only [χ]; linarith
  rw [eF, ← sub_mul, abs_mul, abs_of_nonneg X0]
  by_cases h : x ∈ closedBall (0 : Γ × I → ℝ) (ρ+2)
  · have := hp x h
    rw [abs_sub_comm] at this
    exact (mul_le_of_le_one_right (abs_nonneg _) X1).trans this.le
  · have : ∃ q : Γ × I, ρ+2 < ‖x q‖ := by
      by_contra! c
      exact h (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 c))
    obtain ⟨⟨r, i⟩, hq⟩ := this
    have z : χ (fun i => x (r, i)) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]; exact hq.le.trans (norm_le_pi_norm (fun i => x (r, i)) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ r) z, mul_zero]; exact hε.le

end SparseEdge.Assembly
