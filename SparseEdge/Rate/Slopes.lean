module

public import SparseEdge.Rate.Matrices
public import SparseEdge.Rate.Jets
public import SparseEdge.Rate.Tests

@[expose] public section


/-! # Linear terms and products

The expansion of the list means (`matrix_point`) has linear terms in the bounded differences `frac` D of two entrance
coordinates. Their means against exp(iτS)ψ(U), for a third coordinate U, are O(δ) by the equation for tests
(`Tested.slope`): the test is exp(iτS)ψ(U)/(1+D²). For products, `product_second` keeps the terms of first order,
with an error of second order. -/
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Drift

/-- The function 1/(1+x²) is a tame test. -/
lemma tame_bump : Tame (fun x : ℝ => ((1/(1+x^2) : ℝ) : ℂ)) 8 := by
  have p (x : ℝ) : 0 < 1+x^2 := by positivity
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => 1/(1+x^2)) (-(2*x)/(1+x^2)^2) x :=
    ((hasDerivAt_const x (1:ℝ)).fun_div (((hasDerivAt_id' x).fun_pow 2).const_add 1) (p x).ne').congr_deriv (by
      push_cast; ring)
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => -(2*x)/(1+x^2)^2) ((6*x^2-2)/(1+x^2)^3) x :=
    ((((hasDerivAt_id' x).const_mul 2).fun_neg).fun_div ((((hasDerivAt_id' x).fun_pow 2).const_add 1).fun_pow 2)
      (pow_pos (p x) 2).ne').congr_deriv (by have := (p x).ne'; field_simp; push_cast; ring)
  refine tame_of_deriv (fun x => (d1 x).ofReal_comp) (fun x => (d2 x).ofReal_comp)
    (Complex.continuous_ofReal.comp (by fun_prop (disch := intro x; positivity))) ?_ ?_ ?_ <;>
    intro x <;> have hp := p x <;> have p1 : 1 ≤ 1+x^2 := by linarith [sq_nonneg x]
  all_goals rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  · rw [abs_of_pos hp, div_le_iff₀ hp, abs_one]; linarith
  · rw [abs_of_pos (by positivity : 0 < (1+x^2)^2), div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1), sq_nonneg (x^2)]
  · rw [abs_of_pos (by positivity : 0 < (1+x^2)^3), div_le_iff₀ (by positivity)]
    have a : |6*x^2-2| ≤ 8*(1+x^2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    exact a.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ p1 (by norm_num)) (by norm_num))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ} {prim : ι → Prop}
  {T v ρ δ : ℝ}

/-- **The mean of a linear term**: the bounded difference of two coordinates times exp(iτS)ψ(U) for a third one. -/
lemma Tested.slope (h : Tested P x s prim T v ρ δ) {α β γ : ι} (hα : prim α) (hβ : prim β) (hγ : prim γ) (τ : ℝ)
    {ψ : ℝ → ℝ} {B l : ℝ} (hl : 1 ≤ l) (hψ : Jet 2 B l ψ) :
    ‖∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*
      ((frac ((x w).1 α+s α-((x w).1 β+s β))*ψ ((x w).1 γ+s γ) : ℝ) : ℂ)) ∂P‖ ≤ 1024*(1+|τ|)^2*(B*l^2)*δ := by
  let L : Pt ι →L[ℝ] ℝ := crd α-crd β
  have nL : ‖L‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [crd_norm α, crd_norm β])
  let f₁ (y : Pt ι) : ℂ := (1/(1+(L y+(s α-s β))^2) : ℝ)
  let f₂ (y : Pt ι) : ℂ := ψ (crd γ y+s γ)
  have t1 : Tame f₁ (8*2^2) := tame_bump.comp L (s α-s β) nL (by norm_num)
  have t2 : Tame f₂ (B*l^2*1^2) := (hψ.tame hl).comp (crd γ) (s γ) (crd_norm γ) le_rfl
  have t3 : Tame (wave (0 : ι → ℝ) τ 0) ((1+|τ|)^2) := by simpa using wave_tame (0 : ι → ℝ) τ 0
  have t := (t1.mul t2).mul t3
  have key := h.difference hα hβ t fun γ' hγ' y r => by
    have ne {ε} (hε : prim ε) : γ' ≠ ε := fun e => hγ' (by rwa [e])
    have a1 : f₁ (y+r • dir γ') = f₁ y := by
      simp only [f₁, L, sub_apply]
      rw [crd_dir α γ' y r (ne hα), crd_dir β γ' y r (ne hβ)]
    have a2 : f₂ (y+r • dir γ') = f₂ y := by simp only [f₂]; rw [crd_dir γ γ' y r (ne hγ)]
    have a3 : wave (0 : ι → ℝ) τ 0 (y+r • dir γ') = wave 0 τ 0 y := by simp [wave, phase_apply, dir]
    rw [a1, a2, a3]
  have pt (y : Pt ι) : Complex.exp ((τ*y.2 : ℝ)*Complex.I)*((frac (y.1 α+s α-(y.1 β+s β))*ψ (y.1 γ+s γ) : ℝ) : ℂ) =
      (y.1 α+s α-(y.1 β+s β) : ℝ)*(f₁ y*f₂ y*wave 0 τ 0 y) := by
    have e : L y+(s α-s β) = y.1 α+s α-(y.1 β+s β) := by simp [L, crd]; ring
    have e2 : crd γ y+s γ = y.1 γ+s γ := rfl
    have e3 : wave 0 τ 0 y = Complex.exp ((τ*y.2 : ℝ)*Complex.I) := by simp [wave, phase_apply]
    simp only [f₁, f₂, e, e2, e3, frac]
    push_cast; ring
  simp only [pt]
  exact key.trans_eq (by ring)
end

/-- **Products to first order**, with an error of second order. -/
lemma product_second {Γ : Type*} [DecidableEq Γ] (S : Finset Γ) {M A : Γ → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hM : ∀ r, |M r| ≤ B) (hA : ∀ r, |A r| ≤ B) :
    |∏ r ∈ S, M r-∏ r ∈ S, A r-∑ r ∈ S, (M r-A r)*∏ l ∈ S.erase r, A l| ≤ B^S.card*(∑ r ∈ S, |M r-A r|)^2 := by
  have B0 : 0 ≤ B := by linarith
  have pr (S : Finset Γ) : |∏ r ∈ S, A r| ≤ B^S.card := by
    rw [abs_prod]; exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hA r).trans_eq (by simp)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have s : ∑ r ∈ S, (M r-A r)*∏ l ∈ (insert a S).erase r, A l = A a*∑ r ∈ S, (M r-A r)*∏ l ∈ S.erase r, A l := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have ne : a ≠ r := fun e => ha (by rwa [e])
      rw [erase_insert_of_ne ne, prod_insert (fun h => ha (mem_of_mem_erase h))]; ring
    have b : |∑ r ∈ S, (M r-A r)*∏ l ∈ S.erase r, A l| ≤ B^S.card*∑ r ∈ S, |M r-A r| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((pr _).trans (pow_le_pow_right₀ hB (card_le_card (erase_subset _ _))))
        (abs_nonneg _)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha, s, card_insert_of_notMem ha, sum_insert ha]
    set R := ∏ r ∈ S, M r-∏ r ∈ S, A r-∑ r ∈ S, (M r-A r)*∏ l ∈ S.erase r, A l with hR
    set Λ := ∑ r ∈ S, (M r-A r)*∏ l ∈ S.erase r, A l
    set σ := ∑ r ∈ S, |M r-A r|
    have σ0 : 0 ≤ σ := sum_nonneg fun _ _ => abs_nonneg _
    rw [show M a*∏ r ∈ S, M r-A a*∏ r ∈ S, A r-((M a-A a)*∏ r ∈ S, A r+A a*Λ) = M a*R+(M a-A a)*Λ by rw [hR]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have d0 := abs_nonneg (M a-A a)
    calc _ ≤ B*(B^S.card*σ^2)+|M a-A a| *(B^S.card*σ) := by gcongr; exact hM a
      _ ≤ B*(B^S.card*σ^2)+|M a-A a| *(B^S.card*σ)*B :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB)
      _ = B^(S.card+1)*(σ^2+|M a-A a| *σ) := by ring
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg d0 σ0, sq_nonneg |M a-A a|]

end SparseEdge.MicroLaw.Rate
