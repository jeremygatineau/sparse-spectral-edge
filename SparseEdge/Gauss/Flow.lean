module

public import SparseEdge.Gauss.Heat
public import SparseEdge.Gauss.Inner
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # The time derivative of the Gaussian mean

The mean ⟨F⟩ at the weights b and the time u is `heat` at the point (diag(u/√bᵢ), √u), hence it is differentiable in u.
By `heat_time` the derivative is a combination of the terms `flow₀` and `flow₁`. By `coef_mean` the coefficient of one
added weight contains the same two terms. So the derivative is minus this coefficient plus the mean of another test
divided by u² (`mean_time`). This is an identity. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw

universe u₁
variable {n : Type u₁} {J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J] {N : Noise}
  {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- The real diagonal matrices. -/
def diagR : (n → ℝ) →ₗ[ℝ] Matrix n n ℂ where
  toFun x := diagonal fun i => (x i : ℂ)
  map_add' x y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' t x := by ext i j; by_cases h : i = j <;> simp [h]

/-- The test Σ η_j² ∂_jF of the second term in the time derivative. -/
def stretch (η : J → ℝ) (F : (J → ℝ) → ℝ) (r : J → ℝ) : ℝ := fderiv ℝ F r fun j => η j^2

lemma stretch_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (stretch η F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma stretch_supp (hs : HasCompactSupport F) : HasCompactSupport (stretch η F) :=
  (hs.fderiv (𝕜 := ℝ)).mono fun r h => by
    contrapose h
    rw [Function.notMem_support] at h ⊢
    rw [stretch, h, _root_.zero_apply]

/-- **The time derivative of the mean** is minus the coefficient of one added weight plus the mean of `stretch η F`
divided by u². -/
theorem mean_time (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (N : Noise)
    {Φ : (J → ℝ) × Forms Unit J → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (cΦ : HasCompactSupport Φ) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) (b : n → ℝ) {u : ℝ} (hu : 1 ≤ u)
    (ic : Integrable (fun p : Fresh n Unit N × (n × n × Fin N.c → ℝ) =>
      formCoef Φ 2 (regs η (model N b u p.2)) (forms N η u (model N b u p.2) p.1)) (freshLaw n Unit N)) :
    HasDerivAt (mean N η F b) (-∫ p, formCoef Φ 2 (regs η (model N b u p.2)) (forms N η u (model N b u p.2) p.1)
      ∂(freshLaw n Unit N)+mean N η (stretch η F) b u/u^2) u := by
  obtain ⟨A₀, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
  have u0 : 0 < u := by linarith
  have su := Real.sqrt_pos.2 u0
  obtain ⟨C, C0, hC⟩ := test_matrix (n := n) he hF hs
  -- the test as a function of the matrix, and the mean as a heat integral
  let f : Matrix n n ℂ → ℝ := fun Q => F (regs η Q)
  let l (Q : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] ℝ := (fderiv ℝ F (regs η Q)).toLinearMap ∘ₗ slope η Q
  let e (p : n × n × Fin N.c) : Matrix n n ℂ := single p.1 p.2.1 (N.e p.2.2)
  have sm : ContDiff ℝ 1 f :=
    (hF.comp (contDiff_pi.2 fun j => reg_smooth (he j)) : ContDiff ℝ ∞ f).of_le (by simp)
  have hf := fun Q => fderiv_expand (f := f) (Q := Q) (l := l Q) (q := fun X => quadForm η F Q X X) C0
    (fun X => (hC Q X).1) (fun X => (hC Q X).2.1) (fun X => (hC Q X).2.2)
  have fA : ∀ Q, ‖f Q‖ ≤ A₀ := fun Q => hA _
  have hm : ∀ v g, model N b v g = v • diagR (fun i => 1/√(b i))+√v • noise e g := fun v g => by
    rw [model, mat_basis N g, Complex.coe_smul, ← map_smul]
    congr 1; ext i j; by_cases h : i = j <;> simp [diagR, h, div_eq_mul_inv]
  have mh : mean N η F b = heat e f ∘ fun v => (v • diagR fun i => 1/√(b i), √v) := funext fun v => by
    simp only [mean, Function.comp, heat, ← hm]; rfl
  set M := diagR fun i => 1/√(b i)
  obtain ⟨D, hD, Dv⟩ := heat_deriv e sm (fun Q => (hf Q).2) fA (u • M, √u)
  obtain ⟨i0, tS⟩ := heat_time e sm fA (fun Q X => by rw [(hf Q).1]; exact (hC Q X).2.2) (B := ∑ i, C*‖e i‖^2)
    (fun Q => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (hC Q _).2.1)) su hD
  simp only [(hf _).1, ← hm] at Dv i0 tS
  have hL := hD.comp_hasDerivAt u
    (((hasDerivAt_id u).smul_const M).prodMk ((hasDerivAt_id u).sqrt u0.ne'))
  rw [mh]
  refine hL.congr_deriv ?_
  obtain ⟨i1, d1⟩ := Dv (u • M, √u)
  simp only [← hm] at i1 d1
  have v : D ((1:ℝ) • M, 1/(2*√u)) = 1/u*∫ g, flow₁ η F (model N b u g) ∂(std _)
      -∫ g, flow₀ N η F (model N b u g) ∂(std _) := by
    have : ((1:ℝ) • M, 1/(2*√u)) = (1/u) • ((u • M, √u)-(√u/2) • ((0 : Matrix n n ℂ), (1:ℝ))) := by
      have := Real.sq_sqrt u0.le
      refine Prod.ext ?_ ?_
      · simp [smul_smul, inv_mul_cancel₀ u0.ne']
      · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; field_simp; linarith
    rw [this, map_smul, map_sub, map_smul, d1, tS, smul_eq_mul, smul_eq_mul, mul_sub]
    congr 1
    have := Real.mul_self_sqrt u0.le
    rw [← mul_assoc, ← mul_assoc, show 1/u*(√u/2)*(2*√u) = 1 by field_simp; linarith, one_mul]; rfl
  have i1' : Integrable (fun g => flow₁ η F (model N b u g)) (std _) := i1
  have i0' : Integrable (fun g => flow₀ N η F (model N b u g)) (std _) := i0
  have i2' : Integrable (fun g => flow₂ η F (model N b u g)) (std _) := by
    obtain ⟨A₂, h₂⟩ := (stretch_smooth (η := η) hF).continuous.bounded_above_of_compact_support (stretch_supp hs)
    exact .of_bound (((stretch_smooth hF).continuous.measurable.comp
      (measurable_regs (measurable_model N b u))).aestronglyMeasurable) A₂ (ae_of_all _ fun g => h₂ _)
  rw [integral_prod_symm _ ic]
  simp only [coef_mean he hF hΦ cΦ hρ hr hu]
  have I := integral_add (i0'.sub (i1'.const_mul (1/u))) (i2'.const_mul ((1/u)^2))
  simp only [Pi.sub_apply] at I
  rw [I, integral_sub i0' (i1'.const_mul (1/u)), integral_const_mul, integral_const_mul]
  refine v.trans ?_
  change _ = _+(∫ g, flow₂ η F (model N b u g) ∂(std _))/u^2
  ring

end SparseEdge.MicroLaw
