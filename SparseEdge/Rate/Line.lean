module

public import SparseEdge.Entrance.Character
public import SparseEdge.Rate.Interpolation
public import SparseEdge.Rate.Jets
public import SparseEdge.Rate.Tests

@[expose] public section


/-! # The law of one coordinate and the score, with a rate

Let (P,S') be the Gaussian pair with variances v and 1 and covariance ρ, and let vb = ρτ. Then S'-(b/τ)P is independent of
P. In the same way the weight X = χ exp(i(τS-bU)) turns the equation of `Tests` into Stein's identity for the law
N(0,v) of U (`Tested.line`). So `gauss_path` applies to exp(ibu)ψ(u) and gives the mean of exp(iτS)ψ(U) for functions ψ
with three bounded derivatives (`line_rate`). The constant function gives the mean of X itself. The Gaussian pair
satisfies the same formula exactly (`pair_line`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Drift

/-- The Gaussian mean of exp(ibP)ψ(P) for P with variance v. -/
def tiltedMean (v b : ℝ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ g, Complex.exp ((b*(√v*g) : ℝ)*Complex.I)*(ψ (√v*g) : ℂ) ∂gaussianReal 0 1

lemma tiltedMean_parts {v b : ℝ} {ψ : ℝ → ℝ} (hc : Continuous ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    tiltedMean v b ψ = (∫ g, Real.cos (b*(√v*g))*ψ (√v*g) ∂gaussianReal 0 1 : ℝ)+
      (∫ g, Real.sin (b*(√v*g))*ψ (√v*g) ∂gaussianReal 0 1 : ℝ)*Complex.I := by
  have i {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, |f x| ≤ 1) :
      Integrable (fun g => ((f (b*(√v*g))*ψ (√v*g) : ℝ) : ℂ)) (gaussianReal 0 1) := by
    have j : Integrable (fun g => f (b*(√v*g))*ψ (√v*g)) (gaussianReal 0 1) := by
      refine .of_bound (by fun_prop) (1*B) (.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h _) (hB _) (abs_nonneg _) zero_le_one
    exact j.ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add (i Real.continuous_cos Real.abs_cos_le_one) ((i Real.continuous_sin Real.abs_sin_le_one).mul_const _)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [Complex.exp_ofReal_mul_I]; push_cast; ring

lemma tiltedMean_bound {v b : ℝ} {ψ : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) : ‖tiltedMean v b ψ‖ ≤ B := by
  refine (norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)).trans_eq (by simp : B*_ = B)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]; exact hB _

lemma tiltedMean_one {v : ℝ} (hv : 0 ≤ v) (b : ℝ) :
    tiltedMean v b (fun _ => 1) = Complex.exp ((-(b^2*v/2) : ℝ) : ℂ) := by
  have := charFun_gaussianReal (μ := 0) (v := 1) (b*√v)
  rw [charFun_apply_real] at this
  simp only [tiltedMean, Complex.ofReal_one, mul_one]
  refine .trans (integral_congr_ae (.of_forall fun g => ?_)) (this.trans ?_)
  · dsimp only; congr 1; push_cast; ring
  · congr 1
    have s : ((√v : ℝ) : ℂ)^2 = v := by exact_mod_cast congrArg Complex.ofReal (Real.sq_sqrt hv)
    push_cast; linear_combination (-(b:ℂ)^2/2)*s

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ} {prim : ι → Prop} {T v ρ δ : ℝ}

/-- The function cos(bu), with its derivatives. -/
lemma jet_wave {f : ℝ → ℝ} (hf : f = Real.cos ∨ f = Real.sin) (b : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    Jet 3 ((1+|b|)^3) s fun u => f (b*u) := by
  have c : ContDiff ℝ 3 f := by rcases hf with rfl | rfl; exacts [Real.contDiff_cos, Real.contDiff_sin]
  have B1 : 1 ≤ 1+|b| := by linarith [abs_nonneg b]
  refine ⟨c.comp (contDiff_const.mul contDiff_id), fun k hk x => ?_⟩
  have one : |iteratedDeriv k f (b*x)| ≤ 1 := by
    rcases hf with rfl | rfl
    exacts [Real.abs_iteratedDeriv_cos_le_one k _, Real.abs_iteratedDeriv_sin_le_one k _]
  rw [iteratedDeriv_comp_const_mul (c.of_le (by exact_mod_cast hk)), abs_mul, abs_pow]
  calc _ ≤ |b|^k*1 := by gcongr
    _ ≤ (1+|b|)^3*s^k := by
      refine mul_le_mul ?_ (one_le_pow₀ hs) zero_le_one (by positivity)
      exact (pow_le_pow_left₀ (abs_nonneg b) (by linarith) k).trans (pow_le_pow_right₀ B1 hk)

/-- The weighted mean of exp(ibU)ψ(U). -/
lemma weighted_rate (H : Tested P x s prim T v ρ δ) (hv : 0 ≤ v) {α : ι} (hα : prim α)
    {b τ : ℝ} (hb : v*b = ρ*τ) {ψ : ℝ → ℝ} {B l : ℝ} (hl : 1 ≤ l) (hψ : Jet 3 B l ψ) :
    let U w := (x w).1 α+s α
    let X w := (cut T (x w) : ℂ)*Complex.exp ((τ*(x w).2-b*U w : ℝ)*Complex.I)
    ‖∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*(ψ (U w) : ℂ)) ∂P-(∫ w, X w ∂P)*tiltedMean v b ψ‖ ≤
      128*((1+|b|)^5*(1+|τ|)^2)*(B*l^3)*δ := by
  intro U X
  have B0 := hψ.nonneg
  have cψ : Continuous ψ := hψ.smooth.continuous
  have hB := hψ.val
  have nX (w) : ‖X w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2
  have one {f : ℝ → ℝ} (hf : f = Real.cos ∨ f = Real.sin) :
      ‖∫ w, X w*((f (b*U w)*ψ (U w) : ℝ) : ℂ) ∂P-
        (∫ w, X w ∂P)*(∫ g, f (b*(√v*g))*ψ (√v*g) ∂gaussianReal 0 1 : ℝ)‖ ≤
      64*((1+|b|)^5*(1+|τ|)^2)*(B*l^3)*δ := by
    have J := (jet_wave hf b hl).mul hψ (by linarith)
    set h : ℝ → ℝ := fun u => f (b*u)*ψ u
    set A := 2^3*((1+|b|)^3*B)*l^3
    have bd {k : ℕ} (hk : k ≤ 3) (y : ℝ) : |iteratedDeriv k h y| ≤ A :=
      (J.bound k hk y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk) J.nonneg)
    have d0 (y) : HasDerivAt h (iteratedDeriv 1 h y) y := by simpa using J.deriv (k := 0) (by norm_num) y
    have c3 : Continuous (iteratedDeriv 3 h) := J.smooth.continuous_iteratedDeriv 3 le_rfl
    have c2 : Continuous (iteratedDeriv 2 h) :=
      continuous_iff_continuousAt.2 fun y => (J.deriv (k := 2) (by norm_num) y).continuousAt
    refine (gauss_path (P := P) (X := X) (U := U) (h := h) (ε := A*(4*((1+|b|)^2*(1+|τ|)^2)*δ)) hv d0
      (J.deriv (k := 1) (by norm_num)) c2 (fun y => by simpa using bd (k := 0) (by norm_num) y)
      (bd (by norm_num)) (bd (by norm_num)) fun m θ hθ => ?_).trans_eq ?_
    · have a (y) : HasDerivAt (fun y => θ*y+m) θ y := by simpa using ((hasDerivAt_id y).const_mul θ).add_const m
      have θa : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
      have small {y : ℝ} (hy : |y| ≤ A) : |θ*y| ≤ A := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) θa).trans hy
      refine Tested.line H hα hb (f := fun y => iteratedDeriv 1 h (θ*y+m)) (f' := fun y => θ*iteratedDeriv 2 h (θ*y+m))
        (f'' := fun y => θ*(θ*iteratedDeriv 3 h (θ*y+m))) (fun y => ?_) (fun y => ?_) (by fun_prop) fun y =>
          ⟨bd (by norm_num) _, small (bd (by norm_num) _), small (small (bd le_rfl _))⟩
      · exact ((J.deriv (k := 1) (by norm_num) _).comp y (a y)).congr_deriv (mul_comm _ _)
      · exact (((J.deriv (k := 2) (by norm_num) _).comp y (a y)).const_mul θ).congr_deriv (by ring)
    · simp only [A]; ring
  have c := one (.inl rfl)
  have s := one (.inr rfl)
  have e : ∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*(ψ (U w) : ℂ)) ∂P =
      ∫ w, X w*((Real.cos (b*U w)*ψ (U w) : ℝ) : ℂ) ∂P+(∫ w, X w*((Real.sin (b*U w)*ψ (U w) : ℝ) : ℂ) ∂P)*Complex.I := by
    rw [← integral_mul_const, ← FiniteMean.add]
    congr 1; funext w
    have : Complex.exp ((τ*(x w).2 : ℝ)*Complex.I) =
        Complex.exp ((τ*(x w).2-b*U w : ℝ)*Complex.I)*Complex.exp ((b*U w : ℝ)*Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I (b*U w)]; simp only [X]; push_cast; ring
  rw [e, tiltedMean_parts cψ hB]
  rw [show ∀ a b y c s : ℂ, a+b*Complex.I-y*(c+s*Complex.I) = (a-y*c)+(b-y*s)*Complex.I by intros; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]
  exact (add_le_add c s).trans_eq (by ring)

/-- **The law of one coordinate and the score with a rate.** The law of the score enters only through the mean of
exp(iτS). -/
theorem line_rate (h : Tested P x s prim T v ρ δ) (hv : 0 ≤ v) (δ0 : 0 < δ) {α : ι} (hα : prim α)
    {b τ : ℝ} (hb : v*b = ρ*τ) {ψ : ℝ → ℝ} {B l : ℝ} (hl : 1 ≤ l) (hψ : Jet 3 B l ψ) :
    ‖∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*(ψ ((x w).1 α+s α) : ℂ)) ∂P-
      (∫ w, (cut T (x w) : ℂ)*Complex.exp ((τ*(x w).2 : ℝ)*Complex.I) ∂P)*
        (Real.exp (b^2*v/2)*tiltedMean v b ψ)‖ ≤
      256*((1+|b|)^5*(1+|τ|)^2)*Real.exp (b^2*v/2)*(B*l^3)*δ := by
  have B0 := hψ.nonneg
  have e1 := weighted_rate h hv hα hb hl hψ
  have e2 := weighted_rate h hv hα hb le_rfl (jet_one 3 zero_le_one)
  dsimp only at e1 e2
  set Y := ∫ w, (cut T (x w) : ℂ)*Complex.exp ((τ*(x w).2-b*((x w).1 α+s α) : ℝ)*Complex.I) ∂P
  simp only [Complex.ofReal_one, mul_one, tiltedMean_one hv, one_pow] at e2
  set z := ∫ w, (cut T (x w) : ℂ)*Complex.exp ((τ*(x w).2 : ℝ)*Complex.I) ∂P
  set A := Real.exp (b^2*v/2)
  have A1 : 1 ≤ A := Real.one_le_exp (by positivity)
  set G := (1+|b|)^5*(1+|τ|)^2
  have G0 : 0 ≤ G := by positivity
  have inv : Complex.exp ((-(b^2*v/2) : ℝ) : ℂ)*A = 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  have k : Y*tiltedMean v b ψ-z*(A*tiltedMean v b ψ) =
      -((z-Y*Complex.exp ((-(b^2*v/2) : ℝ) : ℂ))*A*tiltedMean v b ψ) := by
    linear_combination (-Y*tiltedMean v b ψ)*inv
  rw [← sub_add_sub_cancel _ (Y*tiltedMean v b ψ), k]
  refine (norm_add_le _ _).trans ((add_le_add e1 ?_).trans (b := 128*G*(B*l^3)*δ+128*G*δ*A*B) ?_)
  · rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ A)]
    gcongr
    exact tiltedMean_bound hψ.val
  · have a1 : 128*G*(B*l^3)*δ*1 ≤ 128*G*(B*l^3)*δ*A := by gcongr
    have a2 : 128*G*δ*A*(B*1) ≤ 128*G*δ*A*(B*l^3) := by gcongr; exact one_le_pow₀ hl
    linarith

end

/-- The Gaussian pair in the coordinates in which P is a multiple of the first one. -/
lemma gaussPair_rotate {v ρ : ℝ} (hv : 0 < v) (hρ : ρ^2 ≤ v) : gaussPair v ρ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun g => (√v*g.1, ρ/√v*g.1+√(1-ρ^2/v)*g.2) := by
  have : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun g : ℝ × ℝ => (√v*g.1, ρ/√v*g.1+√(1-ρ^2/v)*g.2)) := by infer_instance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have eL (p : ℝ × ℝ) : L p = L (1,0)*p.1+L (0,1)*p.2 := by
    conv_lhs => rw [show p = p.1 • ((1:ℝ), (0:ℝ))+p.2 • ((0:ℝ), (1:ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  generalize L (1,0) = x at eL
  generalize L (0,1) = t at eL
  simp only [eL]
  rw [gaussPair_char hρ, integral_map (by fun_prop) (by fun_prop)]
  have e (g : ℝ × ℝ) : Complex.exp (((x*(√v*g.1)+t*(ρ/√v*g.1+√(1-ρ^2/v)*g.2) : ℝ) : ℂ)*Complex.I) =
      Complex.exp ((((x*√v+t*(ρ/√v) : ℝ)) : ℂ)*g.1*Complex.I)*Complex.exp (((t*√(1-ρ^2/v) : ℝ) : ℂ)*g.2*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun g : ℝ => Complex.exp ((((x*√v+t*(ρ/√v) : ℝ)) : ℂ)*g*Complex.I))
    fun g : ℝ => Complex.exp (((t*√(1-ρ^2/v) : ℝ) : ℂ)*g*Complex.I)]
  have c (y : ℝ) := charFun_gaussianReal (μ := 0) (v := 1) y
  simp only [charFun_apply_real] at c
  rw [c, c, ← Complex.exp_add]
  congr 1
  have s1 : √v^2 = v := Real.sq_sqrt hv.le
  have s2 : √(1-ρ^2/v)^2 = 1-ρ^2/v := Real.sq_sqrt (sub_nonneg.2 ((div_le_one hv).2 hρ))
  have r : (x*√v+t*(ρ/√v))^2+(t*√(1-ρ^2/v))^2 = v*x^2+2*ρ*x*t+t^2 := by
    have : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    rw [mul_pow t, s2, add_sq, mul_pow, mul_pow, div_pow, s1]
    field_simp; ring
  rw [← r]; push_cast; ring

/-- **The Gaussian pair satisfies the same formula.** -/
theorem pair_line {v ρ b τ : ℝ} (hv : 0 < v) (hρ : ρ^2 ≤ v) (hb : v*b = ρ*τ) {ψ : ℝ → ℝ} (hc : Continuous ψ) :
    ∫ p, Complex.exp ((τ*p.2 : ℝ)*Complex.I)*(ψ p.1 : ℂ) ∂gaussPair v ρ =
      Real.exp (-(τ^2/2))*(Real.exp (b^2*v/2)*tiltedMean v b ψ) := by
  rw [gaussPair_rotate hv hρ, integral_map (by fun_prop) (by fun_prop)]
  have s1 : √v^2 = v := Real.sq_sqrt hv.le
  have s2 : √(1-ρ^2/v)^2 = 1-ρ^2/v := Real.sq_sqrt (sub_nonneg.2 ((div_le_one hv).2 hρ))
  have v0 : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have k : τ*(ρ/√v) = b*√v := by field_simp; rw [s1]; linarith
  have e (g : ℝ × ℝ) : Complex.exp ((τ*(ρ/√v*g.1+√(1-ρ^2/v)*g.2) : ℝ)*Complex.I)*(ψ (√v*g.1) : ℂ) =
      (Complex.exp ((b*(√v*g.1) : ℝ)*Complex.I)*(ψ (√v*g.1) : ℂ))*
        Complex.exp (((τ*√(1-ρ^2/v) : ℝ) : ℂ)*g.2*Complex.I) := by
    have : τ*(ρ/√v*g.1+√(1-ρ^2/v)*g.2) = b*(√v*g.1)+τ*√(1-ρ^2/v)*g.2 := by linear_combination g.1*k
    rw [this, mul_right_comm (Complex.exp _) (ψ _ : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun g : ℝ => Complex.exp ((b*(√v*g) : ℝ)*Complex.I)*(ψ (√v*g) : ℂ))
    fun g : ℝ => Complex.exp (((τ*√(1-ρ^2/v) : ℝ) : ℂ)*g*Complex.I)]
  have c := charFun_gaussianReal (μ := 0) (v := 1) (τ*√(1-ρ^2/v))
  rw [charFun_apply_real] at c
  change tiltedMean v b ψ*_ = _
  rw [c, mul_comm, ← mul_assoc (Real.exp _ : ℂ), ← Complex.ofReal_mul (Real.exp _), ← Real.exp_add, Complex.ofReal_exp]
  congr 2
  have r : (τ*√(1-ρ^2/v))^2 = τ^2-b^2*v := by
    rw [mul_pow, s2]
    have : b = ρ*τ/v := by field_simp; linarith
    rw [this]; field_simp
  have r' : ((τ*√(1-ρ^2/v) : ℝ) : ℂ)^2 = ((τ^2-b^2*v : ℝ) : ℂ) := by rw [← r]; push_cast; ring
  push_cast at r' ⊢
  linear_combination (-1/2:ℂ)*r'

end SparseEdge.MicroLaw.Rate
