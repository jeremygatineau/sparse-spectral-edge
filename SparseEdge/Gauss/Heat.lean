module

public import SparseEdge.Gauss.Quadratic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-! # Gaussian expectations as functions of the mean and the size of the noise

For the Gaussian vector G = Σ gᵢeᵢ in a normed space, `heat` is E f(M+tG) as a function of (M,t). It is differentiable
if f has a bounded derivative (`heat_deriv`). If f has a second-order Taylor formula with the quadratic term q, the
derivative in t is 2t E Σ q(eᵢ,eᵢ) (`heat_time`). The proof adds a small independent copy of the noise, uses the Taylor
formula for one step (`noise_step`), and needs no second derivative of f. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw

section means
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded continuous function is integrable. -/
lemma integrable_bounded [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] {φ : Ω → ℝ} {A : ℝ}
    (c : Continuous φ) (h : ∀ x, ‖φ x‖ ≤ A) : Integrable φ μ := .of_bound c.aestronglyMeasurable A (ae_of_all _ h)

/-- Close functions have close means. -/
lemma mean_close {φ ψ B : Ω → ℝ} (h1 : Integrable φ μ) (h2 : Integrable ψ μ) (h3 : Integrable B μ)
    (h : ∀ x, |φ x-ψ x| ≤ B x) : |∫ x, φ x ∂μ-∫ x, ψ x ∂μ| ≤ ∫ x, B x ∂μ := by
  rw [← integral_sub h1 h2]
  exact norm_integral_le_of_norm_le h3 (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x))

end means

variable {I : Type*} [Fintype I]

/-- A rotation of two independent Gaussian vectors. -/
lemma std_mix {a b : ℝ} (h : a^2+b^2 = 1) : MeasurePreserving (fun p : (I → ℝ) × (I → ℝ) => a • p.1+b • p.2)
    ((std I).prod (std I)) (std I) := by
  have one : MeasurePreserving (fun p : ℝ × ℝ => a*p.1+b*p.2) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have m : ∀ c : ℝ, (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (c^2).toNNReal := fun c => by
      rw [gaussianReal_map_const_mul]; congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)]
    have c := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := (a^2).toNNReal) (v₂ := (b^2).toNNReal)
    rw [← m, ← m, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), ← Real.toNNReal_add (sq_nonneg a) (sq_nonneg b), h] at c
    simpa [Function.comp_def] using c
  exact (measurePreserving_pi (fun _ : I => (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => gaussianReal 0 1)
    fun _ => one).comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The noise with coefficients e. -/
def noise (e : I → E) (g : I → ℝ) : E := ∑ i, g i • e i

/-- The noise is a continuous function of its coordinates. -/
lemma noise_continuous (e : I → E) : Continuous (noise e) := by unfold noise; fun_prop

/-- All moments of the noise are finite. -/
lemma noise_moment (e : I → E) (k : ℕ) : Integrable (fun g : I → ℝ => ‖noise e g‖^k) (std I) := by
  have h : MemLp (noise e) k (std I) := memLp_finsetSum _ fun i _ => by
    refine ((std_coord i k (by simp)).norm.const_mul ‖e i‖).mono
      (by fun_prop : Continuous fun g : I → ℝ => g i • e i).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [norm_smul, norm_mul, norm_norm, norm_norm, mul_comm]
  exact h.integrable_norm_pow'

/-- The expectation as a function of the mean and the size of the noise. -/
def heat (e : I → E) (f : E → ℝ) (p : E × ℝ) : ℝ := ∫ g, f (p.1+p.2 • noise e g) ∂(std I)

/-- The map (M,t) ↦ M + tG. -/
def shiftL (e : I → E) (g : I → ℝ) : E × ℝ →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ _ _+(ContinuousLinearMap.snd ℝ E ℝ).smulRight (noise e g)

lemma shiftL_apply (e : I → E) (g : I → ℝ) (p : E × ℝ) : shiftL e g p = p.1+p.2 • noise e g := rfl

variable {f : E → ℝ} {C A : ℝ}

/-- **The expectation is differentiable** in the mean and the size of the noise. -/
theorem heat_deriv (e : I → E) (hf : ContDiff ℝ 1 f) (hC : ∀ Q, ‖fderiv ℝ f Q‖ ≤ C) (hA : ∀ Q, ‖f Q‖ ≤ A)
    (p : E × ℝ) : ∃ D : E × ℝ →L[ℝ] ℝ, HasFDerivAt (heat e f) D p ∧
      ∀ v, Integrable (fun g => fderiv ℝ f (p.1+p.2 • noise e g) (v.1+v.2 • noise e g)) (std I) ∧
        D v = ∫ g, fderiv ℝ f (p.1+p.2 • noise e g) (v.1+v.2 • noise e g) ∂(std I) := by
  have cm := noise_continuous e
  let D (q : E × ℝ) (g : I → ℝ) : E × ℝ →L[ℝ] ℝ := (fderiv ℝ f (shiftL e g q)).comp (shiftL e g)
  have bd : ∀ q g, ‖D q g‖ ≤ C*(1+‖noise e g‖) := fun q g => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC _) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0)))
    rw [shiftL_apply, add_mul, one_mul, mul_comm ‖noise e g‖]
    refine (norm_add_le _ _).trans (add_le_add (norm_fst_le v) ((norm_smul _ _).trans_le ?_))
    gcongr; exact norm_snd_le v
  have cD : Continuous (D p) := by
    have c1 : Continuous fun g => shiftL e g p := by simp only [shiftL_apply]; fun_prop
    have c2 : Continuous (shiftL e) := continuous_const.add
      ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp cm)
    exact ((hf.continuous_fderiv (by simp)).comp c1).clm_comp c2
  have dom : Integrable (fun g => C*(1+‖noise e g‖)) (std I) := by
    simpa using ((integrable_const 1).add (noise_moment e 1)).const_mul C
  have iD : Integrable (D p) (std I) := dom.mono' cD.aestronglyMeasurable (ae_of_all _ (bd p))
  have c (q : E × ℝ) : Continuous fun g => f (shiftL e g q) :=
    hf.continuous.comp (by simp only [shiftL_apply]; fun_prop)
  exact ⟨∫ g, D p g ∂(std I), hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q g => f (shiftL e g q))
    (F' := D) (s := Set.univ) univ_mem (Eventually.of_forall fun q => (c q).aestronglyMeasurable)
    (integrable_bounded (c p) fun g => hA _) cD.aestronglyMeasurable (ae_of_all _ fun g q _ => bd q g) dom
    (ae_of_all _ fun g q _ => ((hf.differentiable (by simp) _).hasFDerivAt).comp q (shiftL e g).hasFDerivAt),
    fun v => ⟨iD.apply_continuousLinearMap v, ContinuousLinearMap.integral_apply iD v⟩⟩

/-- The semigroup property. -/
lemma heat_semigroup (e : I → E) (hf : Continuous f) (hA : ∀ Q, ‖f Q‖ ≤ A) (M : E) {t δ : ℝ} (ht : 0 < t)
    (hδ : 0 < δ) : Integrable (fun g => ∫ h, f (M+t • noise e g+√δ • noise e h) ∂(std I)) (std I) ∧
      heat e f (M, √(t^2+δ)) = ∫ g, ∫ h, f (M+t • noise e g+√δ • noise e h) ∂(std I) ∂(std I) := by
  have cm := noise_continuous e
  have ic : Integrable (fun p : (I → ℝ) × (I → ℝ) => f (M+t • noise e p.1+√δ • noise e p.2)) ((std I).prod (std I)) :=
    integrable_bounded (hf.comp (by fun_prop)) fun g => hA _
  refine ⟨ic.integral_prod_left, .trans ?_ (integral_prod _ ic)⟩
  set s := √(t^2+δ)
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ss : s^2 = t^2+δ := Real.sq_sqrt (by positivity)
  have mp := std_mix (I := I) (a := t/s) (b := √δ/s) (by
    rw [div_pow, div_pow, Real.sq_sqrt hδ.le, ← add_div, ← ss, div_self (by positivity)])
  have := integral_map mp.measurable.aemeasurable (μ := (std I).prod (std I)) (f := fun g => f (M+s • noise e g))
    (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)
  rw [mp.map_eq] at this
  refine this.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  have combo : noise e ((t/s) • p.1+(√δ/s) • p.2) = (t/s) • noise e p.1+(√δ/s) • noise e p.2 := by
    simp only [noise, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, smul_sum]
  simp only [combo, smul_add, smul_smul, mul_div_cancel₀ _ s0.ne', add_assoc]

lemma quotient_limit {a : ℝ → ℝ} {S K : ℝ} (h : ∀ δ, 0 < δ → |a δ-δ*S| ≤ δ*√δ*K) :
    Tendsto (fun δ => δ⁻¹*a δ) (𝓝[>] 0) (𝓝 S) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun δ : ℝ => √δ*K) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [show δ⁻¹*a δ-S = δ⁻¹*(a δ-δ*S) by field_simp, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hδ),
    inv_mul_le_iff₀ hδ, ← mul_assoc]
  exact h δ hδ

section flow
variable {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (e : I → E)

/-- One step of the noise at a fixed point. -/
lemma noise_step (hf : ContDiff ℝ 1 f) (hA : ∀ Q, ‖f Q‖ ≤ A)
    (hq : ∀ Q X, |f (Q+X)-f Q-fderiv ℝ f Q X-q Q X X| ≤ C*‖X‖^3) (Q : E) {δ : ℝ} (hδ : 0 < δ) :
    |∫ g, f (Q+√δ • noise e g) ∂(std I)-f Q-δ*∑ i, q Q (e i) (e i)| ≤ δ*√δ*(C*∫ g, ‖noise e g‖^3 ∂(std I)) := by
  have cm := noise_continuous e
  obtain ⟨a, a0⟩ := std_lin ((fderiv ℝ f Q).toLinearMap) e
  obtain ⟨b, b0⟩ := white_std.bilin (q Q) e
  have i := ((integrable_const (f Q)).add (a.const_mul √δ)).add (b.const_mul δ)
  have m := mean_close (μ := std I) (φ := fun g => f (Q+√δ • noise e g))
    (integrable_bounded (hf.continuous.comp (by fun_prop)) fun g => hA _) i
    (((noise_moment e 3).const_mul C).const_mul (δ*√δ)) fun g => ?_
  · rw [integral_const_mul, integral_const_mul,
      integral_add' ((integrable_const _).add (a.const_mul √δ)) (b.const_mul δ),
      integral_add' (integrable_const _) (a.const_mul √δ), integral_const_mul, integral_const_mul, a0, b0] at m
    simpa [sub_sub] using m
  · have h := hq Q (√δ • noise e g)
    have s : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, s,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg δ), mul_pow] at h
    refine le_of_eq_of_le ?_ (h.trans (le_of_eq ?_))
    · simp only [Pi.add_apply, ← sub_sub]; rfl
    · rw [pow_succ, pow_two, s]; ring

/-- **The derivative in the size of the noise.** -/
theorem heat_time (hf : ContDiff ℝ 1 f) (hA : ∀ Q, ‖f Q‖ ≤ A)
    (hq : ∀ Q X, |f (Q+X)-f Q-fderiv ℝ f Q X-q Q X X| ≤ C*‖X‖^3) {B : ℝ} (hB : ∀ Q, |∑ i, q Q (e i) (e i)| ≤ B)
    {M : E} {t : ℝ} (ht : 0 < t) {D : E × ℝ →L[ℝ] ℝ} (hD : HasFDerivAt (heat e f) D (M, t)) :
    Integrable (fun g => ∑ i, q (M+t • noise e g) (e i) (e i)) (std I) ∧
    D (0, 1) = 2*t*∫ g, ∑ i, q (M+t • noise e g) (e i) (e i) ∂(std I) := by
  have cm := noise_continuous e
  have cM : Continuous fun g => f (M+t • noise e g) := hf.continuous.comp (by fun_prop)
  have step := fun g δ (hδ : 0 < δ) => noise_step e hf hA hq (M+t • noise e g) hδ
  -- the diagonal sum is measurable, as a limit
  have meas : StronglyMeasurable fun g => ∑ i, q (M+t • noise e g) (e i) (e i) := by
    refine stronglyMeasurable_of_tendsto (𝓝[>] (0:ℝ)) (f := fun δ g =>
      δ⁻¹*(∫ h, f (M+t • noise e g+√δ • noise e h) ∂(std I)-f (M+t • noise e g))) (fun δ => ?_)
      (tendsto_pi_nhds.2 fun g => quotient_limit (step g))
    have c : Continuous (Function.uncurry fun g h : I → ℝ => f (M+t • noise e g+√δ • noise e h)) :=
      hf.continuous.comp (by fun_prop)
    exact (c.stronglyMeasurable.integral_prod_right.sub cM.stronglyMeasurable).const_mul _
  have iS : Integrable (fun g => ∑ i, q (M+t • noise e g) (e i) (e i)) (std I) :=
    .of_bound meas.aestronglyMeasurable B (ae_of_all _ fun g => hB _)
  refine ⟨iS, ?_⟩
  have i0 : Integrable (fun g => f (M+t • noise e g)) (std I) := integrable_bounded cM fun g => hA _
  let h : ℝ → ℝ := fun δ => heat e f (M, √(t^2+δ))
  have l2 := quotient_limit (a := fun δ => h δ-h 0) (S := ∫ g, ∑ i, q (M+t • noise e g) (e i) (e i) ∂(std I))
    (K := C*∫ g, ‖noise e g‖^3 ∂(std I)) fun δ hδ => by
      obtain ⟨i1, eq⟩ := heat_semigroup e hf.continuous hA M ht hδ
      have m := mean_close i1 (i0.add (iS.const_mul δ)) (integrable_const _) fun g => by
        simpa only [Pi.add_apply, ← sub_sub] using step g δ hδ
      rw [integral_add' i0 (iS.const_mul δ), integral_const_mul, ← eq, ← sub_sub] at m
      simpa [h, heat, Real.sqrt_sq ht.le] using m
  have dh : HasDerivAt h (D ((1/(2*t)) • (0, 1))) 0 := by
    have s : HasDerivAt (fun δ : ℝ => √(t^2+δ)) (1/(2*t)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_add (t^2)).sqrt (by simp; positivity)
      simpa [Real.sqrt_sq ht.le] using this
    have pr : HasDerivAt (fun δ : ℝ => (M, √(t^2+δ))) ((1/(2*t)) • ((0:E), (1:ℝ))) 0 :=
      ((hasDerivAt_const _ _).prodMk s).congr_deriv (by simp)
    have hD' : HasFDerivAt (heat e f) D ((fun δ : ℝ => (M, √(t^2+δ))) 0) := by simpa [Real.sqrt_sq ht.le] using hD
    exact hD'.comp_hasDerivAt 0 pr
  have l1 := (hasDerivAt_iff_tendsto_slope.1 dh).mono_left
    (nhdsWithin_mono 0 (fun x hx => (ne_of_gt hx) : Set.Ioi (0:ℝ) ⊆ {0}ᶜ))
  rw [show slope h 0 = fun δ => δ⁻¹*(h δ-h 0) by ext δ; simp [slope_def_field, div_eq_inv_mul]] at l1
  rw [← tendsto_nhds_unique l1 l2, map_smul, smul_eq_mul]
  field_simp

end flow

end SparseEdge.MicroLaw
