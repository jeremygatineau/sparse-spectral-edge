module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import SparseEdge.Tools.Mean
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The entrance law from the equation for waves

`gaussPair v r` is the joint law of the centered trace and the score in the limit. The score is the
number of edges, centered and divided by √(nd), its asymptotic standard deviation (`Matrix/Score`, H_n in the statements).

Let X = (X_k) be random variables and S a score. For a wave e = exp(i(∑ ξ_k X_k+tS)) suppose that
for every k

    E χ X_k e = i (v ∑ ξ_k+rt) E χ e + o(1),

where χ is a cutoff with E χ → 1. The right side does not depend on k. Along the ray y ↦ yξ this is
a linear differential equation for the characteristic function (`wave_limit`, `wave_char`). It determines the
limit, which is the characteristic function of (P, …, P, S') for a Gaussian pair (P, S'), and Lévy's
theorem gives convergence in law (`law_of_waves`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SparseEdge.MicroLaw

/-- The law of a centered Gaussian pair (P, S) with variances v and 1 and covariance r. -/
def gaussPair (v r : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun g => (√(v-r^2)*g.1+r*g.2, g.2)

instance (v r : ℝ) : IsProbabilityMeasure (gaussPair v r) := by unfold gaussPair; infer_instance

/-- The characteristic function of the Gaussian pair. -/
lemma gaussPair_char {v r : ℝ} (hr : r^2 ≤ v) (x t : ℝ) :
    ∫ p, Complex.exp (((x*p.1+t*p.2 : ℝ) : ℂ)*Complex.I) ∂(gaussPair v r)
      = Complex.exp (((-(v*x^2+2*r*x*t+t^2)/2 : ℝ) : ℂ)) := by
  have hc : Continuous fun p : ℝ × ℝ => Complex.exp (((x*p.1+t*p.2 : ℝ) : ℂ)*Complex.I) := by fun_prop
  rw [gaussPair, integral_map (by fun_prop) hc.aestronglyMeasurable]
  have e : ∀ g : ℝ × ℝ, Complex.exp (((x*(√(v-r^2)*g.1+r*g.2)+t*g.2 : ℝ) : ℂ)*Complex.I)
      = Complex.exp ((x*√(v-r^2) : ℝ)*g.1*Complex.I)*Complex.exp ((x*r+t : ℝ)*g.2*Complex.I) := fun g => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun g : ℝ => Complex.exp ((x*√(v-r^2) : ℝ)*g*Complex.I))
    (fun g : ℝ => Complex.exp ((x*r+t : ℝ)*g*Complex.I)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have s : (√(v-r^2))^2 = v-r^2 := Real.sq_sqrt (by linarith)
  have s' : ((√(v-r^2) : ℝ) : ℂ)^2 = v-r^2 := by exact_mod_cast congrArg Complex.ofReal s
  push_cast
  linear_combination (-(x:ℂ)^2/2)*s'

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Lévy's theorem for a vector on the diagonal**: the limit is (P, …, P, S) for a pair (P, S) of any law μ. -/
theorem diagonal_law {κ : Type*} [Fintype κ] {X : ∀ i, Ω i → (κ → ℝ) × ℝ}
    (mX : ∀ i, Measurable (X i)) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (h : ∀ (ξ : κ → ℝ) (t : ℝ), Tendsto
      (fun i => ∫ w, Complex.exp (((∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ) : ℂ)*Complex.I) ∂P i) atTop
      (𝓝 (∫ p, Complex.exp ((((∑ k, ξ k)*p.1+t*p.2 : ℝ) : ℂ)*Complex.I) ∂μ))) :
    TendstoInDistribution X atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2)) P μ := by
  let u (y : (κ → ℝ) × ℝ) : EuclideanSpace ℝ (Option κ) := WithLp.toLp 2 fun k => k.elim y.2 y.1
  let u' (y : EuclideanSpace ℝ (Option κ)) : (κ → ℝ) × ℝ := (fun k => y (some k), y none)
  have cu : Continuous u :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by cases k <;> simp <;> fun_prop)
  have ip (y) (t : EuclideanSpace ℝ (Option κ)) : inner ℝ (u y) t = ∑ k, t (some k)*y.1 k+t none*y.2 := by
    simp [u, PiLp.inner_apply, Fintype.sum_option, add_comm]
  have k : TendstoInDistribution (fun i w => u (X i w)) atTop (fun p : ℝ × ℝ => u (fun _ => p.1, p.2)) P μ := by
    refine .of_tendsto_charFun (fun i => (cu.measurable.comp (mX i)).aemeasurable) (by fun_prop) fun t => ?_
    simp only [charFun_apply]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [ip, ← Finset.sum_mul]
    refine (h (fun k => t (some k)) (t none)).congr fun i => ?_
    rw [integral_map (φ := fun w => u (X i w)) (cu.measurable.comp (mX i)).aemeasurable (by fun_prop)]
    simp only [ip]
  simpa [u, u', Function.comp_def] using k.continuous_comp (g := u') (by fun_prop)

/-- **Lévy's theorem for a vector on the Gaussian line.** -/
theorem vector_law {κ : Type*} [Fintype κ] {X : ∀ i, Ω i → (κ → ℝ) × ℝ}
    (mX : ∀ i, Measurable (X i)) {v r : ℝ} (hr : r^2 ≤ v)
    (h : ∀ (ξ : κ → ℝ) (t : ℝ), Tendsto
      (fun i => ∫ w, Complex.exp (((∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ) : ℂ)*Complex.I) ∂P i) atTop
      (𝓝 (Complex.exp ((-(v*(∑ k, ξ k)^2+2*r*(∑ k, ξ k)*t+t^2)/2 : ℝ) : ℂ)))) :
    TendstoInDistribution X atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2)) P (gaussPair v r) :=
  diagonal_law mX fun ξ t => by rw [gaussPair_char hr]; exact h ξ t

variable [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] {χ U S : ∀ i, Ω i → ℝ}

/-- **The equation of the characteristic function.** If the wave e_y = exp(i(yU+tS)) satisfies E χ U
e_y = i(vy+b) E χ e_y up to a vanishing error, then E e_1 is asymptotic to exp(-v/2-b) E exp(itS).
-/
theorem wave_limit {v b t : ℝ} {z : ℂ} {E : ℕ → ℝ} (hv : 0 ≤ v) (hχ : ∀ i w, χ i w ≤ 1)
    (loss : Tendsto (fun i => ∫ w, 1-χ i w ∂P i) atTop (𝓝 0))
    (score : Tendsto (fun i => ∫ w, Complex.exp ((t*S i w : ℝ)*Complex.I) ∂P i) atTop (𝓝 z))
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1,
      ‖(∫ w, (U i w : ℂ)*((χ i w : ℂ)*Complex.exp ((y*U i w+t*S i w : ℝ)*Complex.I)) ∂P i)-
        Complex.I*(v*y+b : ℝ)*∫ w, (χ i w : ℂ)*Complex.exp ((y*U i w+t*S i w : ℝ)*Complex.I) ∂P i‖ ≤ E i) :
    Tendsto (fun i => ∫ w, Complex.exp ((U i w+t*S i w : ℝ)*Complex.I) ∂P i) atTop
      (𝓝 (Complex.exp (-(v/2+b) : ℝ)*z)) := by
  let e (i) (y : ℝ) (w : Ω i) := Complex.exp ((y*U i w+t*S i w : ℝ)*Complex.I)
  let f (i) (y : ℝ) := ∫ w, (χ i w : ℂ)*e i y w ∂P i
  have drop (y) : Tendsto (fun i => ∫ w, e i y w ∂P i-f i y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) loss
    rw [← FiniteMean.sub]
    refine FiniteMean.norm_le fun w => ?_
    rw [← one_sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hχ i w))]
  let A (y : ℝ) := v*y^2/2+b*y
  have ode : Tendsto (fun i => Complex.exp (A 1)*f i 1-Complex.exp (A 0)*f i 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hE.const_mul (Real.exp (v+|b|)))
    filter_upwards [h] with i hi
    have df (y) : HasDerivAt (f i) (Complex.I*∫ w, (U i w : ℂ)*((χ i w : ℂ)*e i y w) ∂P i) y := by
      have := Fintype.ofFinite (Ω i)
      simp only [f, integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine .fun_sum fun w _ => ?_
      have d : HasDerivAt (fun y : ℝ => y*U i w+t*S i w) (U i w) y := by
        simpa using ((hasDerivAt_id' y).mul_const (U i w)).add_const (t*S i w)
      convert (((d.ofReal_comp.mul_const Complex.I).cexp.const_mul (χ i w : ℂ)).const_smul
        ((P i).real {w})) using 1
      simp only [e, Complex.real_smul]; ring
    have dA (y) : HasDerivAt (fun y => Complex.exp (A y)) (Complex.exp (A y)*(v*y+b : ℝ)) y := by
      refine (HasDerivAt.ofReal_comp ?_).cexp
      refine ((((hasDerivAt_id' y).fun_pow 2).const_mul v).div_const 2).fun_add
        ((hasDerivAt_id' y).const_mul b) |>.congr_deriv ?_
      norm_num; ring
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun y _ => ((dA y).fun_mul (df y)).hasDerivWithinAt) fun y hy => ?_
    rw [show ∀ a B M F : ℂ, a*B*F+a*(Complex.I*M) = a*(Complex.I*(M-Complex.I*B*F)) from
      fun a B M F => by linear_combination a*B*F*Complex.I_sq, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hi y ⟨hy.1, hy.2.le⟩) (norm_nonneg _) (Real.exp_pos _).le
    have y1 : y^2 ≤ 1 := pow_le_one₀ hy.1 hy.2.le
    have by1 : b*y ≤ |b| := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_of_le_one_right (abs_nonneg _) hy.2.le)
    simp only [A]; nlinarith [mul_le_mul_of_nonneg_left y1 hv]
  have f0 : Tendsto (fun i => f i 0) atTop (𝓝 z) := by simpa [e] using score.sub (drop 0)
  have := (drop 1).add ((ode.add (f0.const_mul (Complex.exp (A 0)))).const_mul (Complex.exp (-A 1 : ℝ)))
  simpa [A, e, mul_add, ← mul_assoc, ← Complex.exp_add] using this

/-- **The characteristic function from the equation for waves.** For the waves e_y = exp(i(y ∑ ξ_k X_k+tS)) let all
coordinates X_k satisfy the same equation E χ X_k e_y = i(vy ∑ ξ_k+rt) E χ e_y, up to a vanishing error. Then
E e_1 is asymptotic to exp(-v(∑ ξ_k)²/2-rt ∑ ξ_k) E exp(itS). The law of S is arbitrary. -/
theorem wave_char {κ : Type*} [Fintype κ] {X : ∀ i, Ω i → (κ → ℝ) × ℝ} {v r t : ℝ} {ξ : κ → ℝ} {z : ℂ} (hv : 0 ≤ v)
    (hχ : ∀ i w, χ i w ≤ 1)
    (loss : Tendsto (fun i => ∫ w, 1-χ i w ∂P i) atTop (𝓝 0))
    (score : Tendsto (fun i => ∫ w, Complex.exp ((t*(X i w).2 : ℝ)*Complex.I) ∂P i) atTop (𝓝 z))
    {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0)) {C : ℝ}
    (hC : ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1, ∀ k,
      let f w := (χ i w : ℂ)*Complex.exp ((y*∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ)*Complex.I)
      ‖∫ w, ((X i w).1 k : ℂ)*f w ∂P i-Complex.I*(v*(y*∑ k, ξ k)+r*t : ℝ)*∫ w, f w ∂P i‖ ≤ C*E i) :
    Tendsto (fun i => ∫ w, Complex.exp (((∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ) : ℂ)*Complex.I) ∂P i) atTop
      (𝓝 (Complex.exp (-(v*(∑ k, ξ k)^2/2+r*t*∑ k, ξ k) : ℝ)*z)) := by
  refine wave_limit (v := v*(∑ k, ξ k)^2) (b := r*t*∑ k, ξ k) (U := fun i w => ∑ k, ξ k*(X i w).1 k)
    (E := fun i => (∑ k, |ξ k|)*(C*E i)) (mul_nonneg hv (sq_nonneg _)) hχ loss score
    (by simpa using (hE.const_mul C).const_mul (∑ k, |ξ k|)) (hC.mono fun i hi y hy => ?_)
  set f := fun w => (χ i w : ℂ)*Complex.exp ((y*∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ)*Complex.I)
  have e : ∫ w, ((∑ k, ξ k*(X i w).1 k : ℝ) : ℂ)*f w ∂P i-
      Complex.I*(v*(∑ k, ξ k)^2*y+r*t*∑ k, ξ k : ℝ)*∫ w, f w ∂P i =
      ∑ k, (ξ k : ℂ)*(∫ w, ((X i w).1 k : ℂ)*f w ∂P i-Complex.I*(v*(y*∑ k, ξ k)+r*t : ℝ)*∫ w, f w ∂P i) := by
    have : ∫ w, ((∑ k, ξ k*(X i w).1 k : ℝ) : ℂ)*f w ∂P i =
        ∑ k, (ξ k : ℂ)*∫ w, ((X i w).1 k : ℂ)*f w ∂P i := by
      simp only [← integral_const_mul, ← FiniteMean.sum, Complex.ofReal_sum, Finset.sum_mul,
        Complex.ofReal_mul, mul_assoc]
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    push_cast; ring
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hi y hy k) (norm_nonneg _)

/-- **The entrance law from the equation for waves.** For the waves e_y = exp(i(y ∑ ξ_k X_k+tS)) all
coordinates X_k satisfy the same equation E χ X_k e_y = i(vy ∑ ξ_k+rt) E χ e_y, up to a vanishing
error. Hence (X, S) converges in law to (P, …, P, S'), where (P, S') is the Gaussian pair with
variances v and 1 and covariance r. -/
theorem law_of_waves {κ : Type*} [Fintype κ] {X : ∀ i, Ω i → (κ → ℝ) × ℝ} {v r : ℝ} (hr : r^2 ≤ v)
    (hχ : ∀ i w, χ i w ≤ 1)
    (loss : Tendsto (fun i => ∫ w, 1-χ i w ∂P i) atTop (𝓝 0))
    (score : ∀ t : ℝ, Tendsto (fun i => ∫ w, Complex.exp ((t*(X i w).2 : ℝ)*Complex.I) ∂P i) atTop
      (𝓝 (Complex.exp (-(t^2/2) : ℝ)))) {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ (ξ : κ → ℝ) (t : ℝ), ∃ C, ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1, ∀ k,
      let f w := (χ i w : ℂ)*Complex.exp ((y*∑ k, ξ k*(X i w).1 k+t*(X i w).2 : ℝ)*Complex.I)
      ‖∫ w, ((X i w).1 k : ℂ)*f w ∂P i-Complex.I*(v*(y*∑ k, ξ k)+r*t : ℝ)*∫ w, f w ∂P i‖ ≤ C*E i) :
    TendstoInDistribution X atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2)) P (gaussPair v r) := by
  refine vector_law (fun i => .of_discrete) hr fun ξ t => ?_
  obtain ⟨C, hC⟩ := h ξ t
  convert wave_char ((sq_nonneg r).trans hr) hχ loss (score t) hE hC using 2
  rw [← Complex.exp_add]; push_cast; ring_nf

end SparseEdge.MicroLaw
