module

public import SparseEdge.Entrance.Character
public import SparseEdge.Walks.Statistic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


/-! # The pair (P, S) in the limit

Let the characteristic functions of random pairs (U,S) converge to

    exp(-(v x²/2+σxt)) ψ(t),   Re ψ(t) ≥ 1-σt²/2.

`exists_pair` gives a limit law μ of a pair (P,S). Then P is Gaussian with variance v, and E|P-S|² ≤ v-σ
(`pair_gap`). No moment has to be differentiated. The characteristic function of P-S is that of the pair on the line
t = -x, so E 2(1-cos h(P-S))/h² ≤ 2(1-exp((σ-v/2)h²)(1-σh²/2))/h² ≤ v-σ+O(h²), and h → 0 with Fatou's lemma.
The first hypothesis is the equation for waves, the second one a bound σ for the second moment of S. For the walk
statistic v = 1/(d-1) and σ = `walkVar d k`, so the bound v-σ is d⁻ᵏ/(d-1) (`walkVar_gap`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Walks

/-- The characteristic function of a law on the plane. -/
def pairChar (μ : Measure (ℝ × ℝ)) (x t : ℝ) : ℂ := ∫ p, Complex.exp (((x*p.1+t*p.2 : ℝ) : ℂ)*Complex.I) ∂μ

/-- The variance of P minus that of S. -/
lemma walkVar_gap {d : ℝ} (hd : 1 < d) (k : ℕ) : 1/(d-1)-walkVar d k = (1/d)^k/(d-1) := by
  have d1 : d-1 ≠ 0 := by linarith
  have d0 : d ≠ 0 := by linarith
  induction k with
  | zero => simp [walkVar]
  | succ k ih =>
    rw [walkVar, Finset.sum_range_succ, ← walkVar, ← sub_sub, ih, pow_succ]
    field_simp
    ring

section existence
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **Lévy's theorem**: a continuous limit of characteristic functions is one. -/
theorem exists_pair {X : ∀ i, Ω i → ℝ × ℝ} (mX : ∀ i, Measurable (X i)) {f : ℝ → ℝ → ℂ}
    (cf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (h : ∀ x t, Tendsto (fun i => ∫ w, Complex.exp (((x*(X i w).1+t*(X i w).2 : ℝ) : ℂ)*Complex.I) ∂P i) atTop
      (𝓝 (f x t))) :
    ∃ μ : ProbabilityMeasure (ℝ × ℝ), ∀ x t, pairChar μ x t = f x t := by
  let u (y : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y.1, y.2]
  let u' (y : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (y 0, y 1)
  have cu : Continuous u := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)
  have cu' : Continuous u' := by fun_prop
  have ip (y : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 2)) : inner ℝ y t = t 0*y 0+t 1*y 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  let ν (i) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(P i).map fun w => u (X i w), inferInstance⟩
  have char (t : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun i => charFun (ν i : Measure (EuclideanSpace ℝ (Fin 2))) t) atTop (𝓝 (f (t 0) (t 1))) := by
    refine (h (t 0) (t 1)).congr fun i => ?_
    simp only [charFun_apply, ν, ProbabilityMeasure.coe_mk]
    rw [integral_map (φ := fun w => u (X i w)) (cu.measurable.comp (mX i)).aemeasurable (by fun_prop)]
    simp only [ip]
    rfl
  have tight := isTightMeasureSet_of_tendsto_charFun (f := fun t : EuclideanSpace ℝ (Fin 2) => f (t 0) (t 1))
    (cf.comp cu').continuousAt char
  obtain ⟨ν', -, φ, hφ, lim⟩ := (isCompact_closure_of_isTightMeasureSet (S := Set.range ν)
    (tight.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))).tendsto_subseq
      fun i => subset_closure (Set.mem_range_self i)
  refine ⟨ν'.map u', fun x t => ?_⟩
  refine tendsto_nhds_unique ?_ ((char (u (x, t))).comp hφ.tendsto_atTop)
  have e : pairChar (ν'.map u' : Measure (ℝ × ℝ)) x t =
      charFun (ν' : Measure (EuclideanSpace ℝ (Fin 2))) (u (x, t)) := by
    have m : AEStronglyMeasurable (fun p : ℝ × ℝ => Complex.exp (((x*p.1+t*p.2 : ℝ) : ℂ)*Complex.I))
      ((ν' : Measure (EuclideanSpace ℝ (Fin 2))).map u') := by fun_prop
    rw [charFun_apply]
    refine (integral_map cu'.aemeasurable m).trans ?_
    simp only [ip]
    rfl
  rw [e]
  exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 lim (u (x, t))

end existence

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {v σ : ℝ}

/-- The first coordinate is Gaussian. -/
lemma pair_gaussian (hv : 0 ≤ v) (h : ∀ x, pairChar μ x 0 = Complex.exp (-(v*x^2/2) : ℝ)) :
    μ.map Prod.fst = gaussianReal 0 v.toNNReal := by
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have := h x
  simp only [pairChar, zero_mul, add_zero, Complex.ofReal_mul] at this
  rw [this, Real.coe_toNNReal _ hv]
  congr 1
  push_cast; ring

/-- The cosine test of a square. -/
lemma cos_test (y : ℝ) {h : ℝ} (hh : h ≠ 0) : 2*(1-Real.cos (h*y))/h^2 = y^2*Real.sinc (h*y/2)^2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [Real.sinc_of_ne_zero (by positivity), show h*y = 2*(h*y/2) by ring, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring

/-- **The distance of P and S** from the characteristic function of P-S. -/
theorem pair_gap {m : ℝ → ℝ} (char : ∀ h, (pairChar μ h (-h)).re = Real.exp ((σ-v/2)*h^2)*m h)
    (low : ∀ h, 1-σ*h^2/2 ≤ m h) :
    Integrable (fun x => (x.1-x.2)^2) μ ∧ ∫ x, (x.1-x.2)^2 ∂μ ≤ v-σ := by
  let h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have h0 (n) : 0 < h n := by positivity
  have hl : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (x : ℝ × ℝ) : ℝ := 2*(1-Real.cos (h n*(x.1-x.2)))/h n^2
  have f0 (n x) : 0 ≤ f n x := by
    have := Real.cos_le_one (h n*(x.1-x.2))
    exact div_nonneg (by linarith) (by positivity)
  have ci (n) : Integrable (fun x : ℝ × ℝ => Real.cos (h n*(x.1-x.2))) μ :=
    .of_bound (by fun_prop) 1 (.of_forall fun x => Real.abs_cos_le_one _)
  have fi (n) : Integrable (f n) μ := (((integrable_const 1).sub (ci n)).const_mul 2).div_const _
  let a := σ-v/2
  have up : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ v-σ+a*σ*h n^2 := by
    have : Tendsto (fun n => σ*h n^2/2) atTop (𝓝 0) := by simpa using ((hl.pow 2).const_mul σ).div_const 2
    filter_upwards [this.eventually_le_const one_pos] with n hn
    have c : ∫ x, Real.cos (h n*(x.1-x.2)) ∂μ = Real.exp (a*h n^2)*m (h n) := by
      rw [← char, pairChar]
      have i : Integrable (fun p : ℝ × ℝ => Complex.exp (((h n*p.1+-h n*p.2 : ℝ) : ℂ)*Complex.I)) μ :=
        .of_bound (by fun_prop) 1 (.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
      refine Eq.trans ?_ (integral_re i)
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re]
      congr 1; ring
    have e : ∫ x, f n x ∂μ = 2*(1-Real.exp (a*h n^2)*m (h n))/h n^2 := by
      simp only [f]
      rw [integral_div, integral_const_mul, integral_sub (integrable_const 1) (ci n), c]; simp
    rw [e, div_le_iff₀ (by have := h0 n; positivity)]
    have p1 := mul_le_mul_of_nonneg_left (low (h n)) (Real.exp_pos (a*h n^2)).le
    have p2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*h n^2)) (sub_nonneg.2 hn)
    simp only [a] at *
    nlinarith
  have bl : Tendsto (fun n => v-σ+a*σ*h n^2) atTop (𝓝 (v-σ)) := by
    simpa using ((hl.pow 2).const_mul (a*σ)).const_add (v-σ)
  have pos : 0 ≤ v-σ := ge_of_tendsto bl (up.mono fun n hn => (integral_nonneg (f0 n)).trans hn)
  have pt (x : ℝ × ℝ) : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 (.ofReal ((x.1-x.2)^2))) := by
    refine ENNReal.tendsto_ofReal ?_
    simp only [f, cos_test _ (h0 _).ne']
    have : Tendsto (fun n => h n*(x.1-x.2)/2) atTop (𝓝 0) := by simpa using (hl.mul_const (x.1-x.2)).div_const 2
    simpa using (((Real.continuous_sinc.tendsto 0).comp this).pow 2).const_mul ((x.1-x.2)^2)
  have fatou : ∫⁻ x, .ofReal ((x.1-x.2)^2) ∂μ ≤ .ofReal (v-σ) := by
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
          refine lintegral_congr fun x => (pt x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, .ofReal (f n x) ∂μ) atTop := lintegral_liminf_le fun n => by fun_prop
      _ ≤ liminf (fun n => ENNReal.ofReal (v-σ+a*σ*h n^2)) atTop := by
          refine liminf_le_liminf (up.mono fun n hn => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (fi n) (.of_forall (f0 n))]
          exact ENNReal.ofReal_le_ofReal hn
      _ = _ := (ENNReal.tendsto_ofReal bl).liminf_eq
  have ms : AEStronglyMeasurable (fun x : ℝ × ℝ => (x.1-x.2)^2) μ := by fun_prop
  have nn : 0 ≤ᵐ[μ] fun x : ℝ × ℝ => (x.1-x.2)^2 := .of_forall fun x => sq_nonneg _
  refine ⟨⟨ms, (hasFiniteIntegral_iff_ofReal nn).2 (fatou.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn ms]
  exact ENNReal.toReal_le_of_le_ofReal pos fatou

end SparseEdge.Walks
