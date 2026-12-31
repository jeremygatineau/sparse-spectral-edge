module

public import SparseEdge.Gauss.Limit
public import SparseEdge.Matrix.Model
public import SparseEdge.Process.Converge
public import SparseEdge.Process.Loop

@[expose] public section


/-! # The process law of the Gaussian lists

The canonical list with parameters (p,c) has size 16ᵏ, constant mean and time u_k ~ 4ᵏ√c. `gaussLaw N p c` is the
limit law of its configurations. Its trace tests are the limits `limitA` of `gaussian_limit` (`gaussLaw_test`), so only
bounded mean masses are needed for its existence. The loop equation at λ = 0 has the leading term -x³. It bounds the
third moment of Tr K at every width κ ≥ 1 by a multiple of κ⁴ (`gauss_cubic`).

A list of m equal weights b at time u is the matrix (u/√b) I + √u G = √(um) (ζ I + G/√m) with ζ² = u/(bm). Here
u = mb - p, so ζ² = 1 - p/(mb), where mb ~ √(cm). Hence L(p,c) is, up to the factor c^(1/4), the edge law of a Ginibre
matrix at a point of squared modulus 1 - p/√(cm).

The coefficients of the loop equation of the lists converge: m/u² → 1/c, (um-L²)/u² → p/c, 1/u → 0. For λ > 0 its
integrand is a bounded continuous function of the configuration (`loop_bound`), affine in the first two coefficients
and quadratic in the third. Hence the identity passes to the limit. `gaussLaw_loop` states it for the limit law at every
width κ. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius BoundedContinuousFunction
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues Replace Resolvent

/-! ### The configuration of a matrix -/

/-- The configuration of singular values of a matrix. -/
def cloud {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) : Cloud := config (singularValues Q)

section matrix
variable {m : ℕ} {κ : ℝ} (Q : Matrix (Fin m) (Fin m) ℂ)

lemma cloud_trace (hκ : 0 < κ) : (cloud Q).trace κ = reg κ Q := by
  rw [cloud, config_trace, reg_eigen hκ]; simp only [singularValues_sq]; rfl

lemma cloud_mass_le : (cloud Q).mass ≤ m := by
  rw [cloud, config_mass]
  simpa using sum_le_card_nsmul univ (fun i => comp (singularValues Q i)) 1 fun i _ => (comp_bounds _).2

/-- Rescaling the matrix by the width. -/
lemma K_scale {n : Type*} [Fintype n] [DecidableEq n] (hκ : 0 < κ) (Q : Matrix n n ℂ) :
    Resolvent.K 1 (κ⁻¹ • Q) = κ^2 • Resolvent.K κ Q := by
  refine Matrix.inv_eq_right_inv ?_
  have : Resolvent.gram 1 (κ⁻¹ • Q) = (κ^2)⁻¹ • Resolvent.gram κ Q := by
    have k : (κ^2)⁻¹*κ^2 = 1 := inv_mul_cancel₀ (by positivity)
    simp only [Resolvent.gram, conjTranspose_smul, star_trivial, smul_mul_smul_comm, smul_add, Complex.coe_smul,
      smul_smul, k, one_pow, one_smul]
    congr 2; ring
  rw [this, smul_mul_smul_comm, Resolvent.gram_K hκ, inv_mul_cancel₀ (by positivity), one_smul]

lemma cloud_power (hκ : 0 < κ) (j : ℕ) : (cloud Q).power κ (j+1) = kk (κ⁻¹ • Q) (j+1) := by
  rw [cloud, config_power, kk, KK, K_scale hκ, smul_pow, trace_smul, Resolvent.K_trace_pow hκ, Complex.smul_re,
    Complex.ofReal_re, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [singularValues_sq, div_eq_mul_inv, mul_pow]; rfl

end matrix

/-! ### The canonical lists -/

/-- The common weight of the canonical list. -/
def canB (c : ℝ) (k : ℕ) : ℝ := √(c+1/4^k)/4^k
/-- The time of the canonical list. -/
def canU (p c : ℝ) (k : ℕ) : ℝ := 4^k*√(c+1/4^k)-p

/-- The matrix of the canonical list. -/
def canQ (N : Noise) (p c : ℝ) (k : ℕ) (g : Fin (16^k) × Fin (16^k) × Fin N.c → ℝ) :
    Matrix (Fin (16^k)) (Fin (16^k)) ℂ := model N (fun _ => canB c k) (canU p c k) g

lemma canQ_eq (N : Noise) (p c : ℝ) (k : ℕ) (g : Fin (16^k) × Fin (16^k) × Fin N.c → ℝ) :
    canQ N p c k g = (canU p c k/√(canB c k)) • 1+√(canU p c k) • N.mat g := by
  ext i j
  by_cases h : i = j
  · subst h; simp [canQ, model]
  · simp [canQ, model, h]

lemma canQ_cloud (N : Noise) (p c : ℝ) (k : ℕ) : Measurable fun g => cloud (canQ N p c k g) := by
  refine Cloud.measurable_of_traces fun j => ?_
  simp only [cloud_trace _ (scale_pos j), canQ_eq, mat_sum]
  exact ((reg_smooth (scale_pos j)).continuous.comp (by fun_prop)).measurable

/-- The law of the configuration of the canonical list. -/
def gaussCloud (N : Noise) (p c : ℝ) (k : ℕ) : ProbabilityMeasure Cloud :=
  ⟨(std _).map fun g => cloud (canQ N p c k g), inferInstance⟩

variable {N : Noise} {ϑ p c : ℝ} {k : ℕ}

lemma gaussCloud_integral {Φ : Cloud → ℝ} (h : Measurable Φ) :
    ∫ w, Φ w ∂(gaussCloud N p c k : Measure Cloud) = ∫ g, Φ (cloud (canQ N p c k g)) ∂(std _) :=
  integral_map (canQ_cloud N p c k).aemeasurable h.aestronglyMeasurable

/-- The masses of a list are bounded, so continuous functions are integrable. -/
lemma gaussCloud_integrable {Φ : Cloud → ℝ} (h : Continuous Φ) : Integrable Φ (gaussCloud N p c k : Measure Cloud) := by
  obtain ⟨M, hM⟩ := (Cloud.isCompact_mass (16^k : ℕ)).exists_bound_of_continuousOn h.continuousOn
  exact (integrable_map_measure h.aestronglyMeasurable (canQ_cloud N p c k).aemeasurable).2
    (.of_bound (h.measurable.comp (canQ_cloud N p c k)).aestronglyMeasurable M
      (.of_forall fun g => hM _ (cloud_mass_le _)))

/-- The coefficients a, q and v of the loop equation of the list. -/
def canA (p c : ℝ) (k : ℕ) : ℝ := ((16^k : ℕ) : ℝ)/canU p c k^2
@[inherit_doc canA]
def canP (p c : ℝ) (k : ℕ) : ℝ := (canU p c k*(16^k : ℕ)-(canU p c k/√(canB c k))^2)/canU p c k^2

/-- With h = 4⁻ᵏ and e = √(c+h) the coefficients are 1/(e-ph)², p/(e(e-ph)) and h/(e-ph). -/
lemma can_tendsto (hc : 0 < c) (p : ℝ) : (∀ᶠ k in atTop, 0 < canU p c k) ∧ Tendsto (canA p c) atTop (𝓝 (1/c)) ∧
    Tendsto (canP p c) atTop (𝓝 (p/c)) ∧ Tendsto (fun k => 1/canU p c k) atTop (𝓝 0) := by
  have s : 0 < √c := Real.sqrt_pos.2 hc
  have lim {f : ℝ → ℝ} (hf : ContinuousAt f 0) : Tendsto (fun k : ℕ => f (1/4^k)) atTop (𝓝 (f 0)) :=
    hf.tendsto.comp (by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4:ℝ)⁻¹) (by norm_num) (by norm_num))
  have den : ∀ᶠ k : ℕ in atTop, 0 < √(c+1/4^k)-p*(1/4^k) :=
    (lim (f := fun h => √(c+h)-p*h) (by fun_prop)).eventually (lt_mem_nhds (by simpa using s))
  have u (k : ℕ) : canU p c k = 4^k*(√(c+1/4^k)-p*(1/4^k)) := by unfold canU; field_simp
  have pw (k : ℕ) : ((16^k : ℕ) : ℝ) = 4^k*4^k := by rw [← mul_pow]; norm_num
  refine ⟨den.mono fun k hk => by rw [u]; positivity, ?_, ?_, ?_⟩
  · refine ((lim (f := fun h => 1/(√(c+h)-p*h)^2) (by fun_prop (disch := simp [s.ne']))).congr'
      (den.mono fun k hk => ?_)).trans_eq (by simp [Real.sq_sqrt hc.le])
    rw [canA, u, pw]; field_simp
  · refine ((lim (f := fun h => p/(√(c+h)*(√(c+h)-p*h))) (by fun_prop (disch := simp [s.ne']))).congr'
      (den.mono fun k hk => ?_)).trans_eq (by simp [Real.mul_self_sqrt hc.le])
    have e0 : 0 < √(c+1/(4:ℝ)^k) := Real.sqrt_pos.2 (by positivity)
    rw [canP, pw, div_pow, Real.sq_sqrt (by unfold canB; positivity), canB, u]
    generalize √(c+1/(4:ℝ)^k) = e at *
    field_simp; ring
  · refine ((lim (f := fun h => h/(√(c+h)-p*h)) (by fun_prop (disch := simp [s.ne']))).congr'
      (den.mono fun k hk => ?_)).trans_eq (by simp)
    rw [u]; field_simp

lemma loop_continuous (ϑ a q v l κ : ℝ) : Continuous fun w : Cloud => loop ϑ a q v l (w.power κ) := by
  unfold loop loopPoly; fun_prop

/-- The loop equation of the lists, as a statement on the law of the configuration, at every width. -/
lemma gaussCloud_loop (h : Kind N ϑ) (hu : 0 < canU p c k) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) :
    ∫ w, loop ϑ (κ^4*canA p c k) (κ^2*canP p c k) (κ^2*(1/canU p c k)) l (w.power κ)
      ∂(gaussCloud N p c k : Measure Cloud) = 0 := by
  rw [gaussCloud_integral (loop_continuous ..).measurable, ← loop_equation (n := Fin (16^k)) h
    (canU p c k/√(canB c k)/κ) (u := canU p c k/κ^2) (by positivity) l]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have e : κ⁻¹ • canQ N p c k g = (canU p c k/√(canB c k)/κ) • 1+√(canU p c k/κ^2) • N.mat g := by
    rw [canQ_eq, smul_add, smul_smul, smul_smul, Real.sqrt_div hu.le, Real.sqrt_sq hκ.le]
    congr 2 <;> ring
  have m : (Fintype.card (Fin (16^k)) : ℝ) = (16^k : ℕ) := by rw [Fintype.card_fin]
  simp only [← e, loop_congr (cloud_power _ hκ), m]
  congr 1 <;> [rw [canA]; rw [canP]; skip] <;> field_simp

/-! ### Existence of the limit law -/

/-- For λ = 0 the leading term -x³ of the loop equation controls the others, at every width κ ≥ 1. -/
lemma loop_cubic (h : Kind N ϑ) (a q : ℝ) {v κ : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hκ : 1 ≤ κ) (w : Cloud) :
    w.trace κ^3 ≤ 2*(a+2*(|q|+10)^2)*κ^4-2*loop ϑ (κ^4*a) (κ^2*q) (κ^2*v) 0 (w.power κ) := by
  obtain ⟨x0, -, -⟩ := w.power_facts κ 0
  obtain ⟨p2, p1, -⟩ := w.power_facts κ 1
  obtain ⟨p3, -, -⟩ := w.power_facts κ 2
  rw [← w.power_one]
  simp only [loop, loopPoly, neg_zero, zero_mul, Real.exp_zero, mul_zero, Nat.reduceAdd, zero_add] at *
  have K1 : 1 ≤ κ^2 := one_le_pow₀ hκ
  rw [show κ^4 = (κ^2)^2 by ring]
  generalize w.power κ 1 = x, w.power κ 2 = y, w.power κ 3 = z, κ^2 = K at *
  have b0 : 10 ≤ |q|+10 := by linarith [abs_nonneg q]
  have q0 := le_abs_self q
  generalize |q| = Q at *
  have BK : 1 ≤ (Q+10)*K := by nlinarith
  have s1 : 0 ≤ x*(x-4)^2 := by positivity
  have s2 : (Q+10)*K*x ≤ x^3/4+2*(Q+10)^2*K^2 := by
    rcases le_total x (2*((Q+10)*K)) with l | l
    · nlinarith [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (Q+10)*K), pow_nonneg x0 3]
    · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul l l (by positivity) x0) x0, mul_nonneg x0 (sub_nonneg.2 BK),
        mul_nonneg (mul_nonneg x0 (sub_nonneg.2 BK)) (by positivity : 0 ≤ (Q+10)*K), sq_nonneg ((Q+10)*K)]
  have t1 : K*(q*x) ≤ K*(Q*x) := by gcongr
  have t2 : x*x^2 ≤ x*(x+K*v)^2 := by gcongr; nlinarith [mul_nonneg (by linarith : 0 ≤ K) hv]
  have t3 : (x+K*v)*(x-y) ≤ (x+K*1)*x := by gcongr; linarith
  have t4 : 0 ≤ (x+K*v)*(x-y) := mul_nonneg (by positivity) (by linarith)
  have t5 : x*1 ≤ x*K := by gcongr
  have t6 := mul_nonneg x0 p2
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> nlinarith

/-- **Third moments of all wide traces of the lists** -/
theorem gauss_cubic (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ η : ℝ, 1 ≤ η →
    ∫ w, w.trace η^3 ∂(gaussCloud N p c k : Measure Cloud) ≤ C*η^4 := by
  obtain ⟨pos, a, q, v⟩ := can_tendsto hc p
  have B := (a.add ((((q.abs).add_const 10).pow 2).const_mul 2)).const_mul 2
  refine ⟨2*(1/c+2*(|p/c|+10)^2)+1, by positivity, ?_⟩
  filter_upwards [pos, v.eventually_le_const one_pos, B.eventually_le_const (lt_add_one _)] with k u v le η he
  have il := gaussCloud_integrable (N := N) (p := p) (c := c) (k := k)
    (loop_continuous ϑ (η^4*canA p c k) (η^2*canP p c k) (η^2*(1/canU p c k)) 0 η)
  refine (integral_mono (gaussCloud_integrable ((Cloud.continuous_trace η).pow 3)) ((integrable_const _).sub
    (il.const_mul 2)) fun w => loop_cubic h _ _ (by positivity) v he w).trans ?_
  refine (integral_sub (integrable_const _) (il.const_mul 2)).trans_le ?_
  have z : ∫ w, 2*loop ϑ (η^4*canA p c k) (η^2*canP p c k) (η^2*(1/canU p c k)) 0 (w.power η)
      ∂(gaussCloud N p c k : Measure Cloud) = 0 := by
    rw [integral_const_mul, gaussCloud_loop h u (by positivity) 0, mul_zero]
  rw [z, integral_const, probReal_univ, one_smul, sub_zero]
  gcongr

/-- The mean masses of the lists are bounded. -/
lemma gaussCloud_mass (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∃ C : NNReal, ∀ᶠ k in atTop,
    ∫⁻ w, .ofReal w.mass ∂(gaussCloud N p c k : Measure Cloud) ≤ C := by
  obtain ⟨C, -, hC⟩ := gauss_cubic h hc p
  refine ⟨Real.toNNReal (1+C), hC.mono fun k hk => ?_⟩
  have i := gaussCloud_integrable (N := N) (p := p) (c := c) (k := k) Cloud.continuous_mass
  have i3 := gaussCloud_integrable (N := N) (p := p) (c := c) (k := k) (Cloud.continuous_mass.pow 3)
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall Cloud.mass_nonneg)]
  refine ENNReal.ofReal_le_ofReal ((integral_mono i ((integrable_const 1).add i3) fun w => ?_).trans
    ((integral_add (integrable_const 1) i3).trans_le ?_))
  · change w.mass ≤ 1+w.mass^3
    nlinarith [w.mass_nonneg, mul_nonneg w.mass_nonneg (sq_nonneg (w.mass-1))]
  · simpa [Cloud.trace_one] using hk 1 le_rfl

lemma gaussCloud_test {J : Type} [Fintype J] {η : J → ℝ} (he : ∀ j, 0 < η j) {F : (J → ℝ) → ℝ} (hF : Continuous F) :
    ∫ w, F (fun j => w.trace (η j)) ∂(gaussCloud N p c k : Measure Cloud) = canon N η F p c k := by
  refine (gaussCloud_integral (hF.comp (continuous_pi fun j => Cloud.continuous_trace (η j))).measurable).trans ?_
  simp only [Function.comp_apply, cloud_trace _ (he _)]; rfl

instance : Inhabited Cloud := ⟨config (N := 0) fun _ => 0⟩

/-- **The law L(p,c) of the limiting configuration.** -/
def gaussLaw (N : Noise) (p c : ℝ) : ProbabilityMeasure Cloud := limUnder atTop (gaussCloud N p c)

/-- The tests of the lists converge, by `canon_limit`. -/
lemma canon_tendsto (hc : 0 < c) (p : ℝ) {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} (he : ∀ j, 0 < η j)
    {F : (J → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    Tendsto (canon N η F p c) atTop (𝓝 (limitA N η F p c)) :=
  canon_limit he hF hs N p hc.le

/-- The laws of the canonical lists converge weakly. -/
theorem gauss_tendsto (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : Tendsto (gaussCloud N p c) atTop (𝓝 (gaussLaw N p c)) := by
  obtain ⟨C, bound⟩ := gaussCloud_mass h hc p
  exact tendsto_nhds_limUnder (exists_limit bound fun J _ _ η F he hF hs =>
    ⟨_, by simpa only [gaussCloud_test he hF.continuous] using canon_tendsto hc p he hF hs⟩)

/-- Bounded continuous functions pass to the limit. -/
lemma gauss_integral (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) {Φ : Cloud → ℝ} (hΦ : Nice Φ) :
    Tendsto (fun k => ∫ w, Φ w ∂(gaussCloud N p c k : Measure Cloud)) atTop
      (𝓝 (∫ w, Φ w ∂(gaussLaw N p c : Measure Cloud))) := by
  obtain ⟨cΦ, C, hC⟩ := hΦ
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (gauss_tendsto h hc p)
    (.ofNormedAddCommGroup Φ cΦ C hC)

/-- **The trace tests of the process law are the limits `limitA`.** -/
theorem gaussLaw_test (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ}
    (he : ∀ j, 0 < η j) {F : (J → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∫ w, F (fun j => w.trace (η j)) ∂(gaussLaw N p c : Measure Cloud) = limitA N η F p c := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hF.continuous
  have := gauss_integral h hc p (Φ := fun w => F fun j => w.trace (η j))
    ⟨hF.continuous.comp (continuous_pi fun j => Cloud.continuous_trace (η j)), A, fun w => hA _⟩
  simp only [gaussCloud_test he hF.continuous] at this
  exact tendsto_nhds_unique this (canon_tendsto hc p he hF hs)

/-! ### The loop equation of the limit law -/

lemma pow_exp {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) (n : ℕ) : x^n*Real.exp (-l*x) ≤ n.factorial*(1/l)^n := by
  have := Real.pow_div_factorial_le_exp (l*x) (by positivity) n
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have e : x^n = n.factorial*(1/l)^n*((l*x)^n/n.factorial) := by
    have : (1/l)^n*(l*x)^n = x^n := by rw [← mul_pow]; congr 1; field_simp
    rw [← this]; field_simp
  rw [e]; gcongr

/-- For λ > 0 the integrand is bounded, with explicit dependence on λ and uniformly in the width. -/
lemma loop_bound (h : Kind N ϑ) (a q v : ℝ) {l : ℝ} (hl : 0 < l) (κ : ℝ) (w : Cloud) :
    |loop ϑ a q v l (w.power κ)| ≤ |a|+|q| * (1/l)+12*(1+|v|)^2*(1+1/l)^3 := by
  have poly := loopPoly_bound h a q v hl (k := w.power κ) (w.power_facts κ · |>.1) (w.power_facts κ · |>.2.1)
    (w.power_facts κ · |>.2.2)
  have x0 := (w.power_facts κ 0).1
  rw [loop, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  rw [zero_add] at x0
  generalize w.power κ 1 = x at *
  have e (n) := pow_exp hl x0 n
  have E0 := (Real.exp_pos (-l*x)).le
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  refine (mul_le_mul_of_nonneg_right poly E0).trans ?_
  have m0 : 0 < 1/l := by positivity
  have lm : l*(1/l) = 1 := by field_simp
  have v0 := abs_nonneg v
  generalize 1/l = m, Real.exp (-l*x) = E, |v| = V at *
  norm_num [Nat.factorial] at e0 e1 e2 e3
  calc _ = |a| * E+|q| * (x*E)+x^3*E+(V^2+2*V+4+4*l*V)*(x*E)+(2*V+3+16*l+4*l^2)*(x^2*E) := by ring
    _ ≤ |a| * 1+|q| * m+6*m^3+(V^2+2*V+4+4*l*V)*m+(2*V+3+16*l+4*l^2)*(2*m^2) := by gcongr
    _ = |a|+|q| * m+(6*m^3+(V^2+2*V+36)*m+(2*V+3)*(2*m^2)+4*V+8) := by linear_combination (32*m+4*V+8*(l*m+1))*lm
    _ ≤ _ := by
      gcongr
      refine sub_nonneg.1 ?_
      ring_nf; positivity

lemma loop_nice (h : Kind N ϑ) (a q v : ℝ) {l : ℝ} (hl : 0 < l) (κ : ℝ) :
    Nice fun w : Cloud => loop ϑ a q v l (w.power κ) :=
  ⟨loop_continuous .., _, loop_bound h a q v hl κ⟩

/-- The integrand is affine in a and q and quadratic in v, hence a combination of five fixed functions. -/
lemma loop_split (ϑ a q v l : ℝ) (k : ℕ → ℝ) :
    loop ϑ a q v l k = ∑ i : Fin 5, ![1-a-q-v^2, a, q, (v^2+v)/2, (v^2-v)/2] i*
      loop ϑ (![0, 1, 0, 0, 0] i) (![0, 0, 1, 0, 0] i) (![0, 0, 0, 1, -1] i) l k := by
  simp [Fin.sum_univ_five, loop, loopPoly]; ring

/-- **The loop equation of the limit law**, at every width κ. -/
theorem gaussLaw_loop (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    ∫ w, loop ϑ (κ^4*(1/c)) (κ^2*(p/c)) 0 l (w.power κ) ∂(gaussLaw N p c : Measure Cloud) = 0 := by
  obtain ⟨pos, a, q, v⟩ := can_tendsto hc p
  replace a := a.const_mul (κ^4); replace q := q.const_mul (κ^2); replace v := v.const_mul (κ^2)
  rw [mul_zero] at v
  obtain ⟨J, split, lim⟩ : ∃ J : ProbabilityMeasure Cloud → Fin 5 → ℝ,
      (∀ (μ : ProbabilityMeasure Cloud) (a q v : ℝ), ∫ w, loop ϑ a q v l (w.power κ) ∂(μ : Measure Cloud) =
        ∑ i, ![1-a-q-v^2, a, q, (v^2+v)/2, (v^2-v)/2] i*J μ i) ∧
      ∀ i, Tendsto (fun k => J (gaussCloud N p c k) i) atTop (𝓝 (J (gaussLaw N p c) i)) := by
    let f (i : Fin 5) (w : Cloud) : ℝ :=
      loop ϑ (![0, 1, 0, 0, 0] i) (![0, 0, 1, 0, 0] i) (![0, 0, 0, 1, -1] i) l (w.power κ)
    have nice (i) : Nice (f i) := loop_nice h _ _ _ hl κ
    refine ⟨fun μ i => ∫ w, f i w ∂(μ : Measure Cloud), fun μ a q v => ?_, fun i => gauss_integral h hc p (nice i)⟩
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => ((nice i).integrable _).const_mul _]
    exact integral_congr_ae (.of_forall fun w => loop_split ..)
  refine tendsto_nhds_unique (Tendsto.congr' (pos.mono fun k hu => gaussCloud_loop h hu hκ l) ?_) tendsto_const_nhds
  simp only [split]
  refine tendsto_finsetSum _ fun i _ => .mul ?_ (lim i)
  fin_cases i
  exacts [((a.const_sub 1).sub q).sub (v.pow 2), a, q, ((v.pow 2).add v).div_const 2, ((v.pow 2).sub v).div_const 2]

end SparseEdge.MicroLaw.Process
