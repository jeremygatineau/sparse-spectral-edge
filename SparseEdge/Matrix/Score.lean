module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Matrix.Model
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The central limit theorem for the score

The score S is the centered number of edges of an n×n Bernoulli matrix, divided by √(nd). If np_n →
d, its characteristic function tends to exp(-t²/2) (`matrix_score_limit`). With s = t/√(nd) it is
the power n² of w = pe^{is(1-p)}+(1-p)e^{-isp}. The linear terms of w cancel, so n²(w-1) → -t²/2 by
Taylor's formula, and (1+g)^k → e^c whenever k → ∞ and kg → c. -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw
open SingularValues

/-- The limit (1+g)^k → e^c for k → ∞ and kg → c. -/
lemma pow_limit {k : ℕ → ℕ} {g : ℕ → ℂ} {c : ℂ} (hk : Tendsto k atTop atTop)
    (h : Tendsto (fun n => (k n : ℂ)*g n) atTop (𝓝 c)) :
    Tendsto (fun n => (1+g n)^k n) atTop (𝓝 (Complex.exp c)) := by
  have h0 : Tendsto g atTop (𝓝 0) := by
    have := h.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hk)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hk.eventually_ne_atTop 0] with n hn
    simp only [Function.comp_apply]; field_simp
  have d : HasDerivAt (fun z : ℂ => Complex.log (1+z)) 1 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_add 1).clog (by simp)
  have q := h.mul ((continuousAt_dslope_same.2 d.differentiableAt).tendsto.comp h0)
  rw [dslope_same, d.deriv, mul_one] at q
  refine ((Complex.continuous_exp.tendsto c).comp q).congr' ?_
  filter_upwards [h0.eventually_ne (show (0:ℂ) ≠ -1 by norm_num)] with n hn
  have e := sub_smul_dslope (fun z : ℂ => Complex.log (1+z)) 0 (g n)
  simp only [sub_zero, smul_eq_mul, add_zero, Complex.log_one] at e
  rw [Function.comp_apply, Function.comp_apply, mul_assoc, e, Complex.exp_nat_mul, Complex.exp_log]
  exact fun z => hn (by linear_combination z)

/-- The third-order Taylor bound on the imaginary axis. -/
lemma exp_taylor {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (x*Complex.I)-(1+x*Complex.I-x^2/2)‖ ≤ |x|^3 := by
  have n : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have := Complex.exp_bound (x := x*Complex.I) (by rwa [n]) (n := 3) (by norm_num)
  rw [n, show ∑ m ∈ Finset.range 3, ((x:ℂ)*Complex.I)^m/(m.factorial : ℂ) = 1+x*Complex.I-x^2/2 by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]; ring] at this
  refine this.trans ?_
  norm_num [Nat.factorial]; linarith [pow_nonneg (abs_nonneg x) 3]

/-- The characteristic function of a centered Bernoulli variable. -/
def coin (p s : ℝ) : ℂ :=
  p*Complex.exp ((s*(1-p) : ℝ)*Complex.I)+(1-p : ℝ)*Complex.exp ((s*(0-p) : ℝ)*Complex.I)

lemma coin_taylor {p s : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hs : |s| ≤ 1) :
    ‖coin p s-1-(-(p*(1-p)*s^2/2) : ℝ)‖ ≤ 2*p*|s|^3 := by
  let r (x : ℝ) := Complex.exp (x*Complex.I)-(1+x*Complex.I-x^2/2)
  have q0 : 0 ≤ 1-p := by linarith
  have a1 : |s*(1-p)| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg q0]; exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have a0 : |s*(0-p)| = p*|s| := by rw [zero_sub, abs_mul, abs_neg, abs_of_nonneg h0, mul_comm]
  have a0' : p*|s| ≤ |s| := mul_le_of_le_one_left (abs_nonneg _) h1
  have r1 : ‖r (s*(1-p))‖ ≤ |s|^3 := (exp_taylor (a1.trans hs)).trans (by gcongr)
  have r0 : ‖r (s*(0-p))‖ ≤ p*|s|^3 := by
    refine (exp_taylor (a0.le.trans (a0'.trans hs))).trans ?_
    rw [a0, mul_pow]
    gcongr
    exact pow_le_of_le_one h0 h1 (by norm_num)
  have e : coin p s-1-(-(p*(1-p)*s^2/2) : ℝ) = p*r (s*(1-p))+(1-p : ℝ)*r (s*(0-p)) := by
    simp only [coin, r]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg q0]
  have := mul_le_mul_of_nonneg_left r1 h0
  have := mul_le_mul (by linarith : 1-p ≤ 1) r0 (norm_nonneg _) zero_le_one
  linarith

/-- Products over the entries of a Bernoulli matrix. -/
lemma matrix_power (n : ℕ) (p : unitInterval) (h : ℝ → ℂ) :
    ∫ A, ∏ i, ∏ j, h (if A i j then 1 else 0) ∂(bernoulliMatrix n p) = (p*h 1+(1-p : ℝ)*h 0)^(n^2) := by
  rw [bernoulliMatrix, integral_fintype_prod_eq_pow (fun x : Fin n → Bool => ∏ j, h (if x j then 1 else 0)),
    integral_fintype_prod_eq_pow (fun b : Bool => h (if b then 1 else 0)), Fintype.card_fin, ← pow_mul, sq,
    integral_bernoulliMeasure]
  simp [Complex.real_smul]

/-- The score of an adjacency matrix with entry probability p. -/
def score {n : ℕ} (d p : ℝ) (A : Fin n → Fin n → Bool) : ℝ :=
  (∑ i, ∑ j, (if A i j then (1:ℝ) else 0)-n^2*p)/√(n*d)

/-- **The score of the sparse matrices is asymptotically standard Gaussian** whenever n p_n → d > 0.
This covers the tilted probabilities p_T with T = o(√n). -/
theorem matrix_score_limit {d : ℝ} (hd : 0 < d) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) (t : ℝ) :
    Tendsto (fun n => ∫ A, Complex.exp ((t*score d (p n) A : ℝ)*Complex.I) ∂bernoulliMatrix n (p n)) atTop
      (𝓝 (Complex.exp (-(t^2/2) : ℝ))) := by
  have n1 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let s (n : ℕ) := t/√(n*d)
  have s0 : Tendsto s atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp (n1.atTop_mul_const hd)).const_div_atTop t
  have p0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine (hp.div_atTop n1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have m : Tendsto (fun n : ℕ => (n:ℝ)^2*(p n*s n^2)) atTop (𝓝 (t^2)) := by
    have := (hp.div_const d).mul_const (t^2)
    rw [div_self hd.ne', one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    simp only [s]
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have main : Tendsto (fun n : ℕ => ((n^2 : ℕ) : ℂ)*(coin (p n) (s n)-1)) atTop (𝓝 (-(t^2/2) : ℝ)) := by
    have a : Tendsto (fun n : ℕ => ((-((n:ℝ)^2*(p n*s n^2)*(1-p n)/2) : ℝ) : ℂ)) atTop
        (𝓝 (-(t^2/2) : ℝ)) := by
      have := ((m.mul (p0.const_sub 1)).div_const 2).neg
      rw [sub_zero, mul_one] at this
      exact (Complex.continuous_ofReal.tendsto _).comp this
    refine (sub_zero (((-(t^2/2) : ℝ) : ℂ)) ▸ a.sub (?_ : Tendsto (fun n : ℕ => -(((n^2 : ℕ) : ℂ)*
      (coin (p n) (s n)-1-(-(p n*(1-p n)*s n^2/2) : ℝ)))) atTop (𝓝 0))).congr fun n => by push_cast; ring
    refine squeeze_zero_norm' ?_ (by simpa using (m.mul s0.abs).const_mul 2)
    filter_upwards [s0.abs.eventually_le_const (u := 1) (by simp)] with n hn
    rw [norm_neg, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (coin_taylor (p n).2.1 (p n).2.2 hn) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← sq_abs (s n)]; push_cast; ring
  refine (pow_limit (tendsto_pow_atTop two_ne_zero) main).congr fun n => ?_
  rw [add_sub_cancel, coin, ← matrix_power n (p n) fun x => Complex.exp ((s n*(x-p n) : ℝ)*Complex.I)]
  refine integral_congr_ae (.of_forall fun A => ?_)
  simp only [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, score, s]
  congr 3; ring

end SparseEdge.MicroLaw
