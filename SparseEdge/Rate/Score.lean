module

public import SparseEdge.Balance.Budgets
public import SparseEdge.Matrix.Tilt
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The number of edges with a rate

The characteristic function of the score is the power w^(n²) of that of one centered coin. Since |w| ≤ 1, the distance
from exp(n²ζ), where ζ = -p(1-p)s²/2 is the second-order term, is at most n²|w-exp ζ| (`score_power`). For the tilted law
at a time T ≤ n^(1/8) this gives `score_rate`, with the error C/T. -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open SingularValues Drift Closing

/-- Powers of two numbers in the unit disc. -/
lemma pow_diff {w y : ℂ} (hw : ‖w‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) : ‖w^k-y^k‖ ≤ k*‖w-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show w^(k+1)-y^(k+1) = w^k*(w-y)+(w^k-y^k)*y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have := mul_le_of_le_one_left (norm_nonneg (w-y)) (pow_le_one₀ (n := k) (norm_nonneg w) hw)
    have := mul_le_of_le_one_right (norm_nonneg (w^k-y^k)) hy
    push_cast; linarith

/-- The exponential is a contraction on the negative axis. -/
lemma exp_diff {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : |Real.exp a-Real.exp b| ≤ |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
  have e : Real.exp b = Real.exp a*Real.exp (b-a) := by rw [← Real.exp_add]; congr 1; ring
  have := Real.add_one_le_exp (b-a)
  have := Real.exp_pos a
  have := Real.exp_le_one_iff.2 ha
  rw [e]; nlinarith

/-- The characteristic function of the score at one size, for entries with np ≤ d. -/
lemma score_power {d t : ℝ} {n : ℕ} (hd : 0 < d) (hn : d ≤ n) (p : unitInterval) (hp : (n:ℝ)*p ≤ d)
    (ht : |t| ≤ √(n*d)) :
    ‖∫ A, Complex.exp ((t*score d p A : ℝ)*Complex.I) ∂bernoulliMatrix n p-
      (Real.exp (-(t^2/2*(n*p/d*(1-p)))) : ℂ)‖ ≤ (2*|t|^3+t^4)/√(n*d) := by
  have n0 : 0 < (n:ℝ) := hd.trans_le hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.1 n0 : 0 < n)
  set r := √(n*d)
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r^2 = n*d := Real.sq_sqrt (by positivity)
  let s := t/r
  have p0 : 0 ≤ (p:ℝ) := p.2.1
  have p1 : (p:ℝ) ≤ 1 := p.2.2
  have s1 : |s| ≤ 1 := by rw [abs_div, abs_of_pos r0]; exact (div_le_one r0).2 ht
  have q1 : (p:ℝ)*(1-p) ≤ p := mul_le_of_le_one_right p0 (by linarith)
  have q0 : 0 ≤ (p:ℝ)*(1-p) := mul_nonneg p0 (by linarith)
  let ζ : ℝ := -(p*(1-p)*s^2/2)
  have s2 : s^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) s1
  have ζ0 : ζ ≤ 0 := by simp only [ζ]; have := mul_nonneg q0 (sq_nonneg s); linarith
  have ζ1 : |ζ| ≤ p*s^2/2 := by
    rw [abs_of_nonpos ζ0]; simp only [ζ, neg_neg]; gcongr
  -- the integral is a power
  have e : ∫ A, Complex.exp ((t*score d p A : ℝ)*Complex.I) ∂bernoulliMatrix n p = coin p s^(n^2) := by
    rw [coin, ← matrix_power n p fun x => Complex.exp ((s*(x-p) : ℝ)*Complex.I)]
    refine integral_congr_ae (.of_forall fun A => ?_)
    simp only [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, score, s, r]
    congr 3; ring
  have e' : (Real.exp (-(t^2/2*(n*p/d*(1-p)))) : ℂ) = (Real.exp ζ : ℂ)^(n^2) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    simp only [ζ, s]; rw [div_pow, r2]; push_cast; field_simp
  have c1 : ‖coin p s‖ ≤ 1 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg p0, Real.norm_of_nonneg (by linarith)]
    ring
  have x1 : ‖(Real.exp ζ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 ζ0
  have one : ‖coin p s-(Real.exp ζ : ℂ)‖ ≤ 2*p*|s|^3+(p*s^2/2)^2 := by
    have a := coin_taylor p0 p1 s1
    have b : ‖Complex.exp (ζ:ℂ)-1-ζ‖ ≤ ‖(ζ:ℂ)‖^2 := Complex.norm_exp_sub_one_sub_id_le (by
      rw [Complex.norm_real]; refine ζ1.trans ?_; nlinarith [mul_le_mul p1 s2 (sq_nonneg s) zero_le_one])
    rw [Complex.norm_real, Real.norm_eq_abs] at b
    rw [show coin p s-(Real.exp ζ : ℂ) = (coin p s-1-(ζ:ℂ))-(Complex.exp (ζ:ℂ)-1-ζ) by push_cast; ring]
    exact (norm_sub_le _ _).trans (add_le_add a (b.trans (by gcongr)))
  rw [e, e']
  refine (pow_diff c1 x1 _).trans ((mul_le_mul_of_nonneg_left one (Nat.cast_nonneg _)).trans ?_)
  have rn : r ≤ n := by
    rw [show r = √(n*d) from rfl, Real.sqrt_le_left n0.le]; nlinarith
  have b1 : ((n^2 : ℕ):ℝ)*(2*p*|s|^3) ≤ 2*|t|^3/r := by
    have : |s|^3 = |t|^3/(r*(n*d)) := by simp only [s]; rw [abs_div, abs_of_pos r0, div_pow, ← r2]; ring
    rw [this]; push_cast
    calc _ = ((n:ℝ)*p)*(2*|t|^3/(r*d)) := by field_simp
      _ ≤ d*(2*|t|^3/(r*d)) := by gcongr
      _ = _ := by field_simp
  have b2 : ((n^2 : ℕ):ℝ)*(p*s^2/2)^2 ≤ t^4/r := by
    have : s^2 = t^2/(n*d) := by simp only [s]; rw [div_pow, r2]
    rw [this]; push_cast
    calc _ = ((n:ℝ)*p)^2*(t^4/(4*(n:ℝ)^2*d^2)) := by field_simp; ring
      _ ≤ d^2*(t^4/(4*(n:ℝ)^2*d^2)) := by gcongr
      _ = t^4/(4*(n:ℝ)^2) := by field_simp
      _ ≤ t^4/r := by gcongr; nlinarith
  rw [add_div, mul_add]
  exact add_le_add b1 b2

/-- **The number of edges under the tilted law**, at a time T ≤ n^(1/8), with the error C/T. -/
theorem score_rate {d : ℝ} (hd : 1 < d) (t : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℕ → ℝ, 1 ≤ T n →
    T n ≤ (n:ℝ)^(1/8:ℝ) →
    ‖∫ w, Complex.exp ((t*S d T n w : ℝ)*Complex.I) ∂tiltedLaw d T n-(Real.exp (-(t^2/2)) : ℂ)‖ ≤ C/T n := by
  refine ⟨(2*|t|^3+t^4)+t^2*(1+d), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max d (t^2)), eventually_gt_atTop 0]
    with n hn n0 T T1 T8
  have dn : d ≤ n := (le_max_left _ _).trans hn
  have np : (0:ℝ) < n := by exact_mod_cast n0
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have tn : t^2 ≤ n*d := ((le_max_right d (t^2)).trans hn).trans (le_mul_of_one_le_right np.le hd.le)
  have d0 : 0 < d := by linarith
  have T0 : 0 < T n := by linarith
  have tp := tilt_le d0 dn T0.le
  have ex := tilt_expansion d0 dn T0.le
  set p := tilt d (T n) n
  have p0 : 0 ≤ (p:ℝ) := p.2.1
  have p1 : (p:ℝ) ≤ 1 := p.2.2
  have pn : (n:ℝ)*p ≤ d := by rw [mul_comm]; exact (le_div_iff₀ np).1 tp
  have rt : √(n:ℝ) ≤ √(n*d) := Real.sqrt_le_sqrt (le_mul_of_one_le_right np.le hd.le)
  have key := score_power (t := t) d0 dn p pn (Real.abs_le_sqrt tn)
  set q := (n:ℝ)*p/d
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := (div_le_one d0).2 pn
  have a1 : T n/√n ≤ 1/T n := by scale [n1, T1, T8]
  have a0 : 1/(n:ℝ) ≤ 1/T n := by scale [n1, T1, T8]
  have a2 : (T n^2+d)/n ≤ (1+d)*(1/T n) := by
    have : T n^2/n ≤ 1/T n := by scale [n1, T1, T8]
    have := mul_le_mul_of_nonneg_left a0 d0.le
    rw [add_div, div_eq_mul_one_div d]; linarith
  have a3 : (p:ℝ) ≤ d*(1/T n) := by
    refine tp.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left a0 d0.le
  have a4 : |-(t^2/2*(q*(1-p)))-(-(t^2/2))| ≤ t^2*(1+d)*(1/T n) := by
    have b : |1-q*(1-p)| ≤ 2*(1+d)*(1/T n) := by
      have := mul_le_of_le_one_left p0 q1
      have := mul_nonneg q0 p0
      have c : 0 ≤ 1/T n := by positivity
      have dc := mul_nonneg d0.le c
      have ex1 := ex.1
      clear key
      rw [show 1-q*(1-p) = (1-q)+q*p by ring, abs_of_nonneg (by linarith)]
      linarith
    rw [show -(t^2/2*(q*(1-p)))-(-(t^2/2)) = t^2/2*(1-q*(1-p)) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ t^2/2*(2*(1+d)*(1/T n)) := by gcongr
      _ = _ := by ring
  have b1 : ‖(Real.exp (-(t^2/2*(q*(1-p)))) : ℂ)-(Real.exp (-(t^2/2)) : ℂ)‖ ≤ t^2*(1+d)*(1/T n) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (exp_diff ?_ (by have := sq_nonneg t; linarith)).trans a4
    have := mul_nonneg (by positivity : 0 ≤ t^2/2) (mul_nonneg q0 (sub_nonneg.2 p1)); linarith
  have b2 : (2*|t|^3+t^4)/√(n*d) ≤ (2*|t|^3+t^4)*(1/T n) := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (le_trans ?_ rt)) (by positivity)
    scale [n1, T1, T8]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (key.trans b2) b1).trans_eq ?_)
  ring

end SparseEdge.MicroLaw.Rate
