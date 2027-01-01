module

public import SparseEdge.Coarse.LogWindow
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Widths, the cubic equation and the count

At a width `a → 0` the statistic `b = a + m(a)`, with `m(a) = resolventMean`, should satisfy the cubic equation
`c b³ = a` with `c = 1/(1-1/d)`. We measure the error by `discrepancy c a b = (a - c b³)/(a + b³)`, which needs
no lower bound on `b` and is Lipschitz in `b` on the scale `a^(1/3)`. A width is balanced (`BalancedWidth`) if
its discrepancy tends to zero in probability. All steps from the coarse widths to the critical width are
statements about this one property.

* `balanced_of_mean`: at widths far above the critical one the variance bound for the trace reduces the
  property to the discrepancy of the mean.
* `count_of_balanced`: if all fixed multiples of `a` are balanced, the number of singular values below `a_n`,
  divided by `n a_n^(4/3)`, converges to `3√3/(4π) c^(-1/3)`.

The admissible sequences are collected in `Width`: they vanish and their mass `n a_n^(4/3)` diverges. The power
`n^(-3/4)` (`edgeWidth`) is the critical case. -/

noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace SparseEdge

/-! ### Powers of the size -/

namespace SingularValues

/-- The polynomial width `n^(-β)`. -/
def polyWidth (β : ℝ) (n : ℕ) := (n:ℝ)^(-β)

/-- A power width is nonnegative. -/
lemma polyWidth_nonneg (β : ℝ) (n : ℕ) : 0 ≤ polyWidth β n := rpow_nonneg (Nat.cast_nonneg n) _

end SingularValues

open SingularValues

namespace Green.Micro
variable {α β t : ℝ}

/-- The critical width `n^(-3/4)`. -/
def edgeWidth := polyWidth (3/4)

/-- A sequence of vanishing widths with diverging mass `n a_n^(4/3)`. -/
structure Width (a : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ a n
  pos : ∀ᶠ n in atTop, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  mass : Tendsto (fun n : ℕ => (n : ℝ)*a n ^ (4/3:ℝ)) atTop atTop

/-- A power width is positive for all positive sizes. -/
lemma ppos (β : ℝ) : ∀ᶠ n in atTop, 0 < polyWidth β n :=
  (eventually_gt_atTop (0:ℕ)).mono fun _ hn => rpow_pos_of_pos (by exact_mod_cast hn) _

/-- A power width with positive exponent vanishes. -/
lemma plim (hb : 0 < β) : Tendsto (polyWidth β) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop

/-- Powers with different exponents differ by more than any constant. -/
lemma poly_gap (h : α < β) (t : ℝ) : ∀ᶠ n in atTop, t*polyWidth β n ≤ polyWidth α n := by
  have lim := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop t), eventually_gt_atTop (0:ℕ)] with n hn hp
  have np : 0 < (n:ℝ) := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_right hn (rpow_pos_of_pos np (-β)).le).trans_eq ?_
  simp only [Function.comp_apply, polyWidth, ← rpow_add np]
  ring_nf

/-- The powers above the critical exponent `3/4` are admissible widths. -/
lemma width_poly (hb : 0 < β) (hu : β < 3/4) : Width (polyWidth β) := by
  refine ⟨polyWidth_nonneg β, ppos β, plim hb, ((tendsto_rpow_atTop (show 0 < 1+-β*(4/3) by linarith)).comp
    tendsto_natCast_atTop_atTop).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, polyWidth, rpow_add np, rpow_one, rpow_mul np.le]

/-- A positive multiple of an admissible width is admissible. -/
lemma Width.const {a : ℕ → ℝ} (ha : Width a) (ht : 0 < t) : Width fun n => t*a n := by
  refine ⟨fun n => mul_nonneg ht.le (ha.nonneg n), ha.pos.mono fun _ => mul_pos ht,
    by simpa using ha.lim.const_mul t, ?_⟩
  refine (ha.mass.const_mul_atTop (rpow_pos_of_pos ht (4/3:ℝ))).congr fun n => ?_
  rw [mul_rpow ht.le (ha.nonneg n)]
  ring

end Green.Micro

/-! ### The discrepancy -/

namespace SingularValues

/-- The coefficient `1/(1-1/d)` of the cubic equation. -/
def coeff (d : ℝ) := 1/(1-1/d)

lemma one_le_coeff {d : ℝ} (hd : 1 < d) : 1 ≤ coeff d :=
  one_le_one_div (sub_pos.2 ((div_lt_one (one_pos.trans hd)).2 hd))
    (sub_le_self _ (one_div_nonneg.2 (one_pos.trans hd).le))

lemma coeff_mul {d : ℝ} (hd : 1 < d) : coeff d*(1-1/d) = 1 :=
  div_mul_cancel₀ _ (sub_pos.2 ((div_lt_one (one_pos.trans hd)).2 hd)).ne'

/-- The error `η - c b³` of the cubic equation, divided by the sum of its two natural scales. -/
def discrepancy (c η b : ℝ) := (η-c*b^3)/(η+b^3)

/-- The discrepancy is Lipschitz on the scale `r = η^(1/3)`. -/
lemma discrepancy_sub {c r x y : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |discrepancy c (r^3) x-discrepancy c (r^3) y| ≤ 3*(1+c)/r*|x-y| := by
  have pos {x : ℝ} (hx : 0 ≤ x) : 0 < r^3+x^3 := by positivity
  have cube {x : ℝ} (hx : 0 ≤ x) : r*x^2 ≤ r^3+x^3 := by
    nlinarith [mul_nonneg (add_nonneg hr.le hx) (sq_nonneg (r-x)), pow_pos hr 3]
  have e : discrepancy c (r^3) x-discrepancy c (r^3) y =
      (1+c)*r^3*((y-x)*(x^2+x*y+y^2))/((r^3+x^3)*(r^3+y^3)) := by
    have := pos hx; have := pos hy
    unfold discrepancy
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos (pos hx) (pos hy)), div_le_iff₀ (mul_pos (pos hx) (pos hy)), abs_mul,
    abs_mul (y-x), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ x^2+x*y+y^2), abs_sub_comm]
  have k : r^4*(x^2+x*y+y^2) ≤ 3*((r^3+x^3)*(r^3+y^3)) := by
    have low {x : ℝ} (hx : 0 ≤ x) : r^3 ≤ r^3+x^3 := le_add_of_nonneg_right (by positivity)
    have a := mul_le_mul (cube hx) (low hy) (by positivity) (pos hx).le
    have b := mul_le_mul (low hx) (cube hy) (by positivity) (pos hx).le
    linarith [mul_nonneg (pow_nonneg hr.le 4) (sq_nonneg (x-y))]
  have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (1+c)/r*|x-y|)
  calc _ = (1+c)/r*|x-y| * (r^4*(x^2+x*y+y^2)) := by field_simp
    _ ≤ _ := this.trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℝ≥0} (M : BernoulliModel P d) (z : ℂ) {a : ℕ → ℝ} {t : ℝ}

/-- The discrepancy of the sample at the width `η`. -/
def sampleDiscrepancy (η : ℝ) (n : ℕ) (ω : Ω) :=
  discrepancy (coeff d) η (η+resolventMean (M.singular z) η n ω)

/-- The cubic equation holds asymptotically at the widths `a`, in probability. -/
def BalancedWidth (a : ℕ → ℝ) : Prop :=
  TendstoInMeasure P (fun n => sampleDiscrepancy M z (a n) n) atTop fun _ => 0

omit [IsProbabilityMeasure P] in
/-- Convergence in measure passes to a sequence that is close whenever the first one is close to its limit. -/
lemma tendstoInMeasure_of_close {X Y : ℕ → Ω → ℝ} {c c' : ℝ} (h : TendstoInMeasure P X atTop fun _ => c)
    (hY : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ ω, |X n ω-c| < δ → |Y n ω-c'| < ε) :
    TendstoInMeasure P Y atTop fun _ => c' := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, l⟩ := hY ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ) (.of_forall fun _ => bot_le) ?_
  filter_upwards [l] with n hn
  exact measure_mono fun ω hω => not_lt.mp fun k => absurd (hn ω k) (not_lt.mpr hω)

/-- If the variance of the trace is small, it is enough to know the discrepancy of the mean. -/
theorem balanced_of_mean (hd : 1 < (d:ℝ)) (pos : ∀ᶠ n in atTop, 0 < a n)
    (mass : Tendsto (fun n : ℕ => (n:ℝ)*a n^(8/3:ℝ)) atTop atTop)
    (h : Tendsto (fun n => discrepancy (coeff d) (a n)
      (a n+∫ ω, resolventMean (M.singular z) (a n) n ω ∂P)) atTop (𝓝 0)) : BalancedWidth M z a := by
  have v : TendstoInMeasure P (fun n ω => scaledAt M z a 1 n ω-∫ ω, scaledAt M z a 1 n ω ∂P) atTop
      fun _ => 0 := by
    have L (n) := memLp_scaledAt M z a 1 n
    refine of_variance_limit (.of_forall fun n => (L n).sub (memLp_const _))
      (tendsto_const_nhds.congr fun n => ?_) ?_
    · rw [integral_sub ((L n).integrable (by norm_num)) (integrable_const _)]
      simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mass.const_div_atTop 1)
        (.of_forall fun _ => variance_nonneg _ _) ?_
      filter_upwards [pos] with n hn
      rw [variance_sub_const (L n).aestronglyMeasurable]
      simpa using variance_scaledAt M z one_pos hn
  refine tendstoInMeasure_of_close v fun ε hε => ?_
  have c0 : 0 < coeff (d:ℝ) := zero_lt_one.trans_le (one_le_coeff hd)
  refine ⟨ε/2/(3*(1+coeff d)), by positivity, ?_⟩
  filter_upwards [pos, Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with n hn m ω k
  have rp : 0 < a n^(1/3:ℝ) := rpow_pos_of_pos hn _
  have e : (a n^(1/3:ℝ))^3 = a n := by rw [← rpow_mul_natCast hn.le]; norm_num
  have m0 (ω) := resolventMean_nonneg (M.singular z) hn.le n ω
  have l := discrepancy_sub (x := a n+resolventMean (M.singular z) (a n) n ω)
    (y := a n+∫ ω, resolventMean (M.singular z) (a n) n ω ∂P) c0.le rp (add_nonneg hn.le (m0 ω))
    (add_nonneg hn.le (integral_nonneg m0))
  rw [e, add_sub_add_left_eq_sub] at l
  simp only [scaledAt, one_mul, integral_const_mul, ← mul_sub, sub_zero, abs_mul] at k
  rw [rpow_neg hn.le, abs_inv, abs_of_pos rp, lt_div_iff₀ (by positivity)] at k
  rw [Real.dist_eq, sub_zero] at m
  rw [sub_zero, sampleDiscrepancy]
  have : 3*(1+coeff d)/a n^(1/3:ℝ)*|resolventMean (M.singular z) (a n) n ω-
      ∫ ω, resolventMean (M.singular z) (a n) n ω ∂P| < ε/2 := by
    refine lt_of_eq_of_lt ?_ k
    ring
  linarith [abs_sub_abs_le_abs_sub (discrepancy (coeff d) (a n)
    (a n+resolventMean (M.singular z) (a n) n ω)) (discrepancy (coeff d) (a n)
    (a n+∫ ω, resolventMean (M.singular z) (a n) n ω ∂P))]

omit [IsProbabilityMeasure P] in
/-- The cubic equation determines the rescaled trace. -/
lemma scaled_of_balanced (hd : 1 < (d:ℝ)) (ht : 0 < t) (lim : Tendsto a atTop (𝓝 0))
    (pos : ∀ᶠ n in atTop, 0 < a n) (h : BalancedWidth M z fun n => t*a n) :
    TendstoInMeasure P (scaledAt M z a t) atTop fun _ => (1/(1-1/(d:ℝ)))^(-(1/3):ℝ)*t^(1/3:ℝ) := by
  have c0 : 0 < coeff (d:ℝ) := zero_lt_one.trans_le (one_le_coeff hd)
  change TendstoInMeasure P _ atTop fun _ => coeff (d:ℝ)^(-(1/3):ℝ)*t^(1/3:ℝ)
  set c := coeff (d:ℝ)
  let φ (p : ℝ × ℝ) := ((1-p.1)/(c+p.1)*t)^(1/3:ℝ)-t*p.2
  have cont : ContinuousAt φ (0, 0) := by
    have : c+(0:ℝ) ≠ 0 := by simpa using c0.ne'
    have : ContinuousAt (fun p : ℝ × ℝ => (1-p.1)/(c+p.1)*t) (0, 0) := by fun_prop (disch := assumption)
    exact (this.rpow_const (Or.inr (by norm_num))).sub (by fun_prop)
  have val : φ (0, 0) = c^(-(1/3):ℝ)*t^(1/3:ℝ) := by
    simp only [φ, sub_zero, add_zero, mul_zero]
    rw [mul_rpow (by positivity) ht.le, one_div c, inv_rpow c0.le, ← rpow_neg c0.le]
  refine tendstoInMeasure_of_close h fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.mp cont ε hε
  refine ⟨δ, hδ, ?_⟩
  have small := lim.rpow_const (p := (2/3:ℝ)) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at small
  filter_upwards [pos, Metric.tendsto_nhds.mp small δ hδ] with n hn s ω k
  have e : scaledAt M z a t n ω = φ (sampleDiscrepancy M z (t*a n) n ω, a n^(2/3:ℝ)) := by
    have tp := mul_pos ht hn
    have m0 := resolventMean_nonneg (M.singular z) tp.le n ω
    simp only [φ, sampleDiscrepancy, discrepancy, scaledAt]
    generalize resolventMean (M.singular z) (t*a n) n ω = m at *
    have b0 : 0 < t*a n+m := by linarith
    have q : (1-(t*a n-c*(t*a n+m)^3)/(t*a n+(t*a n+m)^3))/(c+(t*a n-c*(t*a n+m)^3)/(t*a n+(t*a n+m)^3))*t =
        (t*a n+m)^3/a n := by
      have : 0 < t*a n+(t*a n+m)^3 := by positivity
      have : c+(t*a n-c*(t*a n+m)^3)/(t*a n+(t*a n+m)^3) = (1+c)*(t*a n)/(t*a n+(t*a n+m)^3) := by
        field_simp; ring
      rw [this]
      field_simp
      ring
    rw [show coeff (d:ℝ) = c from rfl, q, div_rpow (by positivity) hn.le,
      show ((t*a n+m)^3)^(1/3:ℝ) = t*a n+m by
        simpa [one_div] using pow_rpow_inv_natCast b0.le (by decide : 3 ≠ 0),
      rpow_neg hn.le, show a n^(2/3:ℝ) = a n/a n^(1/3:ℝ) by
        rw [show (2/3:ℝ) = 1-1/3 by norm_num, rpow_sub hn, rpow_one]]
    ring
  rw [e, ← val, ← Real.dist_eq]
  exact near (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa [Real.dist_eq] using k, s⟩)

/-- The normalized count at the width `a`, if the cubic equation holds at all multiples of `a`. -/
theorem count_of_balanced (hd : 1 < (d:ℝ)) (nn : ∀ n, 0 ≤ a n) (pos : ∀ᶠ n in atTop, 0 < a n)
    (lim : Tendsto a atTop (𝓝 0)) (h : ∀ t > 0, BalancedWidth M z fun n => t*a n) :
    TendstoInMeasure P (fun n ω => 1/(n*a n^(4/3:ℝ))*∑ j, if M.singular z n ω j ≤ a n then (1 : ℝ) else 0)
      atTop fun _ => 3*√3/(4*π)*(1/(1-1/(d:ℝ)))^(-(1/3):ℝ) :=
  count_of_scaledAt M z hd nn pos fun _ ht =>
    scaled_of_balanced M z hd (testScales_pos ht) lim pos (h _ (testScales_pos ht))

end SingularValues
end SparseEdge
