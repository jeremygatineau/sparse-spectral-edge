module

public import SparseEdge.Coarse.Slope
public import SparseEdge.Coarse.Widths
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The coarse widths

At widths `a` with `a^24 ≥ 1/n` the estimates of the coarse local law already give the cubic equation. At a unit shift the radial
derivative `j` of the logarithmic potential (`expectedSlope`) drops out of `Response`, and what remains is
`b² = (1-1/d) a/b` with an error of order `b²`, where `b = sizeMean` is small. This bounds the discrepancy of the mean
(`coarse_discrepancy`). The variance bound for the trace then shows that all these widths are balanced
(`coarse_balanced`). This starts the chain of widths of the trace law and also yields the logarithmic count. -/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped NNReal
namespace SparseEdge.Green.Micro
open SingularValues

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ≥0}
  (M : BernoulliModel P d)

private lemma coarse_residual {K η b j : ℝ} (hd : 1 < (d:ℝ)) (kp : 1 ≤ K) (resp : Response (1/(d:ℝ)) K 1 η b j)
    (bl : b ≤ 1) : |discrepancy (coeff d) η b| ≤ coeff d*K*b := by
  have bp := resp.pos.trans_le resp.lower
  have ep := resp.pos
  have cd := zero_lt_one.trans_le (one_le_coeff hd)
  have l := resp.cubic bl
  simp only [one_pow, div_one, sub_self, zero_add, one_mul] at l
  have e : η-coeff d*b^3 = -(coeff d*b)*(b^2-(1-1/(d:ℝ))*(η/b)) := by
    have inv := coeff_mul hd
    field_simp at inv ⊢
    linear_combination -η*inv
  rw [discrepancy, e, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos cd bp),
    abs_of_pos (by positivity : 0 < η+b^3), div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left l (mul_pos cd bp).le, (by positivity : 0 ≤ coeff d*K*b*η)]

/-- **The cubic equation for the mean at the coarse widths**, uniformly in the width and in the unit shift. -/
theorem coarse_discrepancy (hd : 1 < (d:ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z : ℂ, ‖z‖ = 1 → ∀ a : ℝ, 0 < a → a ≤ δ → 1/(n:ℝ) ≤ a^24 →
      |discrepancy (coeff d) a (sizeMean M z n a)| ≤ ε := by
  obtain ⟨e, C, ep, _, cp', four⟩ := Coarse.fourth_uniform M hd
  let K := 100*(1000*(1+C+perturb d))
  have kp : 1 ≤ K := by unfold K; linarith [show 0 ≤ perturb d by unfold perturb; positivity]
  have c0 := zero_lt_one.trans_le (one_le_coeff hd)
  have S0 : 0 ≤ slopeSize K := by unfold slopeSize; positivity
  -- a small cube root `t` of the largest width
  have l : Tendsto (fun t => slopeSize K*t) (𝓝[>] 0) (𝓝 0) := by
    have l := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_mul (slopeSize K)
    rwa [mul_zero] at l
  have r := l.sqrt.const_mul (coeff d*K)
  rw [sqrt_zero, mul_zero] at r
  obtain ⟨t, ⟨⟨t0, t1⟩, ls⟩, fine⟩ := (((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (1/2) from
    Ioo_mem_nhdsGT (by norm_num)).and (l.eventually_le_const zero_lt_one)).and (r.eventually_le_const hε)).exists
  refine ⟨t^3, by positivity, ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)]
    with n dn z hz a p at' hn
  have small : a ≤ 1/4 := at'.trans ((pow_le_pow_left₀ t0.le t1.le 3).trans (by norm_num))
  have co : Coarse d n a := ⟨hd, dn, p, by linarith, by simpa using hn⟩
  have resp := co.response M z 0 small cp'.le (by rw [hz]; norm_num) (by rw [hz]; norm_num)
    (four co z (by rw [hz]; linarith) 0)
  rw [hz, one_pow] at resp
  have b := resp.size kp t0 (by linarith) at' ls (by norm_num)
    (by rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num) t0.le)
  have bl : sizeMean M z (n+1) a ≤ 1 := by nlinarith [b.trans ls]
  exact ((coarse_residual hd kp resp bl).trans (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le b)
    (mul_nonneg c0.le (zero_le_one.trans kp)))).trans fine

/-- Widths above `n^(-1/24)` are balanced. -/
theorem coarse_balanced {a : ℕ → ℝ} {z : ℂ} (hd : 1 < (d:ℝ)) (hz : ‖z‖ = 1) (lim : Tendsto a atTop (𝓝 0))
    (low : ∀ᶠ n in atTop, polyWidth (1/24) n ≤ a n) : BalancedWidth M z a := by
  have pos : ∀ᶠ n in atTop, 0 < a n := by filter_upwards [low, ppos (1/24)] with n h p using p.trans_le h
  have power : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ a n^24 := by
    filter_upwards [low] with n hn
    refine le_trans ?_ (pow_le_pow_left₀ (polyWidth_nonneg _ n) hn 24)
    unfold polyWidth
    rw [← rpow_mul_natCast n.cast_nonneg]
    norm_num [rpow_neg_one, one_div]
  have disc : Tendsto (fun n => discrepancy (coeff d) (a n) (sizeMean M z n (a n))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, δ0, h⟩ := coarse_discrepancy M hd (half_pos hε)
    filter_upwards [h, pos, lim.eventually_le_const δ0, power] with n h p le q
    rw [dist_zero_right]
    exact (h z hz _ p le q).trans_lt (half_lt_self hε)
  refine balanced_of_mean M z hd pos ?_ disc
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, pos⟩))
  filter_upwards [pos, power, eventually_gt_atTop 0, lim.eventually_le_const zero_lt_one] with n p q hn a1
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ np] at q
  have a3 : a n^3 ≤ a n^(8/3:ℝ) := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge p a1 (by norm_num)
  have a4 : a n^23 ≤ a n^3 := pow_le_pow_of_le_one p.le a1 (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a4.trans a3) np.le)
  rw [Function.comp_apply, inv_le_iff_one_le_mul₀ p]
  linarith

end SparseEdge.Green.Micro
