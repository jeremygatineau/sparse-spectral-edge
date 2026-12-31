module

public import SparseEdge.TraceLaw.Test

@[expose] public section


/-! # Test functions for a large trace

The tests of the trace law detect a trace away from the root. For the tail of the trace the tests must vanish below a
threshold instead: `rise r t` is zero for `t ≤ r/2` and at least `1/36` for `t ≥ r`. Then `bump = rise · weight` has the
size `(t+r)⁻²`, and `press = bump / (t+r)` has the size `(t+r)⁻³`. Both vanish for `t ≥ 2T`. -/
noncomputable section
namespace SparseEdge.Nearby.Tail
open TraceLaw

/-- A smooth step which vanishes for `t ≤ r/2` and is at least `1/36` for `t ≥ r`. -/
def rise (r t : ℝ) : ℝ := max (2/3-r/(t+r)) 0^2

/-- The test of the second moment, of size `(t+r)⁻²`. -/
def bump (T r t : ℝ) : ℝ := rise r t*weight T r t

/-- The test of a large trace, of size `(t+r)⁻³`. -/
def press (T r t : ℝ) : ℝ := bump T r t*(1/(t+r))

variable {T r t : ℝ}

lemma rise_nonneg : 0 ≤ rise r t := sq_nonneg _

lemma bump_nonneg : 0 ≤ bump T r t := mul_nonneg rise_nonneg weight_nonneg

lemma press_nonneg (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ press T r t := mul_nonneg bump_nonneg (by positivity)

lemma rise_le (hr : 0 < r) (ht : 0 ≤ t) : rise r t ≤ 1 := by
  have : 0 ≤ r/(t+r) := by positivity
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

lemma rise_zero (hr : 0 < r) (t0 : 0 ≤ t) (ht : t ≤ r/2) : rise r t = 0 := by
  have : 2/3 ≤ r/(t+r) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [rise,max_eq_right (by linarith)]; norm_num

lemma le_rise (hr : 0 < r) (ht : r ≤ t) : 1/36 ≤ rise r t := by
  have : r/(t+r) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc (1/36:ℝ) = (1/6)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith)) 2

lemma rise_jet (hr : 0 < r) (ht : 0 ≤ t) : Jet 43 (t+r) (rise r) t := by
  have s0 : 0 < t+r := by linarith
  have e : rise r = fun t => max (-r*(1/(t+r))+2/3) 0^2 := by funext t; unfold rise; ring_nf
  rw [e]
  refine ((Jet.recip hr ht).affine (-r) (2/3)).square.mono ?_ s0 le_rfl
  have : r*(2/(t+r)) ≤ 2 := by rw [mul_div_assoc',div_le_iff₀ s0]; nlinarith
  have t0 : 0 ≤ r*(2/(t+r)) := by positivity
  rw [abs_neg,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
  nlinarith

lemma bump_jet (hr : 0 < r) (hT : r ≤ T) (ht : 0 ≤ t) : Jet (2*10^6/(t+r)^2) (t+r) (bump T r) t := by
  have s0 : 0 < t+r := by linarith
  refine ((rise_jet hr ht).mul (weight_jet hr hT ht)).mono ?_ s0 le_rfl
  rw [show 6*(43*(4752/(t+r)^2)) = 1226016/(t+r)^2 by ring]
  gcongr; norm_num

lemma press_jet (hr : 0 < r) (hT : r ≤ T) (ht : 0 ≤ t) : Jet (10^8/(t+r)^3) (t+r) (press T r) t := by
  have s0 : 0 < t+r := by linarith
  refine ((bump_jet hr hT ht).mul (Jet.recip hr ht)).mono ?_ s0 le_rfl
  rw [show 6*(2*10^6/(t+r)^2*(2/(t+r))) = 24*10^6/(t+r)^3 by field_simp; norm_num]
  gcongr; norm_num

/-- The size of `bump`, with the constant one. -/
lemma bump_le (hT : 0 < T) (hr : 0 < r) (ht : 0 ≤ t) : bump T r t ≤ 1/(t+r)^2 := by
  calc _ ≤ 1*(1*(1/(t+r)*(1/(t+r)))) := by
        unfold bump weight; have := cut_nonneg (T := T) (t := t); gcongr; exacts [rise_le hr ht,cut_le hT ht]
    _ = _ := by field_simp

lemma le_bump (hr : 0 < r) (rt : r ≤ t) (tT : t ≤ T) : 1/1296*(1/(t+r)^2) ≤ bump T r t := by
  have t0 : 0 < t := hr.trans_le rt
  calc _ = 1/36*(1/36*(1/(t+r)*(1/(t+r)))) := by field_simp; norm_num
    _ ≤ _ := by unfold bump weight; gcongr; exacts [rise_nonneg,le_rise hr rt,le_cut (t0.trans_le tT) t0.le tT]

lemma bump_low (hr : 0 < r) (t0 : 0 ≤ t) (ht : t ≤ r/2) : bump T r t = 0 ∧ press T r t = 0 := by
  simp [press,bump,rise_zero hr t0 ht]

lemma bump_high (hT : 0 < T) (ht : 2*T ≤ t) : bump T r t = 0 ∧ press T r t = 0 := by
  simp [press,bump,(test_zero (δ := 0) hT ht).1]

end SparseEdge.Nearby.Tail
