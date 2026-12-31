module

public import Mathlib.Probability.Independence.Integration
public import SparseEdge.Balance.Scales
public import SparseEdge.Tools.Positivity

@[expose] public section


/-! # The error budgets

Every scale is a power of x = `cap n` = n^(1/1024): the time is x⁶⁴ (`time_pow`), the noise scale is
n^(-3/4). The two errors of the refined identity are `fine` = x⁻¹⁶ and `crude` = x⁸, so that
T^(1/8)(fine+crude/T) → 0 (`rate`). -/
open Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.MicroLaw.Closing

/-- The error e of the refined identity. -/
def fine (n : ℕ) := (cap n ^ 16)⁻¹
/-- The crude logarithmic loss D. -/
def crude (n : ℕ) := cap n ^ 8

/-- The unit x tends to infinity. -/
lemma cap_large : Tendsto cap atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1024)).comp tendsto_natCast_atTop_atTop

lemma cap_one {n : ℕ} (hn : 0 < n) : 1 ≤ cap n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- The time is the 64th power of the unit. -/
lemma time_pow {n : ℕ} (hn : 0 < n) : time n = cap n ^ 64 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [time, cap, max_eq_right (Real.one_le_rpow h (by norm_num))]
  scale

/-- The time tends to infinity. -/
lemma time_large : Tendsto time atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop)

/-- The errors beat a power of the time: the product is x⁻⁸+x⁻⁴⁸. -/
lemma rate : Tendsto (fun n => time n ^ (1/8:ℝ)*(fine n+crude n/time n)) atTop (𝓝 0) := by
  have h := cap_large.inv_tendsto_atTop
  have u := (h.pow 8).add (h.pow 48)
  norm_num at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := zero_lt_one.trans_le (cap_one hn)
  have q : (cap n ^ 64) ^ (1/8:ℝ) = cap n ^ 8 := by scale
  rw [time_pow hn, q, fine, crude]
  field_simp

/-! ### Times with a free exponent -/

lemma power_one (θ : ℝ) (n : ℕ) : 1 ≤ power θ n := le_max_left _ _
lemma power_pos (θ : ℝ) (n : ℕ) : 0 < power θ n := zero_lt_one.trans_le (power_one θ n)

lemma power_eq {θ : ℝ} (θ0 : 0 ≤ θ) {n : ℕ} (hn : 0 < n) : power θ n = (n:ℝ)^θ :=
  max_eq_right (Real.one_le_rpow (by exact_mod_cast hn) θ0)

lemma power_large {θ : ℝ} (θ0 : 0 < θ) : Tendsto (power θ) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) ((tendsto_rpow_atTop θ0).comp tendsto_natCast_atTop_atTop)

lemma power_slow {θ : ℝ} (θ8 : θ ≤ 1/8) : ∀ᶠ n : ℕ in atTop, power θ n ≤ (n:ℝ)^(1/8:ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact max_le (Real.one_le_rpow h (by norm_num)) (Real.rpow_le_rpow_of_exponent_le h θ8)

/-- The width scale is positive. -/
lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  split_ifs with h
  · exact one_pos
  · have := Nat.pos_of_ne_zero h; positivity

lemma time_pos (n : ℕ) : 0 < time n := zero_lt_one.trans_le (le_max_left _ _)

/-- The trace scale grows at most like n^(1/8). -/
lemma slow : ∀ᶠ n : ℕ in atTop, time n ≤ (n:ℝ)^(1/8:ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact max_le (Real.one_le_rpow h (by norm_num)) (Real.rpow_le_rpow_of_exponent_le h (by norm_num))

/-- For n > 0 the width scale is n^(-3/4). -/
lemma scaling : ∀ᶠ n : ℕ in atTop, scale n = ((n:ℝ)^(-(1/4):ℝ))^3 := by
  filter_upwards [eventually_gt_atTop 0] with n hn using ite_eq_right hn.ne'

end SparseEdge.MicroLaw.Closing
