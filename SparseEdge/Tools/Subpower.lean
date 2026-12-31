module

public import Mathlib.Probability.Independence.Integration
public import SparseEdge.Tools.Positivity

@[expose] public section


/-! # Subpolynomial factors

A function f of the matrix size is subpolynomial (`Subpower`) if f(n) = o(n^b) for every b > 0. These
functions are closed under sums, products and powers, and the logarithm is one of them. The losses in the
diagonal bounds are of this type.

The exploration runs to depth k = ⌊√(log n)⌋ (`depth`). This depth is short enough that B^k is
subpolynomial for every B (`sp_pow_depth`), and long enough that ρ^k beats every power of the logarithm
for ρ < 1 (`depth_absorb`). -/
noncomputable section
namespace SparseEdge.Green.Micro
open Filter Topology Real

/-- The function is o(n^b) for every b > 0. -/
def Subpower (f : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → Tendsto (fun n => f n / (n:ℝ)^b) atTop (𝓝 0)

variable {f g : ℕ → ℝ}

lemma sp_const (c : ℝ) : Subpower (fun _ => c) := fun _ hb =>
  ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).const_div_atTop c

lemma Subpower.add (h : Subpower f) (k : Subpower g) : Subpower (fun n => f n + g n) := by
  intro b hb
  simpa only [add_div, add_zero] using (h b hb).add (k b hb)

lemma Subpower.mul (h : Subpower f) (k : Subpower g) : Subpower (fun n => f n * g n) := by
  intro b hb
  have l := (h (b/2) (by positivity)).mul (k (b/2) (by positivity))
  rw [zero_mul] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← mul_div_mul_comm, ← rpow_add (by positivity : 0 < (n:ℝ)), add_halves]

lemma Subpower.pow (h : Subpower f) (i : ℕ) : Subpower (fun n => f n ^ i) := by
  induction i with
  | zero => simpa using sp_const 1
  | succ i ih => simpa only [pow_succ] using ih.mul h

lemma Subpower.bound (h : Subpower f) (l : ∀ᶠ n in atTop, 0 ≤ g n ∧ g n ≤ f n) : Subpower g := by
  intro b hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h b hb) ?_ ?_
  · filter_upwards [l] with n hn using div_nonneg hn.1 (by positivity)
  · filter_upwards [l] with n hn using div_le_div_of_nonneg_right hn.2 (by positivity)

lemma sp_log : Subpower (fun n => log n) := fun _ hb =>
  (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- The logarithm rounded up. -/
def steps (n : ℕ) := ⌈log n⌉₊

lemma sp_steps : Subpower (fun n => (steps n : ℝ)) := by
  apply (sp_log.add (sp_const 1)).bound
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact ⟨by positivity, (Nat.ceil_lt_add_one (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ)))).le⟩

/-- The depth of the exploration, the integer part of √(log n). -/
def depth (n : ℕ) := ⌊√(log n)⌋₊

private lemma root_log : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- An exponential in the depth is subpolynomial. -/
lemma sp_pow_depth {B : ℝ} (hB : 1 ≤ B) : Subpower (fun n => B^depth n) := by
  have h : Subpower fun n => exp (log B*√(log n)) := by
    intro b hb
    have e := tendsto_exp_atBot.comp (root_log.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ (log B)
      (tendsto_neg_atTop_atBot.comp (root_log.const_mul_atTop hb))))
    refine e.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [rpow_def_of_pos (by linarith), ← exp_sub]
    congr 1
    linear_combination -b*mul_self_sqrt (log_nonneg n1)
  refine h.bound (.of_forall fun n => ⟨by positivity, ?_⟩)
  rw [← rpow_natCast, rpow_def_of_pos (by linarith)]
  gcongr
  · exact log_nonneg hB
  · exact Nat.floor_le (sqrt_nonneg _)

/-- A geometric factor at this depth beats the logarithm. -/
lemma depth_absorb {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (a b : ℝ) :
    Tendsto (fun n => ρ^(depth n+1)*(a+b*log n)) atTop (𝓝 0) := by
  have pos : 0 < -log ρ := neg_pos.mpr (log_neg h0 h1)
  have l (i : ℕ) := (isLittleO_pow_exp_pos_mul_atTop (k := i) pos).tendsto_div_nhds_zero.comp root_log
  have h := ((l 0).const_mul |a|).add ((l 2).const_mul |b|)
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have L : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have p : ρ^(depth n+1) ≤ (exp (-log ρ*√(log n)))⁻¹ := by
    rw [← exp_neg, neg_mul, neg_neg, ← rpow_def_of_pos h0, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge h0 h1.le (by push_cast; exact (Nat.lt_floor_add_one _).le)
  simp only [Function.comp_apply, pow_zero, sq_sqrt L, div_eq_mul_inv]
  rw [norm_mul, norm_of_nonneg (by positivity)]
  refine (mul_le_mul p (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [norm_mul, norm_of_nonneg L, Real.norm_eq_abs, Real.norm_eq_abs]
  ring

end SparseEdge.Green.Micro
