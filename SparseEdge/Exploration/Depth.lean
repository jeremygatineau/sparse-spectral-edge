module

public import SparseEdge.Tools.Subpower

@[expose] public section


/-! # Loss at the exploration depth

A fixed polynomial in log N and fixed bases raised to the exploration depth
is bounded by exp(C √(log N)). The closure rules keep the constant implicit. -/
open Real Filter
namespace SparseEdge.Green.Micro

/-- Growth at most exponential in the square root of the logarithm. -/
def DepthBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f n| ≤ exp (C*√(log n))

namespace DepthBound
variable {f g : ℕ → ℝ}

private lemma large : ∀ᶠ n : ℕ in atTop, 1 ≤ √(log n) :=
  (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1

lemma const (c : ℝ) : DepthBound (fun _ => c) := by
  refine ⟨|c|, ?_⟩
  filter_upwards [large] with n hn
  exact (le_mul_of_one_le_right (abs_nonneg c) hn).trans (le_trans (by linarith) (add_one_le_exp _))

lemma add (a : DepthBound f) (b : DepthBound g) : DepthBound (fun n => f n + g n) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,k⟩ := b
  refine ⟨max A B+1, ?_⟩
  filter_upwards [large,h,k] with n hn ha hb
  rw [add_mul, one_mul, exp_add]
  have u : 2 ≤ exp (√(log n)) := by linarith [add_one_le_exp (√(log n))]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left u (exp_pos _).le)
  rw [mul_two]
  gcongr <;> simp

lemma mul (a : DepthBound f) (b : DepthBound g) : DepthBound (fun n => f n * g n) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,k⟩ := b
  refine ⟨A+B, ?_⟩
  filter_upwards [h,k] with n ha hb
  rw [abs_mul, add_mul, exp_add]
  exact mul_le_mul ha hb (abs_nonneg _) (exp_pos _).le

lemma sq (a : DepthBound f) : DepthBound (fun n => f n ^ 2) := by simpa [pow_two] using a.mul a

lemma logarithm : DepthBound (fun n => log n) := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [abs_of_nonneg h, two_mul, exp_add, ← pow_two]
  exact (sq_sqrt h).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _)
    (by linarith [add_one_le_exp (√(log n))]) 2)

lemma geometric {B : ℝ} (hB : 1 ≤ B) : DepthBound (fun n => B^depth n) := by
  refine ⟨log B, .of_forall fun n => ?_⟩
  change |B^depth n| ≤ _
  rw [abs_of_nonneg (by positivity), ← rpow_natCast, rpow_def_of_pos (by linarith)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le (sqrt_nonneg _)) (log_nonneg hB))

end DepthBound
end SparseEdge.Green.Micro
