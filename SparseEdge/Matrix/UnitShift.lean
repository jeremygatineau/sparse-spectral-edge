module

public import SparseEdge.Tools.Subpower
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The radial projection to the unit circle

`unitDir z` is the point z/|z| of the circle. If |z|² = 1+O(n^{-1/2}) then its distance to z is eventually at most
n^{-1/4}, uniformly in the family (`radial_near`). Nothing is assumed about the convergence of the angle. -/
noncomputable section
open Filter Real
namespace SparseEdge.MicroLaw.Signed

/-- The point z/|z|, and 1 for z = 0. -/
def unitDir (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖:ℂ)⁻¹*z

/-- The point `unitDir z` lies on the circle. -/
lemma unit_dir (z : ℂ) : ‖unitDir z‖ = 1 := by
  by_cases h : z = 0
  · simp [unitDir, h]
  simp [unitDir, h]

/-- The projection moves z by ||z|-1|. -/
lemma radial_distance (z : ℂ) : ‖z-unitDir z‖ = |‖z‖-1| := by
  have eq : z-unitDir z = ((‖z‖:ℂ)-1)*unitDir z := by
    rw [sub_mul, one_mul]
    by_cases h : z = 0
    · simp [h]
    simp [unitDir, h]
  rw [eq, norm_mul, unit_dir, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

variable {Γ : Type*} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}

/-- The window w/√n is w times the square of the distance n^{-1/4}. -/
lemma offset_scale (w : ℝ) (n : ℕ) : w/√n = w*((n:ℝ)^(-(1/4):ℝ))^2 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show -(1/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg _), Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Points in a window of size n^{-1/2} around the circle have distance at most n^{-1/4} from their projection. -/
lemma radial_near (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n-unitDir (z i n)‖ ≤ (n:ℝ)^(-(1/4):ℝ) := by
  filter_upwards [rad, (Green.Micro.sp_const O (1/4) (by norm_num)).eventually_le_const zero_lt_one] with n hw hn i
  set s := (n:ℝ)^(-(1/4):ℝ) with hs
  have s0 : 0 ≤ s := by positivity
  calc _ ≤ |‖z i n‖-1| * (‖z i n‖+1) := by
        rw [radial_distance]; exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))
    _ = |o i n| * s^2 := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ ‖z i n‖+1), ← abs_mul,
          show (‖z i n‖-1)*(‖z i n‖+1) = ‖z i n‖^2-1 by ring, hw, add_sub_cancel_left, offset_scale, abs_mul,
          abs_of_nonneg (sq_nonneg ((n:ℝ)^(-(1/4):ℝ)))]
    _ ≤ O*s*s := by rw [sq, ← mul_assoc]; gcongr; exact ho i n
    _ ≤ s := mul_le_of_le_one_left s0 (by rwa [hs, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv])

end SparseEdge.MicroLaw.Signed
