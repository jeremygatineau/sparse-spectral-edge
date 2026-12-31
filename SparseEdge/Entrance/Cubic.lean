module

public import SparseEdge.Tools.Mean
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The cubic equation for one trace

Write r = 1+V/T for a normalized trace and b = ck. The refined identity tests the cubic
T-(T+o)r-br³. For r ≤ 4 it is -(V+o+b) up to a multiple of |V|/T (`cubic_error_bound`). The error is
controlled by the first moment of V, which follows from the identity itself, tested with a smooth
sign of V (`first_moment`). -/
open MeasureTheory Set
noncomputable section
namespace SparseEdge.MicroLaw.Drift

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

/-- The normalized trace r = 1+V/T. -/
def ratio (T V : ℝ) := 1+V/T
/-- The cubic T-(T+o)r-br³ at r = 1+V/T. -/
def cubic (T o b V : ℝ) := T-(T+o)*ratio T V-b*(ratio T V)^3

lemma cubic_exact {T : ℝ} (ht : 0 < T) (o b V : ℝ) :
    cubic T o b V + (V+o+b) = -(o+b*((ratio T V)^2+ratio T V+1))*(V/T) := by
  unfold cubic ratio
  field_simp
  ring

lemma cubic_error_bound {T V : ℝ} (ht : 0 < T) (o b : ℝ) (hr : |ratio T V| ≤ 4) :
    |cubic T o b V+(V+o+b)| ≤ (|o|+21*|b|)*(|V|/T) := by
  rw [cubic_exact ht, abs_mul, abs_neg, abs_div, abs_of_pos ht]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
  rw [abs_mul, mul_comm 21]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2, sq_nonneg (ratio T V)]

/-- A smooth sign. -/
def signTest (x : ℝ) := x/√(1+x^2)

lemma sign_bounds (x : ℝ) : |signTest x| ≤ 1 ∧ |x| ≤ 1+x*signTest x := by
  have a := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
  have p : 1 ≤ √(1+x^2) := by nlinarith [Real.sqrt_nonneg (1+x^2)]
  have q : |x| ≤ √(1+x^2) := by nlinarith [sq_abs x]
  constructor
  · rw [signTest, abs_div, abs_of_pos (by positivity : 0 < √(1+x^2)), div_le_one (by positivity)]
    exact q
  · rw [signTest, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg (1+x^2))]

/-- The crude covariance contribution for this single bounded test may grow with n. -/
lemma first_moment {χ V : Ω → ℝ} {T o b D : ℝ}
    (hχ : ∀ w, χ w ∈ Icc (0:ℝ) 1) (box : ∀ w, χ w ≠ 0 → |ratio T (V w)| ≤ 4)
    (ht : 0 < T)
    (test : |∫ w, χ w*signTest (V w)*cubic T o b (V w) ∂P| ≤ D) :
    (∫ w, χ w*|V w| ∂P) ≤ 1+4*|o|+64*|b|+D := by
  have h : (∫ w, χ w*|V w| ∂P) ≤
      ∫ w, (1+4*|o|+64*|b|)-χ w*signTest (V w)*cubic T o b (V w) ∂P := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun w => ?_
    by_cases z : χ w = 0
    · simp only [z, zero_mul, sub_zero]; positivity
    have r := box w z
    have e : cubic T o b (V w) = -V w-(o*ratio T (V w)+b*ratio T (V w)^3) := by
      unfold cubic ratio; field_simp; ring
    have d := abs_add_le (o*ratio T (V w)) (b*ratio T (V w)^3)
    rw [abs_mul, abs_mul, abs_pow] at d
    have l : |signTest (V w)*(o*ratio T (V w)+b*ratio T (V w)^3)| ≤ 4*|o|+64*|b| := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (sign_bounds _).1 (abs_nonneg _)).trans ?_
      rw [one_mul]
      refine d.trans ?_
      rw [mul_comm 4, mul_comm 64, show (64:ℝ) = 4^3 by norm_num]
      gcongr
    rw [e]
    have a := (abs_le.mp l).1
    have p : |V w|+signTest (V w)*(-V w-(o*ratio T (V w)+b*ratio T (V w)^3)) ≤ 1+4*|o|+64*|b| := by
      linarith [(sign_bounds (V w)).2]
    linarith [mul_le_mul_of_nonneg_left p (hχ w).1,
      mul_le_of_le_one_left (by positivity : 0 ≤ 1+4*|o|+64*|b|) (hχ w).2]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul] at h
  linarith [(abs_le.mp test).1]

/-- Replacing the cubic by -(V+o+b), and r = 1+V/T by 1 in the score term, costs the first moment
divided by T. -/
lemma cubic_error {χ V : Ω → ℝ} {f : Ω → ℂ} {T : ℝ} (o b : ℝ) (r : ℂ) (ht : 0 < T) (hf : ∀ w, ‖f w‖ = χ w)
    (box : ∀ w, χ w ≠ 0 → |ratio T (V w)| ≤ 4) :
    ‖∫ w, (cubic T o b (V w)+(V w+o+b) : ℝ)*f w ∂P+r*∫ w, (V w/T : ℝ)*f w ∂P‖ ≤
      (|o|+21*|b|+‖r‖)/T*∫ w, χ w*|V w| ∂P := by
  rw [← integral_const_mul, ← FiniteMean.add, ← integral_const_mul]
  refine FiniteMean.norm_le fun w => ?_
  rw [← mul_assoc, ← add_mul, norm_mul, hf]
  rcases eq_or_ne (χ w) 0 with z | z
  · simp [z]
  have c := cubic_error_bound ht o b (box w z)
  calc _ ≤ ((|o|+21*|b|)*(|V w|/T)+‖r‖*(|V w|/T))*χ w := by
        refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          ((norm_nonneg _).trans_eq (hf w))
        · rwa [Complex.norm_real]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht]
    _ = _ := by ring

end SparseEdge.MicroLaw.Drift
