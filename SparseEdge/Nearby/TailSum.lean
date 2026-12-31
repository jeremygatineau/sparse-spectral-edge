module

public import SparseEdge.Tools.Mean
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # From tail probabilities to second moments

If `P(Y ≥ x, V) ≤ q(x)` for the dyadic values `x = 2ᵏ y` and `Y ≤ 2ᵐ y` on `V`, then the mean of `Y²` over `Y > y` and `V`
is at most `∑ₖ 4 (2ᵏ y)² q(2ᵏ y)` (`dyadic`). For `q(x) = A/x³ + ε/x²` this is `8A/y + 4mε` (`second_moment`). -/
noncomputable section
open MeasureTheory Finset
namespace SparseEdge.Nearby.Tail

/-- A square is at most four times the sum of the squares of the dyadic values below it. -/
lemma sq_le_dyadic {y Y : ℝ} (hy : 0 < y) (yY : y ≤ Y) (m : ℕ) (top : Y ≤ 2^m*y) :
    Y^2 ≤ ∑ k ∈ range (m+1), if 2^k*y ≤ Y then 4*(2^k*y)^2 else 0 := by
  have pos (k : ℕ) : 0 ≤ if 2^k*y ≤ Y then 4*(2^k*y)^2 else 0 := by split <;> positivity
  induction m with
  | zero =>
    have : Y = y := le_antisymm (by simpa using top) yY
    subst this; simp; nlinarith
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : Y ≤ 2^m*y
    · linarith [ih h,pos (m+1)]
    · push Not at h
      have s : (if 2^m*y ≤ Y then 4*(2^m*y)^2 else 0) ≤ ∑ k ∈ range (m+1), if 2^k*y ≤ Y then 4*(2^k*y)^2 else 0 :=
        single_le_sum (fun k _ => pos k) (self_mem_range_succ m)
      rw [ite_eq_left h.le] at s
      have : Y^2 ≤ (2^(m+1)*y)^2 := by gcongr; linarith
      rw [show (2^(m+1)*y)^2 = 4*(2^m*y)^2 by ring] at this
      linarith [pos (m+1)]

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second moment above `y` in terms of dyadic tail probabilities. -/
lemma dyadic {Y : Ω → ℝ} {V : Set Ω} {q : ℝ → ℝ} {y : ℝ} (hy : 0 < y) (m : ℕ) (top : ∀ x ∈ V, Y x ≤ 2^m*y)
    (tail : ∀ k : ℕ, P.real {x | 2^k*y ≤ Y x ∧ x ∈ V} ≤ q (2^k*y)) :
    ∫ x in {x | y < Y x ∧ x ∈ V}, Y x^2 ∂P ≤ ∑ k ∈ range (m+1), 4*(2^k*y)^2*q (2^k*y) := by
  have fin {W : Set Ω} : MeasurableSet W := (Set.toFinite W).measurableSet
  rw [← integral_indicator fin]
  have point (x : Ω) : {x | y < Y x ∧ x ∈ V}.indicator (fun x => Y x^2) x ≤
      ∑ k ∈ range (m+1), 4*(2^k*y)^2*{x | 2^k*y ≤ Y x ∧ x ∈ V}.indicator 1 x := by
    refine Set.indicator_apply_le' (fun h => ?_) fun _ => sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    refine (sq_le_dyadic hy h.1.le m (top x h.2)).trans_eq (sum_congr rfl fun k _ => ?_)
    by_cases e : 2^k*y ≤ Y x <;> simp [e,h.2]
  integrate point
  refine sum_le_sum fun k _ => ?_
  rw [integral_indicator_one fin]
  gcongr
  exact tail k

/-- **The second moment from a cubic tail.** -/
theorem second_moment {Y : Ω → ℝ} {V : Set Ω} {y A ε : ℝ} (hy : 1 ≤ y) (A0 : 0 ≤ A) (m : ℕ)
    (top : ∀ x ∈ V, Y x ≤ 2^m*y) (tail : ∀ k : ℕ, P.real {x | 2^k*y ≤ Y x ∧ x ∈ V} ≤ A/(2^k*y)^3+ε/(2^k*y)^2) :
    ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ 16*A/y+8*(m+1)*ε := by
  have y0 : 0 < y := by linarith
  have fin {W : Set Ω} : W.Finite := Set.toFinite _
  have two : ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ ∫ x in {x | y < Y x ∧ x ∈ V}, 2*Y x^2 ∂P := by
    refine setIntegral_mono_on (.of_finite fin) (.of_finite fin) fin.measurableSet fun x hx => ?_
    nlinarith [hx.1]
  rw [integral_const_mul] at two
  have main := dyadic (q := fun x => A/x^3+ε/x^2) y0 m top tail
  have term (k : ℕ) : 4*(2^k*y)^2*(A/(2^k*y)^3+ε/(2^k*y)^2) = 4*A/y*(1/2)^k+4*ε := by
    rw [one_div,inv_pow]; field_simp
  simp only [term,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at main
  have geo : ∑ k ∈ range (m+1), (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num),show (1/2-1:ℝ) = -(1/2) by norm_num,div_neg,neg_le]
    have : (0:ℝ) < (1/2)^(m+1) := by positivity
    linarith
  have : 4*A/y*∑ k ∈ range (m+1), (1/2:ℝ)^k ≤ 4*A/y*2 := by gcongr
  push_cast at main
  calc _ ≤ 2*(4*A/y*2+(m+1)*(4*ε)) := by linarith
    _ = _ := by ring

end SparseEdge.Nearby.Tail
