module

public import SparseEdge.Giant.Subcritical
public import SparseEdge.Walks.Growth
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The size of the set above a branching vertex

Let d > 1 and let p be the root of p = exp(-d(1-p)) in (0,1) (`Root`). The binomial probability `bin n q k` is at most
exp(-n(x-k/n)²/4) (`bin_mid`), and x is close to 1-exp(-dk/n). The function 1-exp(-dy)-y vanishes only at y = 0 and
y = 1-p. So with high probability the number of vertices that reach a branching vertex is either small or close to
(1-p)n. The first case is excluded by `bin_small` and the factor q of a branching vertex (`branching_above`). -/
open Finset MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {q : unitInterval} {d p : ℝ}

/-- p is the probability that a branching process with a Poisson(d) number of children dies out. -/
structure Root (d p : ℝ) : Prop where
  pos : 0 < p
  lt_one : p < 1
  eq : p = exp (-(d*(1-p)))

/-- The outer graph is subcritical. -/
lemma Root.sub (h : Root d p) : d*p < 1 := by
  have a := h.pos
  have l : log p = -(d*(1-p)) := by conv_lhs => rw [h.eq, log_exp]
  have b := log_lt_sub_one_of_pos (inv_pos.2 a) (by rw [ne_eq, inv_eq_one]; exact h.lt_one.ne)
  rw [log_inv, l] at b
  have c : (1-p)*(d*p) < (1-p)*1 := by
    have := mul_lt_mul_of_pos_right b a
    rw [sub_mul, inv_mul_cancel₀ a.ne'] at this; linarith
  exact lt_of_mul_lt_mul_left c (by linarith [h.lt_one])

/-- The root is the only one. -/
lemma Root.only (h : Root d p) {y : ℝ} (y0 : 0 < y) (hy : 1-exp (-(d*y))-y = 0) : y = 1-p := by
  -- the exponential function is strictly convex and its graph meets a line at most twice
  have key {a b : ℝ} (a0 : 0 < a) (ab : a < b) (ha : exp (-(d*a)) = 1-a) (hb : exp (-(d*b)) = 1-b) : False := by
    have b0 := a0.trans ab
    have d0 : d ≠ 0 := by rintro rfl; simp at ha; linarith
    have := strictConvexOn_exp.2 (Set.mem_univ (-(d*b))) (Set.mem_univ 0) (by simp [d0, b0.ne']) (div_pos a0 b0)
      (sub_pos.2 ((div_lt_one b0).2 ab)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at this
    rw [show a/b*-(d*b) = -(d*a) by field_simp, ha, hb] at this
    have e : a/b*(1-b)+(1-a/b) = 1-a := by field_simp; ring
    linarith
  have hp : exp (-(d*(1-p))) = 1-(1-p) := by rw [← h.eq]; ring
  have hy : exp (-(d*y)) = 1-y := by linarith
  rcases lt_trichotomy y (1-p) with l | l | l
  · exact (key y0 l hy hp).elim
  · exact l
  · exact (key (by linarith [h.lt_one]) l hp hy).elim

/-- For d > 1 there is a root. -/
lemma exists_root (hd : 1 < d) : ∃ p, Root d p := by
  let f (y : ℝ) := 1-exp (-(d*y))-y
  have fc : Continuous f := by fun_prop
  -- f is positive at a small point
  obtain ⟨a, a0, a1, ha⟩ : ∃ a, 0 < a ∧ a < 1 ∧ 0 < f a := by
    have d0 : 0 < d := by linarith
    have a0 : 0 < (d-1)/(2*d^2) := div_pos (by linarith) (by positivity)
    have t : d*((d-1)/(2*d^2)) = (d-1)/(2*d) := by field_simp
    have t1 : (d-1)/(2*d) ≤ 1 := by rw [div_le_one] <;> linarith
    have b := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -(d*((d-1)/(2*d^2)))) (by
      rw [abs_neg, abs_of_pos (by positivity), t]; exact t1))).2
    refine ⟨(d-1)/(2*d^2), a0, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; nlinarith
    · have : 0 < (d-1)/(2*d^2)*((d-1)/2) := mul_pos a0 (by linarith)
      have e : d*((d-1)/(2*d^2))-(-(d*((d-1)/(2*d^2))))^2-(d-1)/(2*d^2) = (d-1)/(2*d^2)*((d-1)/2) := by
        field_simp; ring
      simp only [f]; linarith
  obtain ⟨y, hy, e⟩ := intermediate_value_Ioo' a1.le fc.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 1) (f a) from
    ⟨by simp only [f]; linarith [exp_pos (-(d*1))], ha⟩)
  exact ⟨1-y, by linarith [hy.2], by linarith [hy.1], by rw [sub_sub_cancel]; simp only [f] at e; linarith⟩

/-- **Decay in the number of trials.** -/
theorem bin_mid {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) : bin m q k ≤ exp (-(m*(hit q k-k/m)^2/4)) := by
  have x0 := hit_nonneg q k
  have x1 := hit_le_one q k
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have y0 : 0 ≤ (k:ℝ)/m := by positivity
  have y1 : (k:ℝ)/m ≤ 1 := (div_le_one m0).2 (by exact_mod_cast hk)
  set x := hit q k
  set u := x-k/m with hu
  have s1 : |-(u/2)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have b := (abs_le.1 (abs_exp_sub_one_sub_id_le s1)).2
  have e : 0 ≤ 1+x*(exp (-(u/2))-1) := by nlinarith [mul_nonneg x0 (exp_pos (-(u/2))).le]
  refine (bin_tilt m k (exp_pos (-(u/2)))).trans ?_
  calc _ ≤ exp (u/2)^k*exp (x*(exp (-(u/2))-1))^m := by
        rw [← exp_neg, neg_neg]; gcongr; linarith [add_one_le_exp (x*(exp (-(u/2))-1))]
    _ = exp (m*(k/m*(u/2)+x*(exp (-(u/2))-1))) := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; field_simp
    _ ≤ exp (m*(k/m*(u/2)+x*(-(u/2)+(-(u/2))^2))) := by gcongr; linarith
    _ ≤ _ := by
        rw [exp_le_exp, ← mul_div_assoc', ← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ m0.le
        have : (k:ℝ)/m = x-u := by rw [hu]; ring
        rw [this]
        nlinarith [mul_nonneg (sub_nonneg.2 x1) (sq_nonneg u)]

/-- The binomial parameter is close to 1 - exp(-kq). -/
lemma hit_exp (k : ℕ) : |hit q k-(1-exp (-(k*q)))| ≤ k*(q:ℝ)^2 := by
  have a0 := sub_nonneg.2 q.2.2
  have a1 : 1-(q:ℝ) ≤ exp (-q) := by linarith [add_one_le_exp (-(q:ℝ))]
  have a2 : exp (-(q:ℝ)) ≤ 1-q+q^2 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -(q:ℝ)) (by rw [abs_neg, abs_of_nonneg q.2.1]; exact q.2.2))).2
    linarith
  have a3 : exp (-(q:ℝ)) ≤ 1 := exp_le_one_iff.2 (by linarith [q.2.1])
  have e : hit q k-(1-exp (-(k*q))) = exp (-(q:ℝ))^k-(1-(q:ℝ))^k := by rw [hit, ← exp_nat_mul]; ring_nf
  rw [e, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ a0 a1 k))]
  induction k with
  | zero => simp
  | succ k ih =>
    have p1 : (1-(q:ℝ))^k ≤ 1 := pow_le_one₀ a0 (by linarith [q.2.1])
    have p2 := pow_nonneg a0 k
    have ih := ih (by rw [hit, ← exp_nat_mul]; ring_nf)
    push_cast
    have b1 := mul_le_of_le_one_right (sub_nonneg.2 (pow_le_pow_left₀ a0 a1 k)) a3
    have b2 := mul_le_mul p1 (sub_le_iff_le_add'.2 a2) (sub_nonneg.2 a1) zero_le_one
    rw [pow_succ, pow_succ]; linarith

end SparseEdge.Giant
