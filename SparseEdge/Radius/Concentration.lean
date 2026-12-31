module

public import SparseEdge.Radius.Pointwise

@[expose] public section


/-! # The regularized count of a Ginibre edge configuration is almost deterministic

`concentration`: under the Ginibre edge law of parameter θ, real or complex, R(κ) = Σ κ²/(s_j²+κ²) satisfies

  E (R(κ) - κ^(4/3) - θ κ^(2/3)/3)² ≤ C   for κ ≥ 1 and |θ|³ ≤ κ^(2/3), with an absolute constant C.

It is the mean of the inequality `pointwise`, by the loop equation at λ = κ^(-4/3) and at λ = 0. -/
open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Radius
open MicroLaw MicroLaw.Process MicroLaw.Replace

variable {N : Noise} {ϑ : ℝ}

/-- The first moments that are needed. -/
lemma trace_integrable (h : Kind N ϑ) (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    Integrable (fun w => 1+w.trace κ^3) (ginibreEdge N θ : Measure Cloud) := by
  obtain ⟨C, -, -, hC⟩ := gaussLaw_moment h one_pos θ
  exact (integrable_const 1).add (hC κ hκ).1

/-- **The loop equation at λ = 0**, from that for λ > 0 by dominated convergence. -/
lemma loop_zero (h : Kind N ϑ) (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    Integrable (fun w => loopPoly ϑ (κ^4*(1/1)) (κ^2*(θ/1)) 0 0 (w.power κ)) (ginibreEdge N θ : Measure Cloud) ∧
    ∫ w, loopPoly ϑ (κ^4*(1/1)) (κ^2*(θ/1)) 0 0 (w.power κ) ∂(ginibreEdge N θ : Measure Cloud) = 0 := by
  let a := κ^4*(1/1)
  let q := κ^2*(θ/1)
  let l (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have l0 (n) : 0 < l n := by positivity
  have l1 (n) : l n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have bound (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (w : Cloud) :
      |loopPoly ϑ a q 0 s (w.power κ)| ≤ (|a|+|q|+28)*(1+w.trace κ^3) := by
    have x0 : 0 ≤ w.trace κ := by rw [← w.power_one]; exact (w.power_facts κ 0).1
    have f := free_bound h a q κ w
    have g := tilt_bound h a q κ s0 s1 w
    generalize w.trace κ = x at *
    have y1 : x ≤ 1+x^3 := by nlinarith [mul_nonneg x0 (sq_nonneg (x-1))]
    have y2 : x^2 ≤ 1+x^3 := by nlinarith [mul_nonneg x0 (sq_nonneg (x-1)), sq_nonneg (x-1)]
    have y3 : 0 ≤ x^3 := by positivity
    have c : |a+q*x-x^3| ≤ |a|+|q| *x+x^3 := by
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) (abs_of_nonneg y3).le)
      rw [abs_mul q, abs_of_nonneg x0]
    have g' : 20*s*x^2 ≤ 20*x^2 := by nlinarith [mul_nonneg (sub_nonneg.2 s1) (sq_nonneg x)]
    have t := abs_sub_abs_le_abs_sub (loopPoly ϑ a q 0 s (w.power κ)) (loopPoly ϑ a q 0 0 (w.power κ))
    have t' := abs_sub_abs_le_abs_sub (loopPoly ϑ a q 0 0 (w.power κ)) (a+q*x-x^3)
    nlinarith [mul_le_mul_of_nonneg_left y1 (abs_nonneg q), mul_nonneg (abs_nonneg a) y3]
  have ii := (trace_integrable h θ hκ).const_mul (|a|+|q|+28)
  have cont (s) : Continuous fun w : Cloud => loopPoly ϑ a q 0 s (w.power κ) := by unfold loopPoly; fun_prop
  have i0 := ii.mono' (cont 0).aestronglyMeasurable (.of_forall fun w => bound 0 le_rfl zero_le_one w)
  refine ⟨i0, ?_⟩
  have t := tendsto_integral_of_dominated_convergence (μ := (ginibreEdge N θ : Measure Cloud)) (f := fun w =>
      loopPoly ϑ a q 0 0 (w.power κ)) _ (fun n => (loop_continuous ϑ a q 0 (l n) κ).aestronglyMeasurable) ii
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · have z (n) : ∫ w, loop ϑ a q 0 (l n) (w.power κ) ∂(ginibreEdge N θ : Measure Cloud) = 0 :=
      gaussLaw_loop h one_pos θ (one_pos.trans_le hκ) (l0 n)
    simp only [z] at t
    exact tendsto_nhds_unique t tendsto_const_nhds
  · have x0 : 0 ≤ w.power κ 1 := (w.power_facts κ 0).1
    rw [loop, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans (bound _ (l0 n).le (l1 n) w)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (l0 n).le) x0
  · have c : Continuous fun s : ℝ => loop ϑ a q 0 s (w.power κ) := by unfold loop loopPoly; fun_prop
    exact ((c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).trans_eq (by simp [loop])

/-- **Concentration of the regularized count.** For t ≥ 1 and |θ|³ ≤ t² the count at the width κ = t³ is
t⁴+θt²/3 = κ^(4/3)+θκ^(2/3)/3 up to an error with bounded second moment. The constant is absolute. -/
theorem concentration (h : Kind N ϑ) {t θ : ℝ} (ht : 1 ≤ t) (hθ : |θ|^3 ≤ t^2) :
    Integrable (fun w => (w.trace (t^3)-(t^4+θ*t^2/3))^2) (ginibreEdge N θ : Measure Cloud) ∧
    ∫ w, (w.trace (t^3)-(t^4+θ*t^2/3))^2 ∂(ginibreEdge N θ : Measure Cloud) ≤ 350000 := by
  have t0 : 0 < t := one_pos.trans_le ht
  have κ1 : 1 ≤ t^3 := one_le_pow₀ ht
  obtain ⟨i0, z0⟩ := loop_zero h θ κ1
  have l0 : 0 < 1/t^4 := by positivity
  have z1 := gaussLaw_loop h one_pos θ (one_pos.trans_le κ1) l0
  have i1 := (loop_nice h ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 l0 (t^3)).integrable (ginibreEdge N θ : Measure Cloud)
  have iu : Integrable (fun w => (w.trace (t^3)-(t^4+θ*t^2/3))^2) (ginibreEdge N θ : Measure Cloud) := by
    refine ((trace_integrable h θ κ1).const_mul (2+2*(t^4+θ*t^2/3)^2)).mono'
      (((Cloud.continuous_trace _).sub continuous_const).pow 2).aestronglyMeasurable (.of_forall fun w => ?_)
    have x0 : 0 ≤ w.trace (t^3) := by rw [← w.power_one]; exact (w.power_facts (t^3) 0).1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    generalize w.trace (t^3) = x, t^4+θ*t^2/3 = b at *
    have y2 : x^2 ≤ 1+x^3 := by nlinarith [mul_nonneg x0 (sq_nonneg (x-1)), sq_nonneg (x-1)]
    nlinarith [sq_nonneg (x+b), mul_nonneg (sq_nonneg b) (pow_nonneg x0 3)]
  refine ⟨iu, le_of_mul_le_mul_right ?_ (pow_pos t0 4)⟩
  rw [← integral_mul_const]
  have i2 := (i1.sub (i0.const_mul (Real.exp (-(1/t^4)*(t^4+θ*t^2/3))+118/(t^4)^2))).const_mul 32
  refine (integral_mono (iu.mul_const _) (i2.add (integrable_const (350000*t^4))) (pointwise h ht hθ)).trans_eq ?_
  refine (integral_add i2 (integrable_const _)).trans ?_
  rw [integral_const_mul]
  have : ∫ w, (loop ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 (1/t^4) (w.power (t^3))-
      (Real.exp (-(1/t^4)*(t^4+θ*t^2/3))+118/(t^4)^2)*loopPoly ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 0 (w.power (t^3)))
      ∂(ginibreEdge N θ : Measure Cloud) = 0 := by
    refine (integral_sub i1 (i0.const_mul _)).trans ?_
    rw [integral_const_mul, z0, mul_zero, sub_zero]; exact z1
  refine (congrArg (32*·+_) this).trans ?_
  simp

end SparseEdge.Radius
