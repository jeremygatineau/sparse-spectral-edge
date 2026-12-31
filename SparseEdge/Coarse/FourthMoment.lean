module

public import SparseEdge.Coarse.Moments
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # the resolvent at a vertex as a function of its inputs, and the fourth moment

Let `X = Im Gₖₖ`, let `U`, `V` be the inputs of the vertex `k` and `b = η + E X`. The Schur complement gives
`X ≈ V/(|z|²+UV)` with a small error in mean (`near_inputs`, `perturbation`). This closes the fourth moment:

* the fourth moment of the weighted list `V` is at most `(1+e)³/(1-e) d⁻³ E X⁴ + C b⁴`, since the weights
  are resolvent entries divided by `d`;
* for `|z| ≥ 1-e` the entry `X` is at most `V/(1-e)²` up to the error.

As `d > 1`, the product of the two factors is below one for small `e`. Hence `E V⁴ ≤ C b⁴` uniformly in `n`,
`η` and `z` (`Coarse.fourth_uniform`). -/
noncomputable section
namespace SparseEdge.Green
open SingularValues MeasureTheory ProbabilityTheory Real Finset Resolvent
open scoped NNReal ComplexConjugate
variable {n : ℕ} {η : ℝ} {d : ℝ≥0} {k : Fin (n+1)} {z : ℂ}

/-- The contribution of the vertex `k` to the radial derivative of the logarithmic potential. -/
def pairedRoot (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  -(conj z*res η (shifted d z A) (.inl k) (.inr k)).re

/-- The diagonal entry of the resolvent if both inputs were known exactly. -/
def ideal (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  lowerInput k d z η A/(‖z‖^2+upperInput k d z η A*lowerInput k d z η A)

/-- The approximation satisfies the trivial bounds of a resolvent entry. -/
lemma ideal_bounds (he : 0 < η) (A) : 0 ≤ ideal k d z η A ∧ ideal k d z η A ≤ 1/η := by
  obtain ⟨hu, hv⟩ := input_pos (k := k) (d := d) (z := z) (A := A) he
  have up := he.trans_le hu
  have vp := he.trans_le hv
  exact ⟨by unfold ideal; positivity, (div_le_div_iff₀ (by positivity) he).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hu vp.le, sq_nonneg ‖z‖])⟩

/-- The two entries at a vertex as functions of the inputs. -/
lemma near_inputs (he : 0 < η) (A) :
    |imagDiag η (shifted d z A) k-ideal k d z η A| ≤ loss k d z η A/η^2 ∧
      |pairedRoot k d z η A-‖z‖^2/(‖z‖^2+upperInput k d z η A*lowerInput k d z η A)| ≤ ‖z‖*(loss k d z η A/η^2) :=
  root_response he (input_pos he).1 (input_pos he).2

/-- The constant of the mean error between the entry and its approximation by the inputs. -/
def perturb (d : ℝ) := 10*(3+2*d)^2

lemma perturb_nonneg (d : ℝ) : 0 ≤ perturb d := by unfold perturb; positivity

/-- For small `e` the recursion of the fourth moment contracts. -/
private lemma margin {d : ℝ} (hd : 1 < d) : ∃ e, 0 < e ∧ e ≤ 1/2 ∧ 0 < 1-e-(1+e)^3/d^3/(1-e)^8 := by
  have c : ContinuousAt (fun e => 1-e-(1+e)^3/d^3/(1-e)^8) 0 := by fun_prop (disch := simp)
  have pos : 0 < 1-(0:ℝ)-(1+0)^3/d^3/(1-0)^8 := by
    have := one_lt_pow₀ hd three_ne_zero
    simpa using inv_lt_one_of_one_lt₀ this
  obtain ⟨e, h, e0, e1⟩ := (((c.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).exists
  exact ⟨e, e0, e1, h⟩

namespace Coarse
variable (q : Coarse d n η)
include q

/-- The approximation error is small in mean. -/
theorem perturbation (k : Fin (n+1)) (z : ℂ) : (∫ A, loss k d z η A ∂matrixLaw d (n+1))/η^2 ≤ perturb d*η^9 := by
  have ep := q.pos
  have d1 := q.degree
  have root : √d ≤ d := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have small := q.power.trans (pow_le_pow_of_le_one ep.le q.unit (show 11 ≤ 24 by decide))
  rw [div_le_iff₀ (by positivity)]
  refine (loss_mean (by linarith) ep (pow_pos ep 11)).trans ?_
  rw [show 2*√d/((n:ℝ)+1)+4*(2*(3+2*(d:ℝ))^2/(((n:ℝ)+1)*η^2)/η^11+η^11) =
    2*√d*(1/((n:ℝ)+1))+8*(3+2*(d:ℝ))^2*(1/η^2/((n:ℝ)+1))/η^11+4*η^11 by field_simp; ring]
  grw [root, small, q.rate 2 (by decide)]
  rw [show 8*(3+2*(d:ℝ))^2*η^(24-2)/η^11 = 8*(3+2*(d:ℝ))^2*η^11 by field_simp, perturb]
  linear_combination (14+22*(d:ℝ)+8*(d:ℝ)^2)*(pow_pos ep 11).le

/-- The contraction of the fourth moment. -/
private theorem fourth {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1/2) (hz : 1-e ≤ ‖z‖) (k : Fin (n+1)) :
    (1-e-(1+e)^3/d^3/(1-e)^8)*∫ A, lowerInput k d z η A^4 ∂matrixLaw d (n+1) ≤
      (4*(4*perturb d+12)+(1+1/e)^12/e^3*1000)*rootMean k d z η^4 := by
  have ep := q.pos
  have dp := zero_lt_one.trans q.degree
  have a : 0 < 1-e := by linarith
  have low (i : ℕ) (hi : 4 ≤ i) : η^i ≤ rootMean k d z η^4 :=
    (pow_le_pow_of_le_one ep.le q.unit hi).trans (pow_le_pow_left₀ ep.le (q.size_mem z k fun _ _ => false).1 4)
  have input : (1-e)*∫ A, lowerInput k d z η A^4 ∂matrixLaw d (n+1) ≤
      (1+e)^3/d^3*(∫ A, imagDiag η (shifted d z A) k^4 ∂matrixLaw d (n+1)+12*η^20)+
        (1+1/e)^12/e^3*(1000*rootMean k d z η^4) := by
    have h (A) : (1-e)*∫ x, weighted η (inWeight d z η (cutBits k A)) x^4 ∂bitLaw _ (edgeProb d (n+1)) ≤
        (1+e)^3*(minorMean k d z η 4 A/d^3)+(1+1/e)^12/e^3*common k d z η A^4 :=
      q.weight_sum z k 3 A ▸ weighted_fourth e0 ep.le fun i => (weight_nonneg ep _ i).1
    have m := (abs_le.1 (q.minor_mean z k (r := 4) (by decide) (by decide))).2
    norm_num at m
    rw [← integral_const_mul]
    refine (split_mean k fun b x => (1-e)*weighted η (inWeight d z η b) x^4).trans_le ((FiniteMean.mono fun A =>
      (integral_const_mul _ _).trans_le (h A)).trans ?_)
    mean_simp
    grw [q.mean_fourth z k, m]
    exact le_of_eq (by ring)
  have root : ∫ A, imagDiag η (shifted d z A) k^4 ∂matrixLaw d (n+1) ≤
      (∫ A, lowerInput k d z η A^4 ∂matrixLaw d (n+1))/(1-e)^8+4*perturb d*η^6 := by
    integrate fun A => (show imagDiag η (shifted d z A) k^4 ≤
        lowerInput k d z η A^4/(1-e)^8+4*(1/η)^3*(loss k d z η A/η^2) by
      obtain ⟨u, v⟩ := input_pos (k := k) (d := d) (z := z) (A := A) ep
      obtain ⟨t0, t1⟩ := ideal_bounds (k := k) (d := d) (z := z) ep A
      obtain ⟨x0, x1⟩ := And.intro (imagDiag_nonneg ep (shifted d z A) k) (imagDiag_le ep _ k)
      have near := (near_inputs (k := k) (d := d) (z := z) ep A).1
      set X := imagDiag η (shifted d z A) k
      set T := ideal k d z η A with hT
      set V := lowerInput k d z η A
      have t4 : T^4 ≤ V^4/(1-e)^8 := by
        rw [show V^4/(1-e)^8 = (V/(1-e)^2)^4 by rw [div_pow, ← pow_mul]]
        refine pow_le_pow_left₀ t0 (div_le_div_of_nonneg_left (ep.le.trans v) (by positivity)
          ((pow_le_pow_left₀ a.le hz 2).trans (le_add_of_nonneg_right ?_))) 4
        exact mul_nonneg (ep.le.trans u) (ep.le.trans v)
      have h : |X^4-T^4| ≤ 4*(1/η)^3*|X-T| := by
        refine (abs_pow_sub_pow_le X T 4).trans ?_
        rw [abs_of_nonneg x0, abs_of_nonneg t0, mul_assoc, mul_comm]
        push_cast
        gcongr
        exact max_le x1 t1
      grw [near] at h
      linarith only [t4, (abs_le.mp h).2])
    grw [q.perturbation]
    exact le_of_eq (by field_simp)
  have factor : (1+e)^3/(d:ℝ)^3 ≤ 4 := (div_le_self (by positivity) (one_le_pow₀ q.degree.le)).trans
    ((pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 3/2) 3).trans (by norm_num))
  have := perturb_nonneg d
  have rest : (1+e)^3/d^3*(4*perturb d*η^6+12*η^20) ≤ 4*(4*perturb d*rootMean k d z η^4+12*rootMean k d z η^4) := by
    gcongr <;> exact low _ (by decide)
  linear_combination input+(1+e)^3/d^3*root+rest

omit q in
/-- The fourth moment of the input is at most `C b⁴`, uniformly in `n`, `η` and `|z| ≥ 1-e`. -/
theorem fourth_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : BernoulliModel P d) (hd : 1 < (d:ℝ)) :
    ∃ e C : ℝ, 0 < e ∧ e ≤ 1/2 ∧ 0 < C ∧
      ∀ {n : ℕ} {η : ℝ}, Coarse d n η → ∀ z : ℂ, 1-e ≤ ‖z‖ → ∀ k : Fin (n+1),
      (∫ ω, lowerInput k d z η (M.A _ ω)^4 ∂P) ≤ C*(sizeMean M z (n+1) η)^4 := by
  obtain ⟨e, e0, e1, gap⟩ := margin hd
  have := perturb_nonneg d
  refine ⟨e, (4*(4*perturb d+12)+(1+1/e)^12/e^3*1000)/_, e0, e1, div_pos (by positivity) gap, fun q z hz k => ?_⟩
  rw [model_mean M fun A => lowerInput k d z _ A^4, sizeMean_eq M z q.pos k, div_mul_eq_mul_div, le_div_iff₀' gap]
  exact q.fourth e0 e1 hz k

end Coarse
end SparseEdge.Green
