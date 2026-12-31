module

public import SparseEdge.Bulk.EdgePositiveVariance
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section


open MeasureTheory Finset
open scoped Real
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

variable {M : ℝ}

lemma score_bounds (a v : ℂ) (hM : 0 ≤ M) :
    0 ≤ score a M v ∧ score a M v ≤ ((1 + ‖v-a‖)^2)⁻¹ := by
  have p : 0 ≤ coeff a M v := by unfold coeff; positivity
  have u : coeff a M v ≤ 1/2 := by
    unfold coeff; rw [one_div]
    apply inv_anti₀ two_pos
    nlinarith [norm_nonneg (v-a)]
  refine ⟨by unfold score; nlinarith,?_⟩
  refine (sub_le_self _ (by positivity : 0 ≤ 2*(coeff a M v)^2)).trans ?_
  unfold coeff
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma score_cont (a : ℂ) (hM : 0 ≤ M) : Continuous (score a M) := by
  have h : Continuous (coeff a M) := by
    unfold coeff
    have h : Continuous (fun v : ℂ => (‖v-a‖ + M + 2)^2) := by fun_prop
    exact h.inv₀ fun v => by positivity
  exact h.sub (continuous_const.mul (h.pow 2))

def cost := (∫ v : ℂ, ((1 + ‖v‖)^4)⁻¹) * (1/π)

lemma square_bound (m : ℕ) (a : ℂ) (hM : 0 ≤ M) :
    mean m (fun v => (score a M v)^2) ≤ cost := by
  have hi : Integrable (fun v : ℂ => ((1 + ‖v‖)^4)⁻¹) := by
    have h := integrable_one_add_norm (μ := (volume : Measure ℂ)) (r := 4) (by norm_num)
    simpa [Real.rpow_neg,Real.rpow_ofNat] using h
  unfold mean cost
  rw [← integral_add_right_eq_self (fun v => (score a M v)^2 * rho m v) a,← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (sq_nonneg _) (rho_nonneg _ _))
    (hi.mul_const _) (.of_forall fun v => ?_)
  have b := score_bounds a (v+a) hM
  rw [add_sub_cancel_right] at b
  apply mul_le_mul _ (truncKernel_diag_le m _) (rho_nonneg _ _) (by positivity)
  exact (pow_le_pow_left₀ b.1 b.2 2).trans_eq (by rw [inv_pow,← pow_mul])

lemma score_variance (m : ℕ) (a : ℂ) (hM : 0 ≤ M) :
    let f := score a M
    (∫ z, ((∑ i, f (z i)) - mean m f)^2 ∂ensemble m) ≤ cost ∧
    Integrable (fun z => ((∑ i, f (z i)) - mean m f)^2) (ensemble m) := by
  intro f
  have hf := score_cont a hM
  have hr : Integrable (rho m) := (integrable_truncKernel_diag m).re
  have i (k : ℕ) : Integrable (fun z => f z ^ k * rho m z) := by
    refine hr.mono' ((hf.pow k).aestronglyMeasurable.mul hr.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    have h := score_bounds a z hM
    have u : f z ≤ 1 := h.2.trans (inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (z-a)]))
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h.1 _) (rho_nonneg _ _))]
    exact mul_le_of_le_one_left (rho_nonneg _ _) (pow_le_one₀ h.1 u)
  obtain ⟨v,j⟩ := variance_bound m hf (fun z => (score_bounds _ z hM).1)
    (by simpa using i 1) (i 2)
  exact ⟨v.trans (square_bound m a hM),j⟩

end SparseEdge.Bulk.EdgePositive
