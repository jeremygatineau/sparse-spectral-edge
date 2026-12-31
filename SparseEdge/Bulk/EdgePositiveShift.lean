module

public import SparseEdge.Bulk.EdgePositiveLog

@[expose] public section


open MeasureTheory Real Finset
open scoped Real
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

def loss (M : ℝ) := 8*(M+2)^2

lemma comparison {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) :
    (1+r^2)⁻¹ - (((r+M+2)^2)⁻¹ - 2*(((r+M+2)^2)⁻¹)^2) ≤ loss M * ((1+r)^3)⁻¹ := by
  unfold loss
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

def deficit (M : ℝ) := log 4 + (loss M * (1/π)) * ∫ z : ℂ, ((1+‖z‖)^3)⁻¹

lemma score_int (m : ℕ) (a : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun z => score a M z * rho m z) := by
  have hr : Integrable (rho m) := (integrable_truncKernel_diag m).re
  refine hr.mono' ((score_cont a hM).aestronglyMeasurable.mul hr.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  have h := score_bounds a z hM
  rw [Real.norm_of_nonneg (mul_nonneg h.1 (rho_nonneg _ _))]
  exact mul_le_of_le_one_left (rho_nonneg _ _) (h.2.trans
    (inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (z-a)])))

theorem mean_lower {m : ℕ} (hm : 0 < m) (a : ℂ) (ha : ‖a‖^2 = m) {M : ℝ} (hM : 0 ≤ M) :
    log (√m) - deficit M ≤ mean m (score a M) := by
  have hi : Integrable (fun v : ℂ => ((1 + ‖v‖)^3)⁻¹) := by
    have h := integrable_one_add_norm (μ := (volume : Measure ℂ)) (r := 3) (by norm_num)
    simpa [Real.rpow_neg,Real.rpow_ofNat] using h
  have hr : Integrable (rho m) := (integrable_truncKernel_diag m).re
  have hs : Integrable (fun z => smooth a z * rho m z) := by
    refine hr.mono' ((smooth_cont a).aestronglyMeasurable.mul hr.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold smooth; positivity) (rho_nonneg _ _))]
    exact mul_le_of_le_one_left (rho_nonneg _ _) (smooth_le _ _)
  have b : mean m (smooth a) - mean m (score a M) ≤
      (loss M * (1/π)) * ∫ z : ℂ, ((1+‖z‖)^3)⁻¹ := by
    unfold mean
    rw [← integral_sub hs (score_int m a hM),← integral_const_mul]
    have trans := integral_add_right_eq_self (μ := (volume : Measure ℂ)) (fun z => smooth a z * rho m z - score a M z * rho m z) a
    rw [← trans]
    by_cases h : Integrable (fun z => smooth a (z+a) * rho m (z+a) - score a M (z+a) * rho m (z+a))
    · refine integral_mono h (hi.const_mul _) fun z => ?_
      rw [← sub_mul]
      have t : smooth a (z+a) - score a M (z+a) ≤ loss M * ((1+‖z‖)^3)⁻¹ := by
        simpa only [smooth,score,coeff,add_sub_cancel_right] using
          (comparison (norm_nonneg (z+a-a)) hM)
      exact (mul_le_mul t (truncKernel_diag_le m _) (rho_nonneg _ _) (by unfold loss; positivity)).trans_eq
        (by ring)
    rw [integral_undef h]
    exact integral_nonneg fun z => by unfold loss; positivity
  unfold deficit
  linarith [lower m hm a ha]

end SparseEdge.Bulk.EdgePositive
