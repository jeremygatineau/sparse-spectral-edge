module

public import SparseEdge.Bulk.SchurAverageMeasurable
public import SparseEdge.Bulk.FrameEnergy
public import SparseEdge.Bulk.Ordering

@[expose] public section


/-! # Integration of the first line in a Schur average -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace SparseEdge.Bulk

private theorem measurable_integrand {n k : ℕ} {h : ℂ → ℝ≥0∞} (hh : Measurable h)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {M : X → Square (n+k)} {z : X → Fin k → ℂ} {U : X → Frame n k}
    (hM : Continuous M) (hz : Continuous z) (hU : Continuous U) :
    Measurable (fun p => ENNReal.ofReal (Real.exp (-schurEnergy (M p) (z p) (U p))) *
        residualMean (z p) h (reduced (M p) (U p))) := by
  have hr := (measurable_reduced n k).comp (hM.prodMk hU).measurable
  have hs := (measurable_residualMean n k hh).comp (hz.measurable.prodMk hr)
  have he := continuous_schurEnergy hM hz hU
  exact he.neg.rexp.measurable.ennreal_ofReal.mul hs

theorem measurable_schurAverage (n k : ℕ) {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : Square (n+k) × (Fin k → ℂ) => schurAverage p.1 p.2 h) := by
  unfold schurAverage
  apply Measurable.lintegral_prod_right
  exact measurable_integrand hh continuous_fst.fst continuous_fst.snd continuous_snd

variable {n k : ℕ}

theorem schurAverage_zero (M : Square n) (z : Fin 0 → ℂ) (h : ℂ → ℝ≥0∞) :
    schurAverage M z h = residualMean z h M := by
  have hr : remaining (emptyFrame n) = 1 := rfl
  rw [schurAverage, lintegral_frameLaw_zero]
  simp [reduced, hr]

theorem schurAverage_cons (M : Square (n+(k+1))) (z : ℂ) (w : Fin k → ℂ)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    schurAverage M (Fin.cons z w) h =
      ∫⁻ x, ENNReal.ofReal (lineWeight (frontMatrix M) z x) *
        schurAverage (compress (frontMatrix M) x) w (fun u => distances z u * h u)
        ∂chartLaw (Fin (n+k)) := by
  unfold schurAverage
  have hm : Measurable (fun U : Frame n (k+1) =>
      ENNReal.ofReal (Real.exp (-schurEnergy M (Fin.cons z w) U)) *
        residualMean (Fin.cons z w) h (reduced M U)) :=
    measurable_integrand hh continuous_const continuous_const continuous_id
  rw [lintegral_frameLaw_succ hm]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_frameLaw_unitary n k] with U hU
  simp only [schurEnergy_join M z w x U hU.1 hU.2,
    reduced_joinFrame, residualMean_cons, ENNReal.ofReal_mul (show
      0 ≤ lineWeight (frontMatrix M) z x from (Real.exp_pos _).le), mul_assoc]

end SparseEdge.Bulk
