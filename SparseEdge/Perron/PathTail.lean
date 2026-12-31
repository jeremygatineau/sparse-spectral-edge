module

public import SparseEdge.Perron.PathLimit

@[expose] public section


/-! # Exact mean square of the omitted independent increments -/

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.Perron.WalkLimit
open Walks MicroLaw.Process

variable {d : ℝ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure WalkVector}

/-- The variance left after length k is the mean square error itself. -/
theorem tail_eq (h : WalkLimit d φ μ) (k : ℕ) :
    ∫ x, (x.1-S k x)^2 ∂(μ : Measure WalkVector) = (1/d)^k/(d-1) := by
  have a : (∫ x, x.1 ∂(μ : Measure WalkVector)) = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) measurable_fst.aemeasurable (by fun_prop),h.gaussian]
    exact integral_id_gaussianReal
  have b : (∫ x, S k x ∂(μ : Measure WalkVector)) = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) (continuous_S k).measurable.aemeasurable (by fun_prop),
      partial_gaussian h.degree h.waves]
    exact integral_id_gaussianReal
  have i : Integrable Prod.fst (μ : Measure WalkVector) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa [S] using (h.tail 0).1)).integrable one_le_two
  have j : Integrable (S k) (μ : Measure WalkVector) :=
    (memLp_finsetSum _ fun l _ => (h.centered l).1).integrable one_le_two
  have e := h.remainder_variance k
  rw [variance_eq_integral (by fun_prop), integral_sub i j,a,b] at e
  simpa only [sub_zero] using e


/-- The closed discrepancy estimate also holds for the centered walk
statistic, including length zero. -/
theorem perron_sub_walkStat (hd : 1 < d) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    limsup (fun n => (graph d n).real {A | ε ≤ |perron d A-walkStat d (d/n) k A|}) atTop ≤
      (1/d)^k/((d-1)*ε^2) := by
  obtain ⟨μ,h⟩ := exists_full hd
  let D := {x : WalkVector | ε ≤ |x.1-S k x|}
  have closed : IsClosed D := isClosed_le continuous_const (continuous_fst.sub (continuous_S k)).abs
  have b : (μ : Measure WalkVector).real D ≤ (1/d)^k/((d-1)*ε^2) := by
    rw [← div_div, le_div_iff₀ (sq_pos_of_pos he), mul_comm]
    have le := (mul_meas_ge_le_integral_of_nonneg (μ := (μ : Measure WalkVector))
      (.of_forall fun x => sq_nonneg (x.1-S k x)) (h.tail k).1 (ε^2)).trans (h.tail k).2
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)) le
    intro x hx
    exact (pow_le_pow_left₀ he.le hx 2).trans_eq (sq_abs _)
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have al := b.trans_lt ha
  have a0 := (measureReal_nonneg.trans_lt al)
  have em : (μ : Measure WalkVector) D < ENNReal.ofReal a :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 al
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.conv closed).trans_lt em)] with n hn
  change (graph d n).map (walkVector d n) D < _ at hn
  rw [Measure.map_apply .of_discrete closed.measurableSet] at hn
  simp only [D,Set.preimage_ofPred_eq,S_eq] at hn
  exact ENNReal.toReal_le_of_le_ofReal a0.le hn.le

end SparseEdge.Perron.WalkLimit
