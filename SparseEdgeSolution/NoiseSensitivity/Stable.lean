module

public import SparseEdgeSolution.NoiseSensitivity.ConditionalMeans
public import SparseEdge.Prediction.PathStable
public import SparseEdge.Prediction.Predict
public import SparseEdge.Prediction.Refresh

@[expose] public section


/-! # The stability of the effective edge

The fluctuation of the Perron eigenvalue is close to the path sum of the whole graph, and this is close to
the path sum of the known part, if a vanishing fraction of the edges is missing. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (keep retention copiesLaw coupled experimentCopies scaled OwnView)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

variable {d : ℝ≥0} {r : ℕ → unitInterval}

lemma fluctuation_eq (d : ℝ≥0) {n : ℕ} (A : Graph n) : perronFluctuation d A = Perron.perron d A := by
  rw [Perron.perron, ← perron_eq]; rfl

/-- The library's form: the probability of a deviation, for each completion. -/
lemma deviation {k : ℕ} (hd : 1 < d) {H : ℕ → ℝ≥0∞}
    (slow : Tendsto (fun n => H n / ENNReal.ofReal √(n : ℝ)) atTop (𝓝 0)) (i : Fin k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (copiesLaw d (H n) (Fin k) n).real {ω | ε ≤ |perronFluctuation d (Prediction.completion i ω) -
      Prediction.pathSum d (H n) n ω.1|}) atTop (𝓝 0) := by
  have a := Prediction.path_perron (ι := Fin k) (d := d) (by exact_mod_cast hd) H i
  have b := Prediction.null_of_sq (tendsto_of_mean (P := fun n => copiesLaw d (H n) (Fin k) n) (l := atTop)
    (f := fun x => (Prediction.pathSum d (H x.1) x.1 x.2.1 - Prediction.pathSum d 0 x.1 (Prediction.completion i x.2)) ^ 2)
    (fun _ => sq_nonneg _) (Prediction.pathSum_stable hd slow i))
  have c := (tendsto_zero_iff_abs_tendsto_zero _).1 (a.add b |>.trans (by rw [add_zero]))
  refine (eventually_inProbability.1 (c.eventually_lt_const hε)).congr fun n => ?_
  congr 1
  ext ω
  simp only [Function.comp_apply, Set.mem_ofPred_eq, not_lt, fluctuation_eq]
  rw [← abs_neg]
  ring_nf

theorem edge_stable (hd : 1 < d) (hr : Tendsto r atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (completionLaw d (r n) 1 n).real {ω | ε ≤ |perronFluctuation d (union ω.1 (ω.2 0)) -
      pathSum d (r n * edgeProb d n) ω.1|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (redrawLaw d (r n) n).real {ω | ε ≤ |perronFluctuation d (redraw ω.1 ω.2.1 ω.2.2) -
      perronFluctuation d ω.1|}) atTop (𝓝 0) := by
  have d0 := zero_lt_one.trans hd
  constructor
  · have p0 : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (deviation (k := 1) hd (slow_times hr p0) 0 hε).congr' ?_
    filter_upwards [large d] with n hn
    rw [copies_eq hd (r n) 1 hn]
    simp only [← path_eq d0 hn]
    rfl
  · have slow := slow_times hr (tendsto_const_nhds (x := (0 : ℝ)))
    have sum := (deviation (k := 2) hd slow 0 (half_pos hε)).add (deviation (k := 2) hd slow 1 (half_pos hε))
    rw [add_zero] at sum
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ sum
    filter_upwards [large d, eventually_gt_atTop 0] with n hn n0
    let S : Set (Graph n × Graph n) := {x | ε ≤ |perronFluctuation d x.2 - perronFluctuation d x.1|}
    have law := Prediction.pair_law (d := d) (h := when 0 (r n) n) hn
    rw [retention_when n0, Prediction.refreshLaw, ← map_not] at law
    have law' : (copiesLaw d (when 0 (r n) n) (Fin 2) n).map
        (fun ω => (Prediction.completion 0 ω, Prediction.completion 1 ω)) =
        (redrawLaw d (r n) n).map (fun ω => (ω.1, redraw ω.1 ω.2.1 ω.2.2)) := by
      refine law.trans ?_
      refine (congrArg _ (marks_law d (r n) n)).trans ?_
      rw [Measure.map_map .of_discrete .of_discrete]
      refine congrArg (fun f => Measure.map f _) (funext fun ω => Prod.ext rfl (funext fun i => funext fun j => ?_))
      change (if (!ω.2.1 i j) = true then ω.2.2 i j else ω.1 i j) = if ω.2.1 i j = true then ω.1 i j else ω.2.2 i j
      cases ω.2.1 i j <;> rfl
    have e := congrArg (fun μ : Measure (Graph n × Graph n) => μ.real S) law'
    simp only [map_measureReal_apply Measurable.of_discrete (MeasurableSet.of_discrete (s := S))] at e
    refine e.symm.le.trans ((measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
    by_contra c
    obtain ⟨a, b⟩ := not_or.1 c
    simp only [Set.mem_ofPred_eq, not_le] at a b
    have hω : ε ≤ |perronFluctuation d (Prediction.completion 1 ω) - perronFluctuation d (Prediction.completion 0 ω)| := hω
    have := abs_sub_le (perronFluctuation d (Prediction.completion 1 ω)) (Prediction.pathSum d (when 0 (r n) n) n ω.1)
      (perronFluctuation d (Prediction.completion 0 ω))
    rw [abs_sub_comm (Prediction.pathSum d _ n ω.1)] at this
    linarith

end SparseEdge.NoiseSensitivity
