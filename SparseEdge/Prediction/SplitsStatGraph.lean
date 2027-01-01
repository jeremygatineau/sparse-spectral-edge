module

public import SparseEdge.Prediction.SplitsStatLimit
public import SparseEdge.Prediction.SplitsTreeRoot
public import SparseEdge.Prediction.PathJoint

@[expose] public section


/-! # From the completions with several split times to the Gaussian copies

The hypothesis is `SplitGraph`: the completions and the model have the same counts, jointly with the Perron roots, the numbers
of edges and the first path sums. Then they have the same statistics (`splits_compare`). All estimates concern one copy in
one direction. A completion has the law of the graph, and a copy of the model is the model with one direction. The numbers of
the retained graph converge (`root_limit`), and so do those of the completions (`scores_converge`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Limit Eigen Nearby

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ} {l : ℕ}

omit [Fintype Γ] in
/-- One direction. -/
lemma Directions.at (dir : Directions v z) (r : Γ) : Directions (fun _ : Unit => v r) fun n _ => z n r :=
  ⟨fun _ => dir.unit r, fun _ _ h => (h rfl).elim, fun n _ => dir.norm n r, fun _ => dir.lim r, fun _ => dir.real r⟩

/-! ### One copy -/

/-- One copy of the model in one direction. -/
def oneSplit (v : Γ → ℂ) {m n : ℕ} (b : ι → Finset ι → ℝ) (s : Γ × ι) (ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) m) :
    Sample n × Noises (fun _ : Unit => v s.1) m := (ω.1, fun _ => mixed b s.2 (ω.2 s.1))

lemma oneSplit_law (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) {b : ι → Finset ι → ℝ} (s : Γ × ι) (hb : rowCorr b s.2 s.2 = 1) (n : ℕ) :
    MeasurePreserving (oneSplit v b s) (modelSplits d v ι (m n) n) (modelLaw d (fun _ : Unit => v s.1) m n) := by
  have one : MeasurePreserving (fun (g : ∀ r, Finset ι → space (symmetry (v r)) (m n)) (_ : Unit) => mixed b s.2 (g s.1))
      (branchNoise v ι (m n)) (Measure.pi fun _ : Unit => distLaw (symmetry (v s.1)) (m n)) :=
    (measurePreserving_funUnique (distLaw (symmetry (v s.1)) (m n)) Unit).symm.comp
      ((mixed_copy (.inr hb)).comp (measurePreserving_eval _ s.1))
  exact (MeasurePreserving.id _).prod one

/-- The record of one copy in one direction. -/
def oneRecord (s : Γ × ι) (x : Record (Γ × ι) (ι × (Fin 2 ⊕ Fin l))) : Record Unit (Fin 2) :=
  (fun j => x.1 (s.2, .inl j), fun _ => x.2 s)

/-- The probes of one copy are probes of all copies. -/
private def oneProbe (s : Γ × ι) : Probe Unit (Fin 2) → Probe (Γ × ι) (ι × (Fin 2 ⊕ Fin l))
  | .aux j => .aux (s.2, .inl j)
  | .zero _ f tf => .zero s f tf
  | .reg _ w b hb => .reg s w b hb

/-! ### The numbers -/

/-- The numbers of the retained graph, repeated for each copy. -/
def repeated (d : ℝ≥0) (ι : Type) (l n : ℕ) (A : Sample n) (j : ι × (Fin 2 ⊕ Fin l)) : ℝ := rootScores d l n A j.2

/-- The limit of the numbers of all copies. -/
def repeatedLimit (d : ℝ≥0) (ι : Type) (l : ℕ) (x : ℕ → ℝ) (j : ι × (Fin 2 ⊕ Fin l)) : ℝ :=
  Sum.elim ![(pathScore d x).1, (pathScore d x).2] (fun i : Fin l => x i) j.2

lemma repeated_converge (hd : 1 < (d:ℝ)) (ι : Type) [Fintype ι] (l : ℕ) :
    TendstoInDistribution (repeated d ι l) atTop (repeatedLimit d ι l) (fun n => tiltedLaw d time n) (pathLaw d) := by
  have t := (root_limit hd l).continuous_comp (g := fun (y : Fin 2 ⊕ Fin l → ℝ) (j : ι × (Fin 2 ⊕ Fin l)) => y j.2)
    (by fun_prop)
  exact t

/-- The law of the completions for n > d. For n ≤ d all completions are equal, so that each one has the law of the graph for
all n. -/
def completionsLaw (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : Measure (Finset ι → Sample n) :=
  open Classical in if (d:ℝ) < n then splitsLaw d h n else (graphLaw d n).map fun A _ => A

instance (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : IsProbabilityMeasure (completionsLaw d h n) := by
  unfold completionsLaw; split
  · infer_instance
  · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

lemma completionsLaw_copy {h : ι → ι → ℝ≥0∞} (H : SplitTimes h) (n : ℕ) (i : ι) :
    MeasurePreserving (splitCopy (n := n) i) (completionsLaw d h n) (graphLaw d n) := by
  unfold completionsLaw; split
  · next hn => exact splitCopy_law hn H i
  · refine ⟨.of_discrete, ?_⟩
    rw [Measure.map_map .of_discrete .of_discrete]
    have e : (splitCopy (n := n) i) ∘ (fun (A : Sample n) (_ : Finset ι) => A) = id := by
      funext A x y
      have : ∃ S : Finset ι, i ∈ S := ⟨{i}, by simp⟩
      simp [splitCopy, this]
    rw [e, Measure.map_id]

lemma completionsLaw_eq (h : ℕ → ι → ι → ℝ≥0∞) : ∀ᶠ n in atTop, completionsLaw d (h n) n = splitsLaw d (h n) n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  exact ite_eq_left hn

/-! ### All statistics -/

/-- The numbers of all completions and the statistics of the graphs. -/
def splitState (d : ℝ≥0) (z : ℕ → Γ → ℂ) (l : ℕ) (a : I → Γ) (s : I → Statistic) (k : I → ι) (n : ℕ) (ω : Finset ι → Sample n) :
    (ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ :=
  Sum.elim (splitScores d l n ω) fun i => (s i).graph d z (a i) n (splitCopy (k i) ω)

/-- The numbers of the retained graph and the statistics of the copies of the model. -/
def splitModelState (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (l : ℕ) (a : I → Γ) (s : I → Statistic) (k : I → ι) (b : ι → Finset ι → ℝ) (n : ℕ)
    (ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n)) : (ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ :=
  Sum.elim (repeated d ι l n ω.1) fun i =>
    modelRead d (v (a i)) m n (common d 1 n ω.1) (mixed b (k i) (ω.2 (a i))) (s i)

omit [Fintype Γ] [Fintype I] in
lemma modelState_measurable (a : I → Γ) (s : I → Statistic) (k : I → ι) (b : ℕ → ι → Finset ι → ℝ) (n : ℕ) :
    Measurable (splitModelState d v m l a s k (b n) n) := by
  refine measurable_from_prod_countable_right fun A => Measurable.of_eval fun j => ?_
  rcases j with j | i
  · exact measurable_const (a := repeated d ι l n A j)
  · have r := measurable_modelRead d (v (a i)) m n (common d 1 n A) (s i)
    have x : Measurable fun g : ∀ r, Finset ι → space (symmetry (v r)) (m n) => mixed (b n) (k i) (g (a i)) := by
      have y := mixed_measurable (N := symmetry (v (a i))) (m := m n) (b n) (k i)
      exact y.comp (measurable_pi_apply (a i))
    have t := r.comp x
    exact t

/-- The pencils of the completions. -/
def splitGraphs (d : ℝ≥0) (z : ℕ → Γ → ℂ) (n : ℕ) (s : Γ × ι) (ω : Finset ι → Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  graphPencil d (fun _ : Unit => z n s.1) n () (splitCopy s.2 ω)

/-- The pencils of the copies of the model. -/
def splitModels (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (b : ℕ → ι → Finset ι → ℝ) (n : ℕ) (s : Γ × ι)
    (ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n)) : Matrix (Fin (m n)) (Fin (m n)) ℂ :=
  modelPencil d 1 (fun _ : Unit => v s.1) (level m) n () (oneSplit v (b n) s ω)

abbrev splitSlope (v : Γ → ℂ) (m : ℕ → ℕ) (n : ℕ) (s : Γ × ι) : ℂ := levelSlope (fun _ : Unit => v s.1) m n ()

abbrev splitGraphsRecord (d : ℝ≥0) (z : ℕ → Γ → ℂ) (l : ℕ) :=
  Probe.record (splitGraphs (ι := ι) d z) graphSlope (splitScores d l)

abbrev splitModelsRecord (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (b : ℕ → ι → Finset ι → ℝ) (l : ℕ) :=
  Probe.record (splitModels d v m b) (splitSlope v m) fun n ω => repeated d ι l n ω.1

/-- The numbers and the statistics in terms of the record. -/
def splitReader (d : ℝ≥0) (v : Γ → ℂ) (l : ℕ) (a : I → Γ) (s : I → Statistic) (k : I → ι) :
    (ι × (Fin 2 ⊕ Fin l)) ⊕ I → Record (Γ × ι) (ι × (Fin 2 ⊕ Fin l)) → ℝ
  | .inl j => fun x => x.1 j
  | .inr i => fun x => match s i with
    | .view q => raw d (fun _ : Unit => v (a i)) () (oneRecord (a i, k i) x) q
    | .count w κ _ => (x.2 (a i, k i)).count w κ

section read
variable (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) {b : ℕ → ι → Finset ι → ℝ}
  (hb : ∀ n i, rowCorr (b n) i i = 1) {h : ℕ → ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n)) (a : I → Γ) (s : I → Statistic) (k : I → ι)
include hd dir

include H in
lemma splitGraphs_input : ∃ W, SplitInput (fun n => completionsLaw d (h n) n) (splitGraphs (ι := ι) d z) graphSlope
    (fun _ _ => 0) W (fun s : Γ × ι => v s.1) (fun n => ((√n : ℝ) : ℂ)⁻¹) fun n s => z n s.1 := by
  have t := graph_family (P := fun n => completionsLaw d (h n) n) (v := fun s : Γ × ι => v s.1)
    (X := fun n (s : Γ × ι) => splitCopy s.2) hd (fun s => dir.unit s.1) (fun n s => z n s.1) (fun n s => dir.norm n s.1)
    (fun s => dir.lim s.1) (fun s => dir.real s.1) (fun n s => completionsLaw_copy (H n) n s.2)
  exact t

include size hb in
lemma splitModels_input : SplitInput (fun n => modelSplits d v ι (m n) n) (splitModels d v m b) (splitSlope v m)
    (fun _ _ => 0) (fun _ _ _ => 1) (fun s : Γ × ι => v s.1) fun n => (1/time n : ℝ) := by
  have base (r : Γ) := model_input hd (dir.at r).unit (dir.at r).distinct size (norm_one (α := ℂ)) 0 0 0
  have shift : Tendsto (fun n => ((1/time n : ℝ):ℂ)) atTop (𝓝 0) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp (time_large.const_div_atTop 1)
  exact SplitInput.marginals (P := fun n => modelSplits d v ι (m n) n)
    (S := fun (s : Γ × ι) n => Sample n × Noises (fun _ : Unit => v s.1) (m n)) (μ := fun s => modelLaw d (fun _ : Unit => v s.1) m)
    (Q := fun s n => modelPencil d 1 (fun _ : Unit => v s.1) (level m) n ()) (l := splitSlope v m)
    (W := fun s n => fun _ => 1) (z := fun s => v s.1) (a := fun _ s => v s.1) (fun s => base s.1) shift
    (X := fun n s => oneSplit v (b n) s) (fun n s => oneSplit_law d v m s (hb n s.2) n)

include size hb in
omit [Fintype I] in
lemma splitReader_measurable (n : ℕ) (j : (ι × (Fin 2 ⊕ Fin l)) ⊕ I) :
    Measurable fun ω => splitReader d v l a s k j (splitModelsRecord d v m b l n ω) := by
  rcases j with j | i
  · exact (Measurable.of_discrete (f := fun A : Sample n => repeated d ι l n A j)).comp measurable_fst
  · simp only [splitReader]
    cases s i with
    | view q =>
      have r := raw_meas hd (dir.at (a i)).unit (dir.at (a i)).distinct size () q n
      have t := r.comp (oneSplit_law d v m (a i, k i) (hb n (k i)) n).measurable
      exact t
    | count w κ pos =>
      have r := (splitModels_input hd dir size hb).measurable_counts (fun _ : Unit => w) (fun _ => κ) n
      have t := (measurable_pi_apply ((a i, k i), ())).comp r
      exact t

include size hb H in
omit [Fintype I] in
lemma splitReader_readable (ok : ∀ i, (s i).Fits (v (a i))) (j : (ι × (Fin 2 ⊕ Fin l)) ⊕ I) :
    Readable (fun n => completionsLaw d (h n) n) (fun n => modelSplits d v ι (m n) n) (splitGraphsRecord d z l)
      (splitModelsRecord d v m b l) (splitReader d v l a s k j) := by
  rcases j with j | i
  · exact (Probe.aux j).readable
  · have oki := ok i
    simp only [splitReader]
    cases e : s i with
    | view q =>
      rw [e] at oki
      have D := dir.at (a i)
      exact readable_pull (readable hd D.unit D.distinct _ D.norm D.lim D.real size () q oki) (oneRecord (a i, k i))
        (oneProbe (a i, k i)) (fun p x => by cases p <;> rfl) (fun n => completionsLaw_copy (H n) n (k i))
        (fun n => oneSplit_law d v m (a i, k i) (hb n (k i)) n) (fun _ _ => rfl) (fun _ _ => rfl)
    | count w κ pos => exact (Probe.reg (a i, k i) w κ pos).readable

include size H in
omit [Fintype I] [Fintype Γ] in
lemma splitReader_graph (j : (ι × (Fin 2 ⊕ Fin l)) ⊕ I) :
    Tendsto (fun x : Σ n, Finset ι → Sample n => splitState d z l a s k x.1 x.2 j-
      splitReader d v l a s k j (splitGraphsRecord d z l x.1 x.2)) (inProbability (fun n => completionsLaw d (h n) n) atTop)
      (𝓝 0) := by
  rcases j with j | i
  · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm
  · simp only [splitReader, splitState, Sum.elim_inr]
    cases s i with
    | view q =>
      have D := dir.at (a i)
      have t := probability_pull (fun n => completionsLaw_copy (H n) n (k i))
        (graph_motion hd D.unit D.distinct _ D.norm D.lim D.real size () q)
      exact t
    | count w κ pos =>
      refine tendsto_const_nhds.congr fun x => (sub_eq_zero.2 ?_).symm
      exact congrArg (Resolvent.reg κ) (graph_pencil d (fun _ : Unit => z x.1 (a i)) x.1 () (splitCopy (k i) x.2) w).symm

include size hb in
omit [Fintype I] in
lemma splitReader_model (j : (ι × (Fin 2 ⊕ Fin l)) ⊕ I) :
    Tendsto (fun x : Σ n, Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n) =>
      splitReader d v l a s k j (splitModelsRecord d v m b l x.1 x.2)-splitModelState d v m l a s k (b x.1) x.1 x.2 j)
      (inProbability (fun n => modelSplits d v ι (m n) n) atTop) (𝓝 0) := by
  rcases j with j | i
  · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm
  · simp only [splitReader, splitModelState, Sum.elim_inr]
    cases s i with
    | view q =>
      have D := dir.at (a i)
      have t := probability_pull (fun n => oneSplit_law d v m (a i, k i) (hb n (k i)) n)
        (reference_motion hd D.unit D.distinct _ D.norm D.lim D.real size () q)
      exact t
    | count w κ pos => exact tendsto_const_nhds.congr fun x => (sub_eq_zero.2 rfl).symm

end read

/-! ### The comparison -/

lemma repeated_model (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (m : ℕ → ℕ) (l : ℕ) :
    TendstoInDistribution (fun n (ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n)) => repeated d ι l n ω.1) atTop
      (repeatedLimit d ι l) (fun n => modelSplits d v ι (m n) n) (pathLaw d) := by
  have c := repeated_converge hd ι l
  refine ⟨fun n => ((Measurable.of_discrete (f := repeated d ι l n)).comp measurable_fst).aemeasurable, c.aemeasurable_limit, ?_⟩
  refine c.tendsto.congr fun n => Subtype.ext ?_
  have e := (measurePreserving_fst (μ := tiltedLaw d time n) (ν := branchNoise v ι (m n))).map_eq
  change (tiltedLaw d time n).map (repeated d ι l n) = _
  rw [← e]
  exact Measure.map_map .of_discrete measurable_fst

section compare
variable (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) (same : SplitGraph d v z ι m) {h : ℕ → ι → ι → ℝ≥0∞}
  (H : ∀ n, SplitTimes (h n)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))

/-- The rows of the model. -/
abbrev modelRows (h : ℕ → ι → ι → ℝ≥0∞) (n : ℕ) : ι → Finset ι → ℝ := splitCoef (linearCorr (time n)) (h n)

include H in
lemma modelRows_unit (n : ℕ) (i : ι) : rowCorr (modelRows h n) i i = 1 := by
  rw [rowCorr_linear (H n) (time_pos n).le, (H n).self]; simp [linearCorr]

include same H le in
lemma agree_split (l : ℕ) : EdgeFamily.Agreement (fun n => completionsLaw d (h n) n) (fun n => modelSplits d v ι (m n) n)
    (splitGraphs d z) (splitModels d v m (modelRows h)) graphSlope (splitSlope v m) (splitScores d l)
    fun n ω => repeated d ι l n ω.1 := by
  intro A _ w κ hκ F L hF
  have t := same l h H le w κ hκ F L hF
  refine t.congr' ?_
  filter_upwards [completionsLaw_eq (d := d) h] with n hn
  rw [hn]; rfl

include hd same H le in
/-- The numbers of all completions converge to the limit of the numbers of the retained graph. -/
theorem scores_converge (l : ℕ) : TendstoInDistribution (splitScores d l) atTop (repeatedLimit d ι l)
    (fun n => completionsLaw d (h n) n) (pathLaw d) := by
  refine limit_of_agree (fun _ => .of_discrete) (repeated_model hd v m l) fun F L hF => ?_
  let G : (ι × (Fin 2 ⊕ Fin l) → ℝ) × ((Γ × ι) × Empty → ℝ) →ᵇ ℝ := F.compContinuous ⟨Prod.fst, continuous_fst⟩
  exact agree_split same H le l (A := Empty) Empty.elim Empty.elim (fun i => i.elim) G L
    (by simpa using! hF.comp LipschitzWith.prod_fst)

include hd dir size same H le in
/-- **The completions and the model have the same statistics**, jointly with the numbers. Hypothesis: `SplitGraph d v z ι m`. -/
theorem splits_compare (l : ℕ) (a : I → Γ) (s : I → Statistic) (k : I → ι) (ok : ∀ i, (s i).Fits (v (a i)))
    (F : ((ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (splitState d z l a s k n ω) ∂completionsLaw d (h n) n-
      ∫ ω, F (splitModelState d v m l a s k (modelRows h n) n ω) ∂modelSplits d v ι (m n) n) atTop (𝓝 0) := by
  have conv := scores_converge hd same H le l
  rcases isEmpty_or_nonempty (Γ × ι) with e | e
  · have eI : IsEmpty I := ⟨fun i => e.false (a i, k i)⟩
    let G : (ι × (Fin 2 ⊕ Fin l) → ℝ) →ᵇ ℝ := F.compContinuous
      ⟨fun x => Sum.elim x isEmptyElim, continuous_pi (Sum.rec (fun j => by simpa using! continuous_apply j) isEmptyElim)⟩
    have a := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ conv.forall_aemeasurable conv.aemeasurable_limit).1 conv G
    have cb := repeated_model (ι := ι) hd v m l
    have b := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ cb.forall_aemeasurable cb.aemeasurable_limit).1 cb G
    have t := a.sub b
    rw [sub_self] at t
    refine t.congr fun n => ?_
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      exact integral_congr_ae (.of_forall fun ω => congrArg F (funext (Sum.rec (fun _ => rfl) isEmptyElim)))
  obtain ⟨⟨r₀, i₀⟩⟩ := e
  have : Nonempty (Γ × ι) := ⟨(r₀, i₀)⟩
  have : Nonempty ((ι × (Fin 2 ⊕ Fin l)) ⊕ I) := ⟨.inl (i₀, .inl 0)⟩
  have hb := modelRows_unit H
  obtain ⟨W, inG⟩ := splitGraphs_input hd dir H
  have inM := splitModels_input hd dir size hb
  have mM (n) : Measurable fun ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n) => repeated d ι l n ω.1 :=
    (Measurable.of_discrete (f := repeated d ι l n)).comp measurable_fst
  have counts : CompareCounts (fun n => completionsLaw d (h n) n) (fun n => modelSplits d v ι (m n) n) (splitGraphs d z)
      (splitModels d v m (modelRows h)) graphSlope (splitSlope v m) (splitScores d l) (fun n ω => repeated d ι l n ω.1) :=
    compareCounts_of_lipschitz inG inM (fun _ => .of_discrete) mM (bounded_of_law conv)
    (bounded_of_law (repeated_model hd v m l)) (agree_split same H le l)
  have key := transfer_tests inG inM (fun _ => .of_discrete) mM counts (splitReader d v l a s k) (fun _ _ => .of_discrete)
    (splitReader_measurable hd dir size hb a s k) (splitReader_readable hd dir size hb H a s k ok) F hF
  have left := mean_move (P := fun n => completionsLaw d (h n) n) (X := splitState d z l a s k)
    (Y := fun n ω j => splitReader d v l a s k j (splitGraphsRecord d z l n ω)) (fun _ => .of_discrete)
    (fun _ => .of_discrete) (splitReader_graph hd dir size H a s k) F hF
  have right := mean_move (P := fun n => modelSplits d v ι (m n) n)
    (X := fun n ω j => splitReader d v l a s k j (splitModelsRecord d v m (modelRows h) l n ω))
    (Y := fun n => splitModelState d v m l a s k (modelRows h n) n)
    (fun n => Measurable.of_eval (splitReader_measurable hd dir size hb a s k n))
    (modelState_measurable a s k (modelRows h))
    (splitReader_model hd dir size hb a s k) F hF
  have step := (left.add key).add right
  rw [add_zero, add_zero] at step
  refine step.congr fun n => ?_
  exact (show ∀ a b c d : ℝ, a-b+(b-c)+(c-d) = a-d by intros; ring) _ _ _ _

end compare
end SparseEdge.Prediction
