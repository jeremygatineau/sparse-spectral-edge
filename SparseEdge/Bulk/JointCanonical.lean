module

public import SparseEdge.Bulk.JointScale
public import SparseEdge.Bulk.EdgeResample

@[expose] public section


/-! # The joint canonical sample

Retain a cloud and the unmarked configuration for each kind. At circular
directions also retain the actual lists on the chosen disks, along a
subsequence realizing the already constructed marked marginal. -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed MicroLaw.Process

open EdgeMarks EdgeCanonical
open scoped EdgePositive
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

abbrev Window := Cloud × Configuration × Lists
local instance : BorelSpace Window := Prod.borelSpace

open Classical in
def lists (N : Noise) (D : Disks) (m : ℕ) (g : space N m) : Lists :=
  if h : N = complexNoise then EdgeLists.lists D.R m (h ▸ g : space complexNoise m)
  else EdgeLists.lists D.R 0 0

def sample (N : Noise) (D : Disks) (m : ℕ) (g : space N m) : Window :=
  (central N m g,store (ginibrePoints N (-g)),lists N D m g)

lemma sample_meas (N : Noise) (D : Disks) (m : ℕ) : Measurable (sample N D m) := by
  refine (measurable_central N m).prodMk (((measurable_edge N m).comp measurable_neg).prodMk ?_)
  classical
  by_cases h : N = complexNoise
  · subst N; unfold lists; simpa using EdgeLists.measurable_lists D.R m
  unfold lists
  simp only [dite_eq_right h]
  exact measurable_const

def finite (N : Noise) (D : Disks) (m : ℕ) : ProbabilityMeasure Window :=
  ⟨(distLaw N m).map (sample N D m),
    (Measure.isProbabilityMeasure_map_iff (sample_meas _ _ _).aemeasurable).mpr inferInstance⟩

lemma tight_seq {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure E) : Measure E) | ρ ∈ range μ} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure
    (h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed))

variable {N : Noise} (kind : N = complexNoise ∨ N = realNoise) (D : Disks)

lemma marginal (m : ℕ) :
    (finite complexNoise D m).map (fun x => x.2.2) = EdgeLists.joint D.R m := by
  apply Subtype.ext
  change ((distLaw complexNoise m).map (sample complexNoise D m)).map (fun x => x.2.2) = _
  rw [Measure.map_map (by fun_prop) (sample_meas _ _ _)]
  simp only [Function.comp_def,sample,lists,↓reduceDIte]
  rfl

include kind in
lemma tight : IsTightMeasureSet {((μ : ProbabilityMeasure Window) : Measure Window) |
    μ ∈ range (finite N D)} := by
  classical
  refine .prodMk ((tight_seq (center_law kind).tendsto).subset ?_)
    (.prodMk ((laws_tight kind).subset ?_) ?_)
  · rintro _ ⟨_,⟨_,⟨m,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨m,rfl⟩,(Measure.map_map measurable_fst (sample_meas N D m)).symm⟩
  · rintro _ ⟨_,⟨_,⟨_,⟨m,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨m,rfl⟩,?_⟩
    change (distLaw N m).map (fun g => store (ginibrePoints N g)) =
      (((distLaw N m).map (sample N D m)).map Prod.snd).map Prod.fst
    rw [Measure.map_map measurable_fst measurable_snd,Measure.map_map (by fun_prop) (sample_meas _ _ _)]
    exact (congrArg (fun μ : Measure (space N m) => μ.map (fun g => store (ginibrePoints N g)))
      (std_neg _).map_eq.symm).trans (Measure.map_map (measurable_edge N m) measurable_neg)
  by_cases h : N = complexNoise
  · subst N
    refine (EdgeLists.joint_tight D.R D.pos D.clear).subset ?_
    rintro _ ⟨_,⟨_,⟨_,⟨m,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨m,rfl⟩,?_⟩
    rw [← marginal]
    exact (Measure.map_map measurable_snd measurable_snd).symm
  refine (isTightMeasureSet_singleton (μ := Measure.dirac (EdgeLists.lists D.R 0 0))).subset ?_
  rintro _ ⟨_,⟨_,⟨_,⟨m,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  change (((distLaw N m).map (sample N D m)).map Prod.snd).map Prod.snd = _
  rw [Measure.map_map measurable_snd measurable_snd,Measure.map_map (by fun_prop) (sample_meas _ _ _)]
  simp [Function.comp_def,sample,lists,h]

include kind in
lemma extract : ∃ μ : ProbabilityMeasure Window, ∃ s : ℕ → ℕ, StrictMono s ∧
    Tendsto (finite N D ∘ s) atTop (𝓝 μ) ∧
    (N = complexNoise → μ.map (fun x => x.2.2) = circularLaw D) := by
  obtain ⟨a,ha,h⟩ := EdgeLists.chosen_subseq D.R D.pos D.clear
  obtain ⟨μ,_,s,hs,t⟩ := (isCompact_closure_of_isTightMeasureSet (tight kind D)).tendsto_subseq
    (x := finite N D ∘ a) (fun _ => subset_closure (mem_range_self _))
  refine ⟨μ,a ∘ s,ha.comp hs,t,?_⟩
  intro e; subst N
  have x := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t
    (show Continuous (fun x : Window => x.2.2) by fun_prop)
  exact tendsto_nhds_unique (x.congr fun n => marginal D _) (h.comp hs.tendsto_atTop)

def joint (kind : N = complexNoise ∨ N = realNoise) (D : Disks) := (extract kind D).choose

include kind in
theorem joint_cloud : (joint kind D).map Prod.fst = ginibreEdge N 0 := by
  obtain ⟨s,hs,t,_⟩ := (extract kind D).choose_spec
  have x := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t continuous_fst
  have h := (center_law kind).tendsto.comp hs.tendsto_atTop
  have e : (⟨(ginibreEdge N 0 : Measure Cloud).map id,by infer_instance⟩ :
      ProbabilityMeasure Cloud) = ginibreEdge N 0 := Subtype.ext Measure.map_id
  rw [e] at h
  exact tendsto_nhds_unique x (h.congr fun _ => Subtype.ext
    (Measure.map_map measurable_fst (sample_meas _ _ _)).symm)

theorem joint_marks : (joint (N := complexNoise) (.inl rfl) D).map (fun x => x.2.2) = circularLaw D := by
  obtain ⟨_,_,_,h⟩ := (extract (N := complexNoise) (.inl rfl) D).choose_spec
  exact h rfl

end SparseEdge.Bulk.JointEdge
