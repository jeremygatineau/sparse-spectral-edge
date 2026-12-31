module

public import SparseEdge.Bulk.EdgeCanonicalCompare

@[expose] public section


/-! # Joint laws of bounded symmetric tests of circular Ginibre windows

Every coordinate uses the same noise sample, including for nested disks.
The test bounds give a compact box in the finite product. Comparison of two
diverging size sequences identifies every subsequential law. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeCanonical
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil

variable {I : Type*} [Fintype I] (D : I → TestData)

def vectorLaw (m : ℕ) : ProbabilityMeasure (I → ℝ) :=
  ⟨(law m).map (vector D m), (Measure.isProbabilityMeasure_map_iff (measurable_vector D m).aemeasurable).mpr inferInstance⟩

lemma tight : IsTightMeasureSet {((μ : ProbabilityMeasure (I → ℝ)) : Measure (I → ℝ)) |
    μ ∈ range (vectorLaw D)} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ => ?_
  let K := univ.pi fun i => closedBall (0:ℝ) (D i).bound
  have hc : IsCompact K := isCompact_univ_pi fun i => isCompact_closedBall _ _
  refine ⟨K,hc,?_⟩
  rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
  change (law m).map (vector D m) Kᶜ ≤ ε
  rw [Measure.map_apply (measurable_vector D m) hc.isClosed.measurableSet.compl]
  have sub : vector D m ⁻¹' Kᶜ = ∅ := eq_empty_of_forall_notMem fun g hg =>
    hg (fun i _ => mem_closedBall_zero_iff.mpr ((D i).le m g))
  rw [sub,measure_empty]
  exact bot_le

/-- The normalized marks of the canonical complex pencil converge jointly
in distribution for every finite family of bounded symmetric continuous tests
on continuity disks, along all matrix sizes. -/
theorem exists_limit : ∃ μ : ProbabilityMeasure (I → ℝ),
    TendstoInDistribution (vector D) atTop id law (μ : Measure (I → ℝ)) := by
  obtain ⟨μ,_,s,hs,h⟩ := (isCompact_closure_of_isTightMeasureSet (tight D)).tendsto_subseq
    (x := vectorLaw D) fun m => subset_closure (mem_range_self m)
  refine ⟨μ,fun m => (measurable_vector D m).aemeasurable,measurable_id.aemeasurable,?_⟩
  have e : (⟨(μ : Measure (I → ℝ)).map id, by infer_instance⟩ : ProbabilityMeasure (I → ℝ)) = μ :=
    Subtype.ext Measure.map_id
  rw [e]
  change Tendsto (vectorLaw D) atTop (𝓝 μ)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  let F : (I → ℝ) →ᵇ ℝ := ⟨⟨f,hL.continuous⟩,C,hC⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchy D F hL)
  have a : Tendsto (fun m => ∫ y, F y ∂(vectorLaw D m : Measure (I → ℝ))) atTop (𝓝 x) :=
    hx.congr fun m => (integral_map (measurable_vector D m).aemeasurable F.continuous.aestronglyMeasurable).symm
  have eq := tendsto_nhds_unique (a.comp hs.tendsto_atTop)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F)
  rw [eq] at a
  exact a

/-- Joint limiting law for the given family of marked tests. -/
def limitLaw : ProbabilityMeasure (I → ℝ) := (exists_limit D).choose

theorem converge : TendstoInDistribution (vector D) atTop id law (limitLaw D : Measure (I → ℝ)) :=
  (exists_limit D).choose_spec

theorem limit_unique {μ : ProbabilityMeasure (I → ℝ)}
    (h : TendstoInDistribution (vector D) atTop id law (μ : Measure (I → ℝ))) :
    μ = limitLaw D := by
  have e := congrArg (fun ν : ProbabilityMeasure (I → ℝ) => (ν : Measure (I → ℝ)))
    (tendsto_nhds_unique h.tendsto (converge D).tendsto)
  change (μ : Measure (I → ℝ)).map id = (limitLaw D : Measure (I → ℝ)).map id at e
  rw [Measure.map_id, Measure.map_id] at e
  exact Subtype.ext e

end SparseEdge.Bulk.EdgeCanonical
