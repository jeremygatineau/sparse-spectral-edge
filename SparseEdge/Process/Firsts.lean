module

public import SparseEdge.Process.Sparse

@[expose] public section


/-! # Retaining least points alongside an arbitrary observation -/

open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Process

variable {Γ X : Type*} [Fintype Γ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {c : X → Γ → Cloud}

omit [Fintype Γ] in
lemma measurable_with_firsts (hc : Continuous c) :
    Measurable fun x => (x, fun r => (c x r).first) := by
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  exact measurable_id.prodMk (Measurable.of_eval fun r => mf.comp ((continuous_apply r).comp hc).measurable)

omit [MeasurableSpace X] [BorelSpace X] in
lemma open_nonempty_clouds (hc : Continuous c) : IsOpen {x | ∀ r, 0 < (c x r).pt 0} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const
    ((Cloud.continuous_pt 0).comp ((continuous_apply r).comp hc))

/-- At a law supported on nonempty clouds, adjoining the least points is
continuous for weak convergence. This includes iterated limits of laws. -/
lemma continuousAt_with_firsts [PolishSpace X] (hc : Continuous c) {ν : ProbabilityMeasure X}
    (full : ∀ᵐ x ∂(ν : Measure X), ∀ r, 0 < (c x r).pt 0) :
    ContinuousAt (fun μ : ProbabilityMeasure X => μ.map (fun x => (x, fun r => (c x r).first))) ν := by
  have pc (r) := (continuous_apply r).comp hc
  refine tendsto_of_subseq_tendsto fun a ha => ⟨id, ?_⟩
  exact tendsto_map_of_open ha (measurable_with_firsts hc) (open_nonempty_clouds hc) (fun x hx =>
    (continuousAt_id.prodMk (continuousAt_pi.2 fun r =>
      ContinuousAt.comp (f := fun x => c x r) (Cloud.first_continuousAt (hx r))
        (pc r).continuousAt)).continuousWithinAt) full

end SparseEdge.MicroLaw.Process
