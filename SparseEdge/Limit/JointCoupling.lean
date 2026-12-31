module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import SparseEdge.Radius.Mixture

@[expose] public section


/-! # Identifying a joint limit from overlapping marginals

If (X,H) and (X,P) converge and P is measurable in the limiting X, there is
only one possible coupling. No continuity of the recovery map is required. -/

open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Limit

private lemma tight_range {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure E) : Measure E) | ρ ∈ Set.range μ} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure
    (h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed))

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private def observe (y : ℝ × X × ℝ) : X × ℝ := (y.2.1,y.1)

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_observe : Continuous (observe (X := X)) :=
  (continuous_fst.comp continuous_snd).prodMk continuous_fst

private lemma coupling_unique {μ ν : ProbabilityMeasure (ℝ × X × ℝ)}
    (hs : μ.map Prod.snd = ν.map Prod.snd) (hp : μ.map observe = ν.map observe)
    {f : X → ℝ} (mf : Measurable f)
    (recover : ∀ᵐ y ∂(ν.map observe : Measure (X × ℝ)), y.2 = f y.1) : μ = ν := by
  let lift (y : X × ℝ) := (f y.1,y)
  have ml : Measurable lift := (mf.comp measurable_fst).prodMk measurable_id
  have eq (ρ : ProbabilityMeasure (ℝ × X × ℝ)) (h : ρ.map observe = ν.map observe) :
      (ρ.map Prod.snd).map lift = ρ := by
    have a := recover
    rw [← h] at a
    have r := (ae_map_iff continuous_observe.measurable.aemeasurable
      (measurableSet_eq_fun measurable_snd (mf.comp measurable_fst))).1 a
    refine Subtype.ext ((Measure.map_map ml measurable_snd).trans ?_)
    exact (Measure.map_congr (f := lift ∘ Prod.snd) (g := id) (r.mono fun y hy => Prod.ext hy.symm rfl)).trans Measure.map_id
  exact (eq μ hp).symm.trans ((congrArg (fun ρ => ρ.map lift) hs).trans (eq ν rfl))

/-- Two convergent overlapping marginals determine joint convergence when the
first scalar can be read off the shared coordinate in the limit. -/
theorem tendsto_of_recovery {μ : ℕ → ProbabilityMeasure (ℝ × X × ℝ)} {ν : ProbabilityMeasure (ℝ × X × ℝ)}
    (hs : Tendsto (fun n => (μ n).map Prod.snd) atTop (𝓝 (ν.map Prod.snd)))
    (hp : Tendsto (fun n => (μ n).map (fun y => (y.2.1,y.1))) atTop (𝓝 (ν.map fun y => (y.2.1,y.1))))
    {f : X → ℝ} (mf : Measurable f)
    (recover : ∀ᵐ y ∂(ν.map (fun y => (y.2.1,y.1)) : Measure (X × ℝ)), y.2 = f y.1) :
    Tendsto μ atTop (𝓝 ν) := by
  have hf : Tendsto (fun n => (μ n).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)) := by
    have e (ρ : ProbabilityMeasure (ℝ × X × ℝ)) :
        (ρ.map observe).map Prod.snd = ρ.map Prod.fst :=
      Subtype.ext (Measure.map_map measurable_snd continuous_observe.measurable)
    simp_rw [← e]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_snd
  have comp : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (.prodMk ((tight_range hf).subset ?_)
      ((tight_range hs).subset ?_))
    · rintro _ ⟨_, ⟨_, ⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_, ⟨n,rfl⟩,rfl⟩
    · rintro _ ⟨_, ⟨_, ⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_, ⟨n,rfl⟩,rfl⟩
  refine tendsto_of_subseq_tendsto fun s ts => ?_
  obtain ⟨ρ, -, t, ht, lim⟩ := comp.tendsto_subseq (x := μ ∘ s)
    (fun i => subset_closure (Set.mem_range_self _))
  have sub := ts.comp ht.tendsto_atTop
  have eq : ρ = ν := coupling_unique
    (tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_snd)
      (hs.comp sub))
    (tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_observe)
      (hp.comp sub)) mf recover
  exact ⟨t, eq ▸ lim⟩

end SparseEdge.Limit
