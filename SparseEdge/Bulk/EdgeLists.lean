module

public import SparseEdge.Bulk.EdgeListsTight

@[expose] public section


/-! # A common law of matched circular Ginibre lists on countably many disks

The choice of ordering is used only for compactness. All finite joint
observations invariant under simultaneous relabelling have the canonical
full-sequence laws. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Bulk.EdgeLists
open MicroLaw Eigen Limit Limit.WindowPencil EdgeCanonical EdgePositive

variable {I : Type} [Countable I] (R : I → ℝ) (hr : ∀ i, 0 < R i) (hc : ∀ i, Clear (R i))

def chosen := (extract R hr hc).choose

theorem chosen_subseq : ∃ s : ℕ → ℕ, StrictMono s ∧
    Tendsto (joint R ∘ s) atTop (𝓝 (chosen R hr hc)) :=
  (extract R hr hc).choose_spec

variable {J : Type} [Fintype J] (D : J → TestData) (idx : J → I)

def observe (x : I → ListSpace) (j : J) := (D j).g (x (idx j)).1 (x (idx j)).2

omit [Countable I] [Fintype J] in
lemma continuous_observe : Continuous (observe D idx) := by
  refine continuous_pi fun j => ?_
  have c : Continuous (fun x : ListSpace => (D j).g x.1 x.2) := continuous_sigma (D j).cont
  exact c.comp (continuous_apply (idx j))

lemma observed (same : ∀ j, (D j).R = R (idx j)) (m : ℕ) :
    (joint R m).map (observe D idx) = vectorLaw D m := by
  apply Subtype.ext
  change ((law m).map (lists R m)).map (observe D idx) = (law m).map (vector D m)
  rw [Measure.map_map (continuous_observe D idx).measurable (measurable_lists R m)]
  congr 1
  funext g j
  change (D j).g (read (R (idx j)) (window m g)).1 (read (R (idx j)) (window m g)).2 = _
  rw [← same j]
  rfl

/-- All finite families of canonical tests, allowing repeated indices. -/
theorem test_law (same : ∀ j, (D j).R = R (idx j)) :
    (chosen R hr hc).map (observe D idx) = limitLaw D := by
  obtain ⟨s,hs,h⟩ := chosen_subseq R hr hc
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_observe D idx)
  have u := (converge D).tendsto.comp hs.tendsto_atTop
  have e : (⟨(limitLaw D : Measure (J → ℝ)).map id, by infer_instance⟩ : ProbabilityMeasure (J → ℝ)) =
      limitLaw D := Subtype.ext Measure.map_id
  rw [e] at u
  change Tendsto (vectorLaw D ∘ s) atTop (𝓝 (limitLaw D)) at u
  exact tendsto_nhds_unique (t.congr fun n => observed R D idx same (s n)) u

omit [Countable I] in
lemma marginal (i : I) (m : ℕ) :
    (joint R m).map (fun x => x i) = diskLaw (R i) m := by
  apply Subtype.ext
  change ((law m).map (lists R m)).map (fun x => x i) = _
  rw [Measure.map_map (measurable_pi_apply i) (measurable_lists R m)]
  rfl

/-- The disintegration concerns only the actual canonical finite-matrix
laws. No joint conditional independence between windows is required. -/
theorem positive (bd : ∀ i, ∀ᶠ m in atTop, FiniteLaw m (R i) (diskLaw (R i) m)) :
    ∀ᵐ x ∂(chosen R hr hc : Measure (I → ListSpace)), ∀ i : I,
      ∀ j, 0 < ((x i).2.2 j j).re := by
  obtain ⟨s,hs,h⟩ := chosen_subseq R hr hc
  refine ae_all_iff.mpr fun i => ?_
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_apply i)
  have u : Tendsto (diskLaw (R i) ∘ s) atTop (𝓝 ((chosen R hr hc).map (fun x => x i))) :=
    t.congr fun n => marginal R i (s n)
  have p := EdgePositive.positive (hr i) (hs.tendsto_atTop.eventually (eventually_gt_atTop 0))
    (hs.tendsto_atTop.eventually (bd i)) u
  rw [ProbabilityMeasure.toMeasure_map] at p
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable p

end SparseEdge.Bulk.EdgeLists
