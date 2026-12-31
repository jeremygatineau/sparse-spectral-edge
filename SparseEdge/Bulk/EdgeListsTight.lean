module

public import SparseEdge.Bulk.EdgeListsCompact

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Bulk.EdgeLists
open MicroLaw Eigen Limit Limit.WindowPencil EdgeCanonical EdgePositive

open scoped ENNReal

def diskLaw (R : ℝ) (m : ℕ) : ProbabilityMeasure ListSpace :=
  ⟨(law m).map (fun g => read R (window m g)),inferInstance⟩

theorem disk_tight {R : ℝ} (hr : 0 < R) (hc : Clear R) :
    IsTightMeasureSet (range fun m => (diskLaw R m : Measure ListSpace)) := by
  refine tight_range fun ε hε => ?_
  obtain ⟨r,M,δ,K,h,lt,hd,b⟩ := good hr hc tendsto_id ε hε
  obtain ⟨C,c,u⟩ := compact_good (M := M) K h lt hd
  refine ⟨C,c,b.mono fun n hn => ?_⟩
  change ((law n).map (fun g => read R (window n g))).real Cᶜ ≤ ε
  rw [map_measureReal_apply (measurable_read R n) c.measurableSet.compl]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  exact fun g hg hx => hg (u _ hx)

variable {I : Type} [Countable I] (R : I → ℝ)

def lists (m : ℕ) (g : Index m → ℝ) (i : I) := read (R i) (window m g)

omit [Countable I] in
lemma measurable_lists (m : ℕ) : Measurable (lists R m) :=
  measurable_pi_iff.mpr fun i => measurable_read (R i) m

def joint (m : ℕ) : ProbabilityMeasure (I → ListSpace) :=
  ⟨(law m).map (lists R m),inferInstance⟩

theorem joint_tight (hr : ∀ i, 0 < R i) (hc : ∀ i, Clear (R i)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (I → ListSpace)) : Measure (I → ListSpace)) |
      μ ∈ range (joint R)} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,b⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  choose K c u using fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (disk_tight (hr i) (hc i)) (δ i) (hδ i)
  refine ⟨univ.pi K,isCompact_univ_pi c,?_⟩
  rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
  change (law m).map (lists R m) (univ.pi K)ᶜ ≤ ε
  rw [Measure.map_apply (measurable_lists R m) (isCompact_univ_pi c).measurableSet.compl]
  calc
    _ ≤ law m (⋃ i, {g | lists R m g i ∉ K i}) := measure_mono fun g hg => by
      by_contra h
      simp only [mem_iUnion,mem_ofPred_eq,not_exists,not_not] at h
      exact hg fun i _ => h i
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' i, δ i := tsum_le_tsum fun i => by
      have t := u i _ ⟨m,rfl⟩
      change (law m).map (fun g => read (R i) (window m g)) (K i)ᶜ ≤ δ i at t
      rw [Measure.map_apply (measurable_read _ _) (c i).measurableSet.compl] at t
      exact t
    _ ≤ ε := b.le

theorem extract (hr : ∀ i, 0 < R i) (hc : ∀ i, Clear (R i)) :
    ∃ ν : ProbabilityMeasure (I → ListSpace), ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (joint R ∘ s) atTop (𝓝 ν) := by
  obtain ⟨ν,_,s,hs,h⟩ := (isCompact_closure_of_isTightMeasureSet (joint_tight R hr hc)).tendsto_subseq
    (x := joint R) fun n => subset_closure (mem_range_self n)
  exact ⟨ν,s,hs,h⟩

end SparseEdge.Bulk.EdgeLists
