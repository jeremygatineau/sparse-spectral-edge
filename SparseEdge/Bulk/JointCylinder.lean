module

public import SparseEdge.Bulk.JointSpatial

@[expose] public section


/-! # Joint convergence by finite local observations

Give the record space its usual topology. A family of continuous probes
on the labelled data can detect a further observable locally, even if
the probe family is uncountable. Finite unions of cylinders suffice.
-/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Bulk.JointEdge.Disk

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z E H : Type*} {W : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 650000 in
lemma cylinder {X : ∀ n, Ω n → Z} {Y : Ω' → Z}
    (T : Z → H) (mx : ∀ n, Measurable (T ∘ X n)) (my : Measurable (T ∘ Y))
    (r : Z → E) (c : Continuous r) (u : Z → W → ℝ) (cu : Continuous u)
    (fin : ∀ (I : Type) [Fintype I] (w : I → W), TendstoInDistribution
      (fun n x => (r (X n x),fun i => u (X n x) (w i))) atTop
      (fun y => (r (Y y),fun i => u (Y y) (w i))) P Q)
    (read : ∀ᵐ y ∂Q, Tendsto T (comap (fun z => (r z,u z)) (𝓝 (r (Y y),u (Y y)))) (𝓝 (T (Y y)))) :
    TendstoInDistribution (fun n => T ∘ X n) atTop (T ∘ Y) P Q := by
  classical
  refine ⟨fun n => (mx n).aemeasurable,my.aemeasurable,tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_⟩
  simp only [ProbabilityMeasure.coe_mk,Measure.map_apply my hG.measurableSet]
  let ι := {z : Z // T z ∈ G ∧ Tendsto T (comap (fun y => (r y,u y)) (𝓝 (r z,u z))) (𝓝 (T z))}
  have loc (z : ι) : ∃ (s : Finset W) (A : Set E) (B : W → Set ℝ),
      IsOpen A ∧ (∀ w, IsOpen (B w)) ∧ r z ∈ A ∧ (∀ w, u z w ∈ B w) ∧
      ∀ x, r x ∈ A → (∀ w ∈ s, u x w ∈ B w) → T x ∈ G := by
    obtain ⟨V,hV,sub⟩ := mem_comap.mp (z.property.2 (hG.mem_nhds z.property.1))
    rw [nhds_prod_eq] at hV
    obtain ⟨D,hd,L,hl,p⟩ := mem_prod_iff.mp hV
    rw [nhds_pi,Filter.mem_pi'] at hl
    obtain ⟨s,B,hb,b⟩ := hl
    refine ⟨s,interior D,fun w => interior (B w),isOpen_interior,fun _ => isOpen_interior,
      mem_interior_iff_mem_nhds.mpr hd, fun w => mem_interior_iff_mem_nhds.mpr (hb w),?_⟩
    exact fun x d e => sub (p (a := (r x,u x)) ⟨interior_subset d,b (fun w hw => interior_subset (e w hw))⟩)
  choose s A B oA oB ra ub good using loc
  let D (z : ι) := r ⁻¹' A z ∩ ⋂ w : ↥(s z), (fun x => u x w) ⁻¹' B z w
  have op (z : ι) : IsOpen (D z) := ((oA z).preimage c).inter
    (isOpen_iInter_of_finite fun w => (oB _ _).preimage ((continuous_apply _).comp cu))
  have cover : Q ((T ∘ Y) ⁻¹' G) ≤ Q (Y ⁻¹' ⋃ z, D z) := by
    apply measure_mono_ae
    filter_upwards [read] with y hy h
    let z : ι := ⟨Y y,h,hy⟩
    exact mem_iUnion.mpr ⟨z,ra z,mem_iInter.mpr fun w => ub z w⟩
  refine cover.trans ?_
  rcases isEmpty_or_nonempty ι with hi|hi
  · simp
  obtain ⟨a,ha⟩ := eq_open_union_nat D op
  rw [← ha,preimage_iUnion,measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun m => ?_
  let t (j : Fin (m+1)) := a j
  let K := Σ j : Fin (m+1), ↥(s (t j))
  let U := ⋃ j : Fin (m+1), (Prod.fst : E × (K → ℝ) → E) ⁻¹' A (t j) ∩
    ⋂ w : ↥(s (t j)), (fun p : E × (K → ℝ) => p.2 ⟨j,w⟩) ⁻¹' B (t j) w
  have ho : IsOpen U := isOpen_iUnion fun j => ((oA _).preimage continuous_fst).inter
    (isOpen_iInter_of_finite fun w => (oB _ _).preimage ((continuous_apply _).comp continuous_snd))
  have h := fin K fun i => i.2
  have low := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto ho
  simp only [ProbabilityMeasure.coe_mk] at low
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit ho.measurableSet] at low
  refine le_trans (measure_mono ?_) (low.trans (liminf_le_liminf ?_))
  · intro y hy
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,h.1,mem_iInter.mpr fun w => mem_iInter.mp h.2 w⟩
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) ho.measurableSet,
    Measure.map_apply (mx n) hG.measurableSet]
  apply measure_mono
  intro x hx
  obtain ⟨j,hj,hb⟩ := mem_iUnion.mp hx
  exact good (t j) (X n x) hj (fun w hw => mem_iInter.mp hb ⟨w,hw⟩)

end SparseEdge.Bulk.JointEdge.Disk
