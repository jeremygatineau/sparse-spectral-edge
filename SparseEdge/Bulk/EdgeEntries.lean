module

public import SparseEdge.Bulk.EdgeMarks

@[expose] public section


/-! # Tightness of all entries and simplicity of the limit

The bound is simultaneous over a whole disk, including its diagonal.
No independence between pencils or between marks is needed. -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMarks
open Eigen Assembly Limit Limit.WindowPencil EdgeCanonical EdgePositive MicroLaw EdgeCompare Perron Own

theorem entries {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → WindowPencil} {R : ℝ}
    (h : Probable P X R) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, (P n).real {ω | ∃ x ∈ (X n ω).inside R,
      ∃ y ∈ (X n ω).inside R, B < ‖(X n ω).mark x y‖} ≤ ε := by
  obtain ⟨r,M,δ,K,hr,lt,hd,g⟩ := h ε he
  obtain ⟨C,hC,b⟩ := EdgeLists.compact_good (M := M) K hr lt hd
  have c : Continuous (fun x : ListSpace => ‖x.2.2‖) := continuous_sigma fun _ => continuous_snd.norm
  obtain ⟨B,hB⟩ := (hC.image c).isBounded.exists_norm_le
  refine ⟨|B|,abs_nonneg _,g.mono fun n hn => (measureReal_mono ?_).trans hn⟩
  rintro ω ⟨x,hx,y,hy,l⟩ good
  rw [diskList_eq] at hx hy
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
  let u := EdgeLists.read R (X n ω)
  have a : ‖‖u.2.2‖‖ ≤ B := hB _ ⟨_,b _ good,rfl⟩
  rw [norm_norm] at a
  exact l.not_ge ((norm_le_pi_norm (u.2.2 i) j).trans ((norm_le_pi_norm u.2.2 i).trans (a.trans (le_abs_self B))))

def near (δ : ℝ) : Set ListSpace := {x | ∃ i j, i ≠ j ∧ dist (x.2.1 i) (x.2.1 j) < δ}

lemma near_open (δ : ℝ) : IsOpen (near δ) := by
  apply isOpen_sigma_iff.mpr
  intro k
  change IsOpen {x : (Fin k → ℂ) × (Fin k → Fin k → ℂ) | ∃ i j, i ≠ j ∧ dist (x.1 i) (x.1 j) < δ}
  simp only [Set.ofPred_exists]
  refine isOpen_iUnion fun i => isOpen_iUnion fun j => ?_
  by_cases h : i = j
  · simp [h]
  simp only [h,ne_eq,not_false_eq_true,true_and]
  exact isOpen_lt (by fun_prop) continuous_const

theorem simple (D : Disks) :
    ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i, Function.Injective (x i).2.1 := by
  obtain ⟨s,hs,h⟩ := EdgeLists.chosen_subseq D.R D.pos D.clear
  refine ae_all_iff.mpr fun i => ?_
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_apply i)
  have u : Tendsto (EdgeLists.diskLaw (D.R i) ∘ s) atTop (𝓝 ((circularLaw D).map (fun x => x i))) :=
    t.congr fun n => EdgeLists.marginal D.R i (s n)
  suffices h : ∀ᵐ x ∂((circularLaw D : Measure Lists).map (fun y => y i)), Function.Injective x.2.1 from
    ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  let bad := {x : ListSpace | ¬Function.Injective x.2.1}
  have b (ε : ℝ) (he : 0 < ε) :
      ((circularLaw D : Measure Lists).map (fun x => x i)) bad ≤ ENNReal.ofReal ε := by
    obtain ⟨r,M,δ,K,_,_,hd,hg⟩ := good (D.pos i) (D.clear i) hs.tendsto_atTop ε he
    have sub : bad ⊆ near δ := by
      intro x hx
      change ¬Function.Injective x.2.1 at hx
      unfold Function.Injective at hx
      push Not at hx
      obtain ⟨a,b,e,ne⟩ := hx
      exact ⟨a,b,ne,by rwa [e,dist_self]⟩
    refine (measure_mono sub).trans
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto u (near_open δ)).trans
        (liminf_le_of_le (by isBoundedDefault) ?_))
    intro c hc
    obtain ⟨n,hn,hc'⟩ := (hg.and hc).exists
    refine hc'.trans ?_
    change ((law (s n)).map (fun g => EdgeLists.read (D.R i) (window (s n) g))) (near δ) ≤ _
    rw [Measure.map_apply (EdgeLists.measurable_read _ _) (near_open δ).measurableSet,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono ?_).trans hn
    rintro g hnear ⟨_,_,k,_,w,roots,_,sep⟩
    obtain ⟨e,he⟩ := EdgeLists.reorder roots
    change EdgeLists.read (D.R i) (window (s n) g) ∈ near δ at hnear
    rw [he] at hnear
    obtain ⟨a,b,ne,lt⟩ := hnear
    exact lt.not_ge (sep _ _ (e.injective.ne ne))
  have l := ENNReal.tendsto_ofReal (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [ENNReal.ofReal_zero] at l
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp (ge_of_tendsto l (eventually_mem_nhdsWithin.mono fun ε he => b ε he)))

end SparseEdge.Bulk.EdgeMarks
