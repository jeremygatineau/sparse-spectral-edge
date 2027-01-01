module

public import SparseEdgeSolution.NoiseSensitivity.Vague
public import SparseEdge.Prediction.Main

@[expose] public section


/-! # The windows of the library as windows

The library stores a window as a configuration of points and lists of overlaps on growing disks. If these are
consistent, they are the points of one window with their overlaps (`toWindow`). -/
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff CompactlySupported NNReal ENNReal
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge
open SparseEdge.Prediction (Consistent OverlapAt inside triples disk disk_open overlap_unique)
open SparseEdge.Bulk.EdgePositive (ListSpace)
open SparseEdge.Bulk.EdgePositive

/-- The windows of the library. -/
abbrev Stored := Bulk.JointEdge.Window

variable {x : Stored}

/-- The positions of the points. -/
def places (x : Stored) : Set ℂ := {z | Limit.points x.2.1 {z} ≠ 0}

lemma places_countable (x : Stored) : (places x).Countable := by
  refine (countable_range fun p : ℕ × ℕ => ((x.2.1 p.1).2 p.2 : ℂ)).mono fun z hz => ?_
  by_contra c
  refine hz ?_
  rw [Limit.points_apply _ (measurableSet_singleton z), tsum_eq_zero_iff]
  exact fun n => Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => c ⟨(n, j), h⟩) _

lemma points_places (x : Stored) : Limit.points x.2.1 (places x)ᶜ = 0 := by
  rw [Limit.points_apply _ (places_countable x).measurableSet.compl, tsum_eq_zero_iff]
  refine fun n => Finset.sum_eq_zero fun j hj => indicator_of_notMem (not_not.2 ?_) _
  change Limit.points x.2.1 {((x.2.1 n).2 j : ℂ)} ≠ 0
  rw [Limit.points_apply _ (measurableSet_singleton _)]
  refine (lt_of_lt_of_le ?_ (le_tsum _ n)).ne'
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) hj)
  simp

/-- In a consistent window each point of a list inside the disk is a place. -/
lemma mem_places (h : Consistent x) {n : ℕ} {i : Fin (x.2.2 n).1} (hi : ‖(x.2.2 n).2.1 i‖ < n) :
    (x.2.2 n).2.1 i ∈ places x := by
  change Limit.points x.2.1 _ ≠ 0
  rw [h.centers n _ hi, sum_apply]
  refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))).ne'
  simp

lemma exists_place (h : Consistent x) {n : ℕ} {z : ℂ} (hz : z ∈ places x) (hn : ‖z‖ < n) :
    ∃ i, (x.2.2 n).2.1 i = z := by
  by_contra! c
  refine hz ((h.centers n z hn).trans ?_)
  simp [Measure.dirac_apply' _ (measurableSet_singleton z), c]

lemma points_one (h : Consistent x) {z : ℂ} (hz : z ∈ places x) : Limit.points x.2.1 {z} = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  obtain ⟨i, rfl⟩ := exists_place h hz hn
  rw [h.centers n _ hn, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem]
    exact fun e => ne (h.distinct n e)
  · simp

/-- The points of a consistent window are its places, each counted once. -/
lemma points_eq (h : Consistent x) : Limit.points x.2.1 = Measure.sum fun z : places x => Measure.dirac (z : ℂ) := by
  have c := places_countable x
  have := c.to_subtype
  refine Measure.ext fun B hB => ?_
  have s := measure_biUnion (μ := Limit.points x.2.1) (c.mono inter_subset_right : (B ∩ places x).Countable)
    (f := fun z => {z}) (fun a _ b _ ne => disjoint_singleton.2 ne) fun z _ => measurableSet_singleton z
  rw [biUnion_of_singleton] at s
  rw [← measure_inter_add_sdiff B c.measurableSet, measure_mono_null (show B \ places x ⊆ (places x)ᶜ from fun z hz => hz.2) (points_places x), add_zero, s,
    Measure.sum_apply _ hB]
  let e : ↥(B ∩ places x) → places x := fun z => ⟨z, z.2.2⟩
  have ie : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun z : places x => (z : ℂ)) h)
  rw [← ie.tsum_eq]
  · refine tsum_congr fun z => ?_
    rw [points_one h z.2.2, Measure.dirac_apply' _ hB, indicator_of_mem z.2.1]; rfl
  · intro z hz
    have : (z : ℂ) ∈ B := by
      by_contra c
      exact hz (by simp [Measure.dirac_apply' _ hB, c])
    exact ⟨⟨z, this, z.2⟩, rfl⟩

open Classical in
/-- The overlap of two places. -/
def overlapOf (x : Stored) (z w : ℂ) : ℂ := if h : ∃ c, OverlapAt x z w c then h.choose else 0

lemma overlap_list (h : Consistent x) {n : ℕ} {i j : Fin (x.2.2 n).1} (hi : ‖(x.2.2 n).2.1 i‖ < n)
    (hj : ‖(x.2.2 n).2.1 j‖ < n) : overlapOf x ((x.2.2 n).2.1 i) ((x.2.2 n).2.1 j) = (x.2.2 n).2.2 i j := by
  classical
  have m : OverlapAt x ((x.2.2 n).2.1 i) ((x.2.2 n).2.1 j) ((x.2.2 n).2.2 i j) := ⟨n, by
    refine Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(i, j), Finset.mem_univ _, rfl⟩, hi, hj⟩⟩
  have e : ∃ c, OverlapAt x ((x.2.2 n).2.1 i) ((x.2.2 n).2.1 j) c := ⟨_, m⟩
  rw [overlapOf, dite_eq_left e]
  exact (overlap_unique h (mem_places h hi) (mem_places h hj)).unique e.choose_spec m

/-- The point masses at all pairs of places with their overlaps. -/
def pairMeasure (x : Stored) : Measure (ℂ × ℂ × ℂ) :=
  Measure.sum fun p : places x × places x => Measure.dirac ((p.1 : ℂ), (p.2 : ℂ), overlapOf x p.1 p.2)

/-- On a disk these are the point masses of the list. -/
lemma pair_restrict (h : Consistent x) (n : ℕ) : (pairMeasure x).restrict (disk n) =
    (∑ i, ∑ j, Measure.dirac ((x.2.2 n).2.1 i, (x.2.2 n).2.1 j, (x.2.2 n).2.2 i j)).restrict (disk n) := by
  classical
  have := (places_countable x).to_subtype
  have mD := (disk_open n).measurableSet
  refine Measure.ext fun B hB => ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, pairMeasure, Measure.sum_apply _ (hB.inter mD)]
  let I := {i : Fin (x.2.2 n).1 // ‖(x.2.2 n).2.1 i‖ < n}
  let e : I × I → places x × places x := fun p => (⟨_, mem_places h p.1.2⟩, ⟨_, mem_places h p.2.2⟩)
  have inj : Function.Injective e := fun p q c => by
    have a := h.distinct n (congrArg (fun u : places x × places x => (u.1 : ℂ)) c)
    have b := h.distinct n (congrArg (fun u : places x × places x => (u.2 : ℂ)) c)
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  rw [← inj.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  · simp only [sum_apply, Measure.dirac_apply' _ (hB.inter mD)]
    let g (i j : Fin (x.2.2 n).1) : ℝ≥0∞ :=
      (B ∩ disk n).indicator 1 ((x.2.2 n).2.1 i, (x.2.2 n).2.1 j, (x.2.2 n).2.2 i j)
    have s (u : Fin (x.2.2 n).1 → ℝ≥0∞) (hu : ∀ i, ¬ ‖(x.2.2 n).2.1 i‖ < n → u i = 0) : ∑ i : I, u i = ∑ i, u i :=
      (Finset.sum_subtype (Finset.univ.filter fun i => ‖(x.2.2 n).2.1 i‖ < n) (by simp) u).symm.trans
        (Finset.sum_filter_of_ne fun i _ ne => not_not.1 fun c => ne (hu i c))
    have eq (p q : I) : (B ∩ disk n).indicator (1 : ℂ × ℂ × ℂ → ℝ≥0∞) (((e (p, q)).1 : ℂ), ((e (p, q)).2 : ℂ),
        overlapOf x (e (p, q)).1 (e (p, q)).2) = g p q := by
      simp only [g, e, overlap_list h p.2 q.2]
    simp only [eq]
    change ∑ p : I, ∑ q : I, g p q = ∑ i, ∑ j, g i j
    rw [← s (fun i => ∑ j, g i j) fun i c => Finset.sum_eq_zero fun j _ =>
      show g i j = 0 from indicator_of_notMem (fun k : _ ∈ B ∩ disk n => c k.2.1) _]
    exact Finset.sum_congr rfl fun p _ => s (g p) fun j c =>
      indicator_of_notMem (fun k : _ ∈ B ∩ disk n => c k.2.2) _
  · rintro ⟨a, b⟩ ne
    have m : ((a : ℂ), (b : ℂ), overlapOf x a b) ∈ B ∩ disk n := by
      by_contra c
      exact ne (by simp only [Measure.dirac_apply' _ (hB.inter mD)]; exact indicator_of_notMem c _)
    obtain ⟨i, hi⟩ := exists_place h a.2 m.2.1
    obtain ⟨j, hj⟩ := exists_place h b.2 m.2.2
    exact ⟨(⟨i, by rw [hi]; exact m.2.1⟩, ⟨j, by rw [hj]; exact m.2.2⟩), Prod.ext (Subtype.ext hi) (Subtype.ext hj)⟩

lemma pair_finite (h : Consistent x) : IsLocallyFiniteMeasure (pairMeasure x) := ⟨fun t => by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖t.1‖ ‖t.2.1‖)
  refine ⟨disk n, (disk_open n).mem_nhds ⟨(le_max_left _ _).trans_lt hn, (le_max_right _ _).trans_lt hn⟩, ?_⟩
  rw [← Measure.restrict_apply_self, pair_restrict h n]
  exact measure_lt_top _ _⟩

/-- The integral of a function with support in the disk is a sum over the list. -/
lemma pair_integral (h : Consistent x) {n : ℕ} {f : ℂ × ℂ × ℂ → ℝ} (hf : ∀ t, f t ≠ 0 → t ∈ disk n) :
    ∫ t, f t ∂pairMeasure x = ∑ i, ∑ j, f ((x.2.2 n).2.1 i, (x.2.2 n).2.1 j, (x.2.2 n).2.2 i j) := by
  have z : ∀ t ∉ disk n, f t = 0 := fun t c => not_not.1 fun k => c (hf t k)
  have int (m : ℂ × ℂ × ℂ) : Integrable f (Measure.dirac m) := integrable_dirac (by finiteness)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z, pair_restrict h n,
    setIntegral_eq_integral_of_forall_compl_eq_zero z, integral_finsetSum_measure fun i _ =>
      integrable_finsetSum_measure.2 fun j _ => int _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun j _ => int _]
  simp only [integral_dirac]

/-! ### The window of a stored window -/

/-- The empty window. -/
def empty : Window := ⟨(0, 0), inferInstance, inferInstance⟩

lemma stored_finite (x : Stored) : IsLocallyFiniteMeasure (Limit.points x.2.1) := by
  have := Limit.points_finite x.2.1; infer_instance

open Classical in
/-- A stored window as a window. -/
def toWindow : Field → Stored → Window
  | .real, x => ⟨(Limit.points x.2.1, 0), stored_finite x, inferInstance⟩
  | .complex, x => if h : Consistent x then ⟨(Limit.points x.2.1, pairMeasure x), stored_finite x, pair_finite h⟩ else empty

/-- What is needed from a stored window. -/
def Good : Field → Stored → Prop
  | .real, _ => True
  | .complex, x => Consistent x

lemma toWindow_complex (h : Consistent x) :
    toWindow .complex x = ⟨(Limit.points x.2.1, pairMeasure x), stored_finite x, pair_finite h⟩ := dite_eq_left h

lemma toWindow_fst {K : Field} (h : Good K x) : (toWindow K x).1.1 = Limit.points x.2.1 := by
  cases K
  · rfl
  · rw [toWindow_complex h]

lemma toWindow_mem {K : Field} (h : Good K x) : toWindow K x ∈ configurations K := by
  cases K
  · refine ⟨Σ n : ℕ, Fin (x.2.1 n).1, inferInstance, fun p => (x.2.1 p.1).2 p.2, fun _ _ => 0, ?_, rfl⟩
    change Limit.points x.2.1 = _
    refine Measure.ext fun B hB => ?_
    rw [Limit.points_apply _ hB, Measure.sum_apply _ hB,
      tsum_sigma (fun n (j : Fin (x.2.1 n).1) => (Measure.dirac ((x.2.1 n).2 j : ℂ)) B)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => (Measure.dirac_apply' _ hB).symm
  · have := (places_countable x).to_subtype
    refine ⟨places x, inferInstance, fun z => z, fun z w => overlapOf x z w, ?_, ?_⟩
    · rw [toWindow_complex h]; exact points_eq h
    · rw [toWindow_complex h]; rfl

lemma toWindow_simple (h : Consistent x) (a : ℂ) : (toWindow .complex x).1.1 {a} ≤ 1 := by
  rw [toWindow_complex h]
  by_cases c : a ∈ places x
  · exact (points_one h c).le
  · exact (not_not.1 c).le.trans zero_le_one

end SparseEdge.NoiseSensitivity
