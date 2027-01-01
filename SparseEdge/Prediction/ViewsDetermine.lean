module

public import SparseEdge.Prediction.WindowsGaussian
public import SparseEdge.Bulk.EdgeEntries

@[expose] public section


/-! # The views determine the points and their overlaps

A window stores its point configuration and, for each n, a list of the points z_i in a disk of radius R_n > n with the
matrix O of their overlaps. Views read the configuration, and the triples (z_i,z_j,O_ij) of the n-th list with |z_i| < n
and |z_j| < n (`inside`).

There are countably many own views such that two windows with the same readings have the same configuration and the same
finite multiset `inside n` for all n (`views_determine`). This holds for all windows. If the points in a list are
distinct, equal multisets give a bijection of the points which matches all positions and overlaps (`relabelling`).

In a general window the lists and the configuration are not related. In the limiting law of the Gaussian copies at a
nonreal direction the points of each list are almost surely distinct, all lists agree on common disks, and their points
are the points of the configuration (`coupled_consistent`). The window is then a set of points with one matrix of
overlaps indexed by them (`overlap_unique`). -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open Bulk.EdgePositive (ListSpace)
open MicroLaw Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Limit Eigen Limit.WindowPencil

local instance : BorelSpace Window := Prod.borelSpace

/-! ### Atoms -/

/-- Smooth functions supported in an open set determine the masses of its points. -/
private lemma atom {μ ν : Measure ℂ} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ f, Test f → (∀ z, f z ≠ 0 → z ∈ U) → ∫ z, f z ∂μ = ∫ z, f z ∂ν) {z : ℂ} (hz : z ∈ U) : μ {z} = ν {z} := by
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hU z hz
  let b (k : ℕ) : ContDiffBump z := ⟨r/(k+1)/2, r/(k+1), by positivity, half_lt_self (by positivity)⟩
  have le (k : ℕ) : r/((k:ℝ)+1) ≤ r := div_le_self r0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have lim (ρ : Measure ℂ) [IsLocallyFiniteMeasure ρ] : Tendsto (fun k => ∫ w, b k w ∂ρ) atTop (𝓝 (ρ.real {z})) := by
    rw [← integral_indicator_one (measurableSet_singleton z)]
    refine tendsto_integral_of_dominated_convergence ((closedBall z r).indicator 1)
      (fun k => (b k).continuous.aestronglyMeasurable)
      ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (integrableOn_const (isCompact_closedBall z r).measure_lt_top.ne)) (fun k => .of_forall fun w => ?_)
      (.of_forall fun w => ?_)
    · rw [Real.norm_of_nonneg (b k).nonneg]
      by_cases hw : w ∈ closedBall z r
      · simpa [hw] using (b k).le_one
      · rw [indicator_of_notMem hw, (b k).zero_of_le_dist ((le k).trans (not_le.1 hw).le)]
    · by_cases e : w = z
      · subst e
        refine tendsto_const_nhds.congr fun k => ?_
        rw [(b k).one_of_mem_closedBall (mem_closedBall_self (b k).rIn_pos.le)]
        simp
      · rw [indicator_of_notMem (by simpa using e)]
        refine tendsto_const_nhds.congr' ?_
        have t : Tendsto (fun k : ℕ => r/((k:ℝ)+1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        filter_upwards [t.eventually_lt_const (dist_pos.2 e)] with k hk
        exact ((b k).zero_of_le_dist hk.le).symm
  have e := tendsto_nhds_unique ((lim μ).congr fun k => h _ ⟨(b k).contDiff, (b k).hasCompactSupport⟩ fun w hw =>
    hr (mem_ball.2 ((not_le.1 fun c => hw ((b k).zero_of_le_dist c)).trans_le (le k)))) (lim ν)
  exact (ENNReal.toReal_eq_toReal_iff' isCompact_singleton.measure_lt_top.ne isCompact_singleton.measure_lt_top.ne).1 e

/-- The measure of a configuration is determined by the masses of the points. -/
private lemma points_ext {x y : Configuration} (h : ∀ z, points x {z} = points y {z}) : points x = points y := by
  let A (x : Configuration) : Set ℂ := range fun p : ℕ × ℕ => ((x p.1).2 p.2 : ℂ)
  have cA x : (A x).Countable := countable_range _
  have null (x : Configuration) {B : Set ℂ} (hB : MeasurableSet B) (d : Disjoint (A x) B) : points x B = 0 := by
    rw [points_apply x hB, tsum_eq_zero_iff]
    exact fun n => Finset.sum_eq_zero fun j _ => indicator_of_notMem (disjoint_left.1 d ⟨(n, j), rfl⟩) _
  have c := (cA x).union (cA y)
  refine Measure.ext fun B hB => ?_
  have e (w : Configuration) (hw : A w ⊆ A x ∪ A y) : points w B = ∑' z : ↥(B ∩ (A x ∪ A y)), points w {(z:ℂ)} := by
    have s := measure_biUnion (μ := points w) (c.mono inter_subset_right : (B ∩ (A x ∪ A y)).Countable)
      (f := fun z => {z}) (fun a _ b _ ne => disjoint_singleton.2 ne) fun z _ => measurableSet_singleton z
    rw [biUnion_of_singleton] at s
    rw [← s, ← measure_inter_add_sdiff B c.measurableSet, null w (hB.diff c.measurableSet), add_zero]
    exact disjoint_left.2 fun z hz hz' => hz'.2 (hw hz)
  rw [e x subset_union_left, e y subset_union_right]
  exact tsum_congr fun z => h z

/-- Continuous functions supported in an open set determine the part of a finite multiset in this set. -/
private lemma multiset_ext {E : Type*} [MetricSpace E] [ProperSpace E] {s t : Multiset E} {U : Set E} (hU : IsOpen U)
    [DecidablePred (· ∈ U)] (h : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ e, f e ≠ 0 → e ∈ U) →
      (s.map f).sum = (t.map f).sum) : s.filter (· ∈ U) = t.filter (· ∈ U) := by
  classical
  refine Multiset.ext.2 fun p => ?_
  by_cases hp : p ∈ U
  · rw [Multiset.count_filter_of_pos hp, Multiset.count_filter_of_pos hp]
    have fin : (((s+t).toFinset.erase p : Finset E) : Set E)ᶜ ∈ 𝓝 p :=
      (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds
      (by simp)
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hp) fin)
    let f (e : E) : ℝ := max 0 (1-dist e p/r)
    have pos e (he : f e ≠ 0) : e ∈ ball p r := by
      by_contra c
      exact he (max_eq_left (sub_nonpos.2 ((one_le_div r0).2 (not_lt.1 c))))
    have count (u : Multiset E) (hu : u ≤ s+t) : (u.map f).sum = u.count p := by
      have e : u.map f = u.map fun e => if p = e then 1 else 0 := Multiset.map_congr rfl fun e he => by
        by_cases c : p = e
        · simp [f, c]
        · rw [ite_eq_right c]
          by_contra n
          exact (hr (pos e n)).2 (by simpa [Ne.symm c] using Multiset.mem_of_le hu he)
      rw [e]
      clear e hu
      induction u using Multiset.induction with
      | empty => simp
      | cons a u ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]; split_ifs <;> simp [add_comm]
    have z := h f (by fun_prop) (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r) fun e he =>
      ball_subset_closedBall (pos e he)) fun e he => (hr (pos e he)).1
    rw [count s (Multiset.le_add_right s t), count t (Multiset.le_add_left t s)] at z
    exact_mod_cast z
  · rw [Multiset.count_filter_of_neg hp, Multiset.count_filter_of_neg hp]

/-! ### What the views read -/

/-- The triples (z_i,z_j,O_ij) of a list. -/
def triples (x : ListSpace) : Multiset PairParam :=
  (Finset.univ : Finset (Fin x.1 × Fin x.1)).val.map fun p => (x.2.1 p.1, x.2.1 p.2, x.2.2 p.1 p.2)

/-- The triples with both points in the open disk of radius n. -/
def disk (n : ℕ) : Set PairParam := {t | ‖t.1‖ < n ∧ ‖t.2.1‖ < n}

open Classical in
/-- The triples of the n-th list with both points in the open disk of radius n. -/
def inside (n : ℕ) (x : Window) : Multiset PairParam := (triples (x.2.2 n)).filter (· ∈ disk n)

lemma disk_open (n : ℕ) : IsOpen (disk n) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.fst.norm continuous_const)

private lemma readPair_triples (f : PairParam → ℝ) (x : ListSpace) : readPair f 0 x = ((triples x).map f).sum := by
  simp only [readPair, triples, add_zero, Multiset.map_map, Function.comp_def]
  exact (Fintype.sum_prod_type fun p : Fin x.1 × Fin x.1 => f (x.2.1 p.1, x.2.1 p.2, x.2.2 p.1 p.2)).symm

private lemma disk_spatial {f : PairParam → ℝ} {n m : ℕ} (le : n ≤ m) (h : ∀ t, f t ≠ 0 → t ∈ disk n) : Spatial f m :=
  fun x y z a => ⟨(h (x, y, z) a).1.le.trans (by exact_mod_cast le), (h (x, y, z) a).2.le.trans (by exact_mod_cast le)⟩

private lemma index_nat (n : ℕ) : index n 0 = n := by simp [index]

private lemma own_shift (d p : ℝ) : shift d true p = 0 := by simp [shift]

/-- **Countably many own views determine the configuration and the triples.** For all windows x and y: if the readings
are equal, then x and y have the same point measure and, for every n, the same triples (z_i,z_j,O_ij) with |z_i| < n and
|z_j| < n. -/
theorem views_determine (d p : ℝ) : ∃ (J : Type) (_ : Countable J) (q : J → View), (∀ j, OwnView (q j)) ∧
    ∀ x y : Window, (∀ j, (q j).read d p x = (q j).read d p y) →
      points x.2.1 = points y.2.1 ∧ ∀ n, inside n x = inside n y := by
  obtain ⟨T, sub, cT, hT⟩ := TopologicalSpace.isOpen_biUnion_countable {q : View | OwnView q}
    (fun q => {w : Window × Window | q.read d p w.1 ≠ q.read d p w.2}) fun q _ =>
      isOpen_ne_fun ((q.continuous d p).comp continuous_fst) ((q.continuous d p).comp continuous_snd)
  refine ⟨T, cT.to_subtype, Subtype.val, fun j => sub j.2, fun x y h => ?_⟩
  have all (q : View) (hq : OwnView q) : q.read d p x = q.read d p y := by
    by_contra c
    have m : (x, y) ∈ ⋃ q ∈ {q : View | OwnView q}, {w : Window × Window | q.read d p w.1 ≠ q.read d p w.2} :=
      mem_biUnion hq c
    rw [← hT] at m
    obtain ⟨q, hq, ne⟩ := mem_iUnion₂.1 m
    exact ne (h ⟨q, hq⟩)
  classical
  refine ⟨points_ext fun z => atom isOpen_univ (fun f tf _ => ?_) (mem_univ z), fun n => ?_⟩
  · simpa [View.read, own_shift] using all (.zero f tf true) rfl
  · refine multiset_ext (disk_open n) fun f cf sf hf => ?_
    have a := all (.mark f cf n ⟨sf, disk_spatial le_rfl hf⟩ true) rfl
    simpa only [View.read, translated, own_shift, index_nat, readPair_triples] using a

/-- **Equal triples give a relabelling.** If the points of both lists in the disk of radius n are distinct, then there
is a bijection of these points which matches all positions and all overlaps. -/
theorem relabelling {x y : Window} {n : ℕ} (h : inside n x = inside n y)
    (dx : ∀ i j, ‖(x.2.2 n).2.1 i‖ < n → (x.2.2 n).2.1 i = (x.2.2 n).2.1 j → i = j)
    (dy : ∀ i j, ‖(y.2.2 n).2.1 i‖ < n → (y.2.2 n).2.1 i = (y.2.2 n).2.1 j → i = j) :
    ∃ σ : {i // ‖(x.2.2 n).2.1 i‖ < n} ≃ {i // ‖(y.2.2 n).2.1 i‖ < n}, ∀ i j,
      (y.2.2 n).2.1 (σ i) = (x.2.2 n).2.1 i ∧ (y.2.2 n).2.2 (σ i) (σ j) = (x.2.2 n).2.2 i j := by
  classical
  have go {x y : Window} (h : inside n x = inside n y) (i j) (hi : ‖(x.2.2 n).2.1 i‖ < n) (hj : ‖(x.2.2 n).2.1 j‖ < n) :
      ∃ k l, (y.2.2 n).2.1 k = (x.2.2 n).2.1 i ∧ (y.2.2 n).2.1 l = (x.2.2 n).2.1 j ∧
        (y.2.2 n).2.2 k l = (x.2.2 n).2.2 i j := by
    have m : ((x.2.2 n).2.1 i, (x.2.2 n).2.1 j, (x.2.2 n).2.2 i j) ∈ inside n x :=
      Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(i, j), Finset.mem_univ _, rfl⟩, hi, hj⟩
    rw [h] at m
    obtain ⟨⟨k, l⟩, _, e⟩ := Multiset.mem_map.1 (Multiset.mem_filter.1 m).1
    simp only [Prod.mk.injEq] at e
    exact ⟨k, l, e⟩
  have one {x y : Window} (h : inside n x = inside n y) (i : {i // ‖(x.2.2 n).2.1 i‖ < n}) :
      ∃ k : {i // ‖(y.2.2 n).2.1 i‖ < n}, (y.2.2 n).2.1 k = (x.2.2 n).2.1 i := by
    obtain ⟨k, _, e, _⟩ := go h i i i.2 i.2
    exact ⟨⟨k, by rw [e]; exact i.2⟩, e⟩
  choose s hs using one h
  choose t ht using one h.symm
  refine ⟨⟨s, t, fun i => Subtype.ext (dx _ _ (t (s i)).2 ((ht _).trans (hs i))), fun i =>
    Subtype.ext (dy _ _ (s (t i)).2 ((hs _).trans (ht i)))⟩, fun i j => ⟨hs i, ?_⟩⟩
  obtain ⟨k, l, ek, el, e⟩ := go h i j i.2 j.2
  rw [← e]
  exact congrArg₂ (y.2.2 n).2.2 (dy _ _ (s i).2 ((hs i).trans ek.symm)) (dy _ _ (s j).2 ((hs j).trans el.symm))

/-! ### The limiting windows -/

open Classical in
/-- A window which consists of distinct points with one matrix of overlaps: the points of each list are distinct, a list
agrees with every larger one on its disk, and its points are the points of the configuration. -/
structure Consistent (x : Window) : Prop where
  distinct : ∀ n, Function.Injective (x.2.2 n).2.1
  nested : ∀ n m, n ≤ m → (triples (x.2.2 m)).filter (· ∈ disk n) = inside n x
  centers : ∀ (n : ℕ) (z : ℂ), ‖z‖ < n → points x.2.1 {z} = (∑ i, Measure.dirac ((x.2.2 n).2.1 i)) {z}

/-- In some list the points at z and w have the overlap c. By definition it depends only on the multisets `inside`. -/
def OverlapAt (x : Window) (z w c : ℂ) : Prop := ∃ n, (z, w, c) ∈ inside n x

/-- **One matrix of overlaps.** In a consistent window any two points of the configuration have exactly one overlap. -/
theorem overlap_unique {x : Window} (h : Consistent x) {z w : ℂ} (hz : points x.2.1 {z} ≠ 0)
    (hw : points x.2.1 {w} ≠ 0) : ∃! c, OverlapAt x z w c := by
  classical
  have ex {n : ℕ} {z : ℂ} (hn : ‖z‖ < n) (hz : points x.2.1 {z} ≠ 0) : ∃ i, (x.2.2 n).2.1 i = z := by
    by_contra! c
    refine hz ((h.centers n z hn).trans ?_)
    simp [Measure.dirac_apply' _ (measurableSet_singleton z), c]
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖w‖)
  have nz := (le_max_left _ _).trans_lt hn
  have nw := (le_max_right _ _).trans_lt hn
  obtain ⟨i, rfl⟩ := ex nz hz
  obtain ⟨j, rfl⟩ := ex nw hw
  refine ⟨(x.2.2 n).2.2 i j, ⟨n, Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(i, j), Finset.mem_univ _, rfl⟩,
    nz, nw⟩⟩, ?_⟩
  rintro c ⟨m, hm⟩
  have a : (_, _, c) ∈ triples (x.2.2 (max n m)) :=
    (Multiset.mem_filter.1 (Multiset.mem_of_le (h.nested m _ (le_max_right n m)).ge hm)).1
  have b : ((x.2.2 n).2.1 i, (x.2.2 n).2.1 j, (x.2.2 n).2.2 i j) ∈ triples (x.2.2 (max n m)) := by
    have q := h.nested n _ (le_max_left n m)
    refine (Multiset.mem_filter.1 (Multiset.mem_of_le q.ge ?_)).1
    exact Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(i, j), Finset.mem_univ _, rfl⟩, nz, nw⟩
  obtain ⟨⟨k, l⟩, _, e⟩ := Multiset.mem_map.1 a
  obtain ⟨⟨k', l'⟩, _, e'⟩ := Multiset.mem_map.1 b
  simp only [Prod.mk.injEq] at e e'
  obtain rfl := h.distinct _ (e.1.trans e'.1.symm)
  obtain rfl := h.distinct _ (e.2.1.trans e'.2.1.symm)
  exact e.2.2.symm.trans e'.2.2

section limit
variable {D : Disks} {ν : ProbabilityMeasure Window} {s : ℕ → ℕ} (hs : StrictMono s)
  (t : Tendsto (finite complexNoise D ∘ s) atTop (𝓝 ν))
include hs t

/-- A closed property of the windows of Gaussian matrices holds almost surely in the limit. -/
private lemma closed_ae {A : Set Window} (cA : IsClosed A) (h : ∀ m, 0 < m → ∀ g, sample complexNoise D m g ∈ A) :
    ∀ᵐ x ∂(ν : Measure Window), x ∈ A := by
  have one : ∀ᶠ n in atTop, ((finite complexNoise D ∘ s) n : Measure Window) A = 1 := by
    filter_upwards [hs.tendsto_atTop.eventually_gt_atTop 0] with n hn
    change ((distLaw complexNoise (s n)).map _) A = 1
    rw [Measure.map_apply (sample_meas _ D _) cA.measurableSet,
      show JointEdge.sample complexNoise D (s n) ⁻¹' A = univ from eq_univ_of_forall fun g => h _ hn g, measure_univ]
  have l := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto t cA
  rw [limsup_congr one, limsup_const] at l
  exact (prob_compl_eq_zero_iff cA.measurableSet).2 (le_antisymm prob_le_one l)

/-- The points of each list are almost surely distinct, since they have a gap at finite size. -/
private lemma distinct_ae (i : ℕ) : ∀ᵐ x ∂(ν : Measure Window), Function.Injective (x.2.2 i).2.1 := by
  have c : Continuous fun x : Window => x.2.2 i := by fun_prop
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal ε) (x := 𝓝[>] 0) ?_ ?_))
  · simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨_, _, δ, _, _, _, hd, hg⟩ := EdgeCanonical.good (D.pos i) (D.clear i) hs.tendsto_atTop ε he
  have op : IsOpen ((fun x : Window => x.2.2 i) ⁻¹' near δ) := (near_open δ).preimage c
  have sub : {x : Window | ¬ Function.Injective (x.2.2 i).2.1} ⊆ (fun x : Window => x.2.2 i) ⁻¹' near δ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Function.Injective] at hx
    push Not at hx
    obtain ⟨a, b, e, ne⟩ := hx
    exact ⟨a, b, ne, by rwa [e, dist_self]⟩
  refine (measure_mono sub).trans
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto t op).trans (liminf_le_of_le (by isBoundedDefault) ?_))
  intro b hb
  obtain ⟨n, hn, hb⟩ := (hg.and hb).exists
  refine hb.trans ?_
  change ((distLaw complexNoise (s n)).map _) _ ≤ _
  rw [Measure.map_apply (sample_meas _ D _) op.measurableSet, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans hn)
  rintro g hnear ⟨_, _, k, _, w, roots, _, sep⟩
  obtain ⟨e, he⟩ := EdgeLists.reorder roots
  have hnear : EdgeLists.read (D.R i) (EdgeCanonical.window (s n) g) ∈ near δ := by
    simpa [JointEdge.sample, lists, EdgeLists.lists] using hnear
  rw [he] at hnear
  obtain ⟨a, b, ne, lt⟩ := hnear
  exact lt.not_ge (sep _ _ (e.injective.ne ne))

/-- **Limits of the windows of complex Gaussian matrices are consistent**, along any subsequence. -/
theorem limit_consistent : ∀ᵐ x ∂(ν : Measure Window), Consistent x := by
  classical
  have nested (n m : ℕ) (le : n ≤ m) : ∀ᵐ x ∂(ν : Measure Window),
      (triples (x.2.2 m)).filter (· ∈ disk n) = inside n x := by
    let F := {f : PairParam → ℝ // Continuous f ∧ HasCompactSupport f ∧ ∀ e, f e ≠ 0 → e ∈ disk n}
    let q (f : F) (k : ℕ) (hk : n ≤ k) : View := .mark f f.2.1 k ⟨f.2.2.1, disk_spatial hk f.2.2.2⟩ true
    have cl := closed_ae hs t (A := {x | ∀ f : F, (q f m le).read 0 0 x = (q f n le_rfl).read 0 0 x})
      (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun f => isClosed_eq ((q f m le).continuous 0 0) ((q f n le_rfl).continuous 0 0))
      fun k hk g f => (sample_eq D 0 0 hk g (q f m le) rfl).trans (sample_eq D 0 0 hk g (q f n le_rfl) rfl).symm
    filter_upwards [cl] with x hx
    refine multiset_ext (disk_open n) fun f cf sf hf => ?_
    simpa only [q, View.read, translated, own_shift, index_nat, readPair_triples] using hx ⟨f, cf, sf, hf⟩
  have centers (n : ℕ) : ∀ᵐ x ∂(ν : Measure Window), ∀ z : ℂ, ‖z‖ < n →
      points x.2.1 {z} = (∑ i, Measure.dirac ((x.2.2 n).2.1 i)) {z} := by
    let F := {f : ℂ → ℝ // Test f ∧ ∀ z, f z ≠ 0 → z ∈ ball (0:ℂ) n}
    have c (f : ℂ → ℝ) (cf : Continuous f) : Continuous fun x : Window => ∑ i, f ((x.2.2 n).2.1 i) := by
      have ck (k : ℕ) : Continuous fun u : (Fin k → ℂ) × (Fin k → Fin k → ℂ) => ∑ i, f (u.1 i) := by fun_prop
      have cs : Continuous fun u : ListSpace => ∑ i, f (u.2.1 i) := continuous_sigma ck
      exact cs.comp (by fun_prop)
    have cl := closed_ae hs t (A := {x | ∀ f : F, (View.zero f.1 f.2.1 true).read 0 0 x = ∑ i, f.1 ((x.2.2 n).2.1 i)})
      (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun f : F => isClosed_eq ((View.zero f.1 f.2.1 true).continuous 0 0)
          (c f.1 f.2.1.smooth.continuous))
      fun k hk g f => by
        refine (sample_eq D 0 0 hk g (.zero f.1 f.2.1 true) trivial).trans ?_
        have e := congrArg (fun Y : Multiset ℂ => (Y.map f.1).sum) (diskList_eq (D.R n) (EdgeCanonical.window k g))
        simp only [Multiset.map_map] at e
        have l : (∑ i, f.1 (((JointEdge.sample complexNoise D k g).2.2 n).2.1 i)) =
            (((EdgeCanonical.window k g).inside (D.R n)).map f.1).sum := by
          have a : (JointEdge.sample complexNoise D k g).2.2 n = EdgeLists.read (D.R n) (EdgeCanonical.window k g) := by
            simp [JointEdge.sample, lists, EdgeLists.lists]
          rw [a, e]; rfl
        rw [l]
        simp only [View.observe, own_shift, add_zero]
        change ((EdgeCanonical.window k g).roots.map f.1).sum =
          (((EdgeCanonical.window k g).roots.filter _).map f.1).sum
        generalize (EdgeCanonical.window k g).roots = Y
        induction Y using Multiset.induction with
        | empty => simp
        | cons a Y ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
          split_ifs with ha
          · simp
          · have : f.1 a = 0 := by
              by_contra b
              exact ha ((mem_ball_zero_iff.1 (f.2.2 a b)).le.trans (D.margin n).le)
            simp [this]
    filter_upwards [cl] with x hx z hz
    refine atom (U := ball (0:ℂ) n) isOpen_ball (fun f tf hf => ?_) (mem_ball_zero_iff.2 hz)
    have a := hx ⟨f, tf, hf⟩
    simp only [View.read, own_shift, add_zero] at a
    rw [a, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
    simp
  filter_upwards [ae_all_iff.2 (distinct_ae hs t), ae_all_iff.2 centers,
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 (nested n m)] with x h1 h2 h3
  exact ⟨h1, h3, h2⟩

end limit

/-- **The windows of the limiting Gaussian copies are almost surely consistent**, for complex noise, all copies and
every time τ in [0,∞]. -/
theorem coupled_consistent {ι : Type} [Fintype ι] (D : Disks) (τ : ℝ≥0∞) :
    ∀ᵐ x ∂(coupled complexNoise D ι τ : Measure (ι → Window)), ∀ i, Consistent (x i) := by
  obtain ⟨s, hs, t⟩ := coupled_spec (ι := ι) (.inl rfl) D τ
  refine ae_all_iff.2 fun i => ?_
  have u := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t (continuous_apply i)
  have h := limit_consistent hs (u.congr fun n => Subtype.ext (copies_marginal D τ (s n) i))
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

/-- The same for the limiting window of one complex Gaussian matrix. -/
theorem joint_consistent (D : Disks) :
    ∀ᵐ x ∂(joint (N := complexNoise) (.inl rfl) D : Measure Window), Consistent x := by
  obtain ⟨s, hs, t, _⟩ := (extract (N := complexNoise) (.inl rfl) D).choose_spec
  exact limit_consistent hs t

end SparseEdge.Prediction
