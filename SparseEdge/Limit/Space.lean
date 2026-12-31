module

public import SparseEdge.Limit.Enumerate

@[expose] public section


/-! # A space of point configurations in the plane

A configuration x is stored by annuli: for each n ∈ ℕ a number N_n and a sequence of points z_{n,0}, z_{n,1}, ... with
|z_{n,j}| ≥ n, of which the first N_n count (`Configuration`). Its counting measure is Σ_n Σ_{j<N_n} δ(z_{n,j}) (`points`).
It is measurable in x, integer valued and locally finite, since only the terms with n ≤ R meet the disk of radius R. For
a continuous function f with compact support the integral ∫ f d(points x) is a finite sum, continuous in x
(`integral_points`, `continuous_pairing`). A finite multiset is stored by its points in the annuli n ≤ |z| < n+1 (`store`),
and then this integral is the sum of f over the multiset (`integral_store`). -/

open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly

/-- The plane without the open disk of radius n. -/
abbrev Outside (n : ℕ) : Type := {z : ℂ // (n:ℝ) ≤ ‖z‖}

/-- The space of configurations: for each n a number of points and a sequence of points outside of the disk of radius
n. -/
abbrev Configuration : Type := ∀ n : ℕ, ℕ × (ℕ → Outside n)

instance (n : ℕ) : PolishSpace (Outside n) := (isClosed_le continuous_const continuous_norm).polishSpace

/-- **The counting measure of a configuration.** -/
def points (x : Configuration) : Measure ℂ :=
  Measure.sum fun n => ∑ j ∈ Finset.range (x n).1, Measure.dirac ((x n).2 j : ℂ)

lemma points_apply (x : Configuration) {B : Set ℂ} (hB : MeasurableSet B) :
    points x B = ∑' n, ∑ j ∈ Finset.range (x n).1, B.indicator 1 ((x n).2 j : ℂ) := by
  rw [points, Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Measure.dirac_apply' _ hB

/-- The counting measure depends measurably on the configuration. -/
theorem measurable_points : Measurable points := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [points_apply _ hB]
  refine Measurable.tsum fun n => ?_
  have m : Measurable fun p : ℕ × (ℕ → Outside n) => ∑ j ∈ Finset.range p.1, B.indicator (1 : ℂ → ENNReal) (p.2 j) :=
    measurable_from_prod_countable_right fun N => Finset.measurable_sum (Finset.range N) fun j _ =>
      (measurable_one.indicator hB).comp (measurable_subtype_coe.comp (measurable_pi_apply j))
  exact m.comp (measurable_pi_apply (X := fun n => ℕ × (ℕ → Outside n)) n)

/-- A bounded set meets only finitely many of the annuli. -/
lemma points_bounded (x : Configuration) {K : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (h : B ⊆ ball 0 K) :
    points x B = ∑ n ∈ Finset.range K, ∑ j ∈ Finset.range (x n).1, B.indicator 1 ((x n).2 j : ℂ) := by
  rw [points_apply x hB]
  refine tsum_eq_sum fun n hn => Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun c => ?_) _
  have a := ((x n).2 j).2
  have b : (K:ℝ) ≤ n := by exact_mod_cast not_lt.1 (fun h => hn (Finset.mem_range.2 h))
  exact (mem_ball_zero_iff.1 (h c)).not_ge (b.trans a)

/-- **The number of points in a bounded set is an integer.** -/
theorem points_integer (x : Configuration) {B : Set ℂ} (hB : MeasurableSet B) (h : Bornology.IsBounded B) :
    ∃ k : ℕ, points x B = k := by
  classical
  obtain ⟨R, hR⟩ := h.subset_ball 0
  obtain ⟨K, hK⟩ := exists_nat_gt R
  refine ⟨∑ n ∈ Finset.range K, ∑ j ∈ Finset.range (x n).1, if ((x n).2 j : ℂ) ∈ B then 1 else 0, ?_⟩
  rw [points_bounded x hB (hR.trans (ball_subset_ball hK.le))]
  push_cast
  rfl

/-- The counting measure is finite on bounded sets. -/
instance points_finite (x : Configuration) : IsLocallyFiniteMeasure (points x) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ‖z‖
  refine ⟨ball 0 K, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hK), ?_⟩
  rw [points_bounded x measurableSet_ball subset_rfl]
  refine ENNReal.sum_lt_top.2 fun n _ => ENNReal.sum_lt_top.2 fun j _ => ?_
  exact (indicator_le_self' (fun _ _ => zero_le) _).trans_lt ENNReal.one_lt_top

/-- The sum of f over the points outside of the disks of radius n < K. -/
def pairing (f : ℂ → ℝ) (K : ℕ) (x : Configuration) : ℝ :=
  ∑ n ∈ Finset.range K, ∑ j ∈ Finset.range (x n).1, f ((x n).2 j)

/-- The sum is continuous in the configuration. -/
lemma continuous_pairing {f : ℂ → ℝ} (hf : Continuous f) (K : ℕ) : Continuous (pairing f K) := by
  refine continuous_finsetSum _ fun n _ => ?_
  refine Continuous.comp (g := fun p : ℕ × (ℕ → Outside n) => ∑ j ∈ Finset.range p.1, f (p.2 j)) ?_ (continuous_apply n)
  exact continuous_prod_of_discrete_left.2 fun N =>
    continuous_finsetSum (Finset.range N) fun j _ => hf.comp (continuous_subtype_val.comp (continuous_apply j))

/-- **The integral of a continuous function with support in a disk** is a finite sum. -/
theorem integral_points {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {K : ℕ}
    (hK : ∀ z, (K:ℝ) ≤ ‖z‖ → f z = 0) (x : Configuration) : ∫ z, f z ∂points x = pairing f K x := by
  have i : Integrable f (points x) := hf.integrable_of_hasCompactSupport hs
  have s := hasSum_integral_measure (by exact i)
  have t (n : ℕ) : ∫ z, f z ∂(∑ j ∈ Finset.range (x n).1, Measure.dirac ((x n).2 j : ℂ)) =
      ∑ j ∈ Finset.range (x n).1, f ((x n).2 j) := by
    rw [integral_finsetSum_measure fun j _ => integrable_dirac (by simp)]
    simp
  simp only [t] at s
  refine s.unique (hasSum_sum_of_ne_finset_zero fun n hn => Finset.sum_eq_zero fun j _ => hK _ ?_)
  exact (by exact_mod_cast not_lt.1 (fun h => hn (Finset.mem_range.2 h)) : (K:ℝ) ≤ n).trans ((x n).2 j).2

/-! ### Finite multisets -/

/-- The annulus n ≤ |z| < n+1. -/
def annulus (n : ℕ) : Set ℂ := {z | (n:ℝ) ≤ ‖z‖ ∧ ‖z‖ < n+1}

lemma annulus_measurable (n : ℕ) : MeasurableSet (annulus n) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma center_mem (n : ℕ) : (n:ℂ) ∈ annulus n := by simp [annulus]

/-- The configuration of a finite multiset. -/
def store (Y : Multiset ℂ) : Configuration := fun n =>
  (number (annulus n) Y, fun j => ⟨pick (annulus n) n j Y, (pick_mem (center_mem n) j Y).1⟩)

/-- The integral over the stored configuration is the sum over the multiset. -/
theorem integral_store {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (Y : Multiset ℂ) :
    ∫ z, f z ∂points (store Y) = statistic f Y := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨K, K1⟩ := exists_nat_gt R
  have hK (z : ℂ) (h : (K:ℝ) ≤ ‖z‖) : f z = 0 := image_eq_zero_of_notMem_tsupport fun c =>
    (mem_closedBall_zero_iff.1 (hR c)).not_gt (K1.trans_le h)
  rw [integral_points hf hs hK]
  simp only [pairing, store, sum_pick]
  induction Y using Multiset.induction with
  | empty => simp [statistic]
  | cons x Y ih =>
    simp only [statistic, Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : ‖x‖ < K
    · rw [Finset.sum_eq_single_of_mem ⌊‖x‖⌋₊ (Finset.mem_range.2 ((Nat.floor_lt (norm_nonneg x)).2 h)) fun n _ ne =>
        indicator_of_notMem (fun hx => ne ((Nat.floor_eq_iff (norm_nonneg x)).2 hx).symm) _]
      exact indicator_of_mem (show x ∈ annulus _ from ⟨Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one _⟩) _
    · rw [hK x (not_lt.1 h)]
      exact Finset.sum_eq_zero fun n _ => by by_cases hx : x ∈ annulus n <;> simp [hx, hK x (not_lt.1 h)]

/-- The configuration of a random multiset is measurable. -/
theorem measurable_store {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Multiset ℂ}
    (mX : ∀ f, Test f → Measurable fun ω => statistic f (X ω)) : Measurable fun ω => store (X ω) :=
  measurable_pi_iff.2 fun n => (measurable_number mX (annulus_measurable n)).prodMk (measurable_pi_iff.2 fun j =>
    (measurable_pick mX (annulus_measurable n) n j).subtype_mk)

/-- The configurations with at most C_n points in the n-th place, all in the disk of radius n+1, form a compact set. -/
lemma compact_box (C : ℕ → ℕ) : IsCompact {x : Configuration | ∀ n, (x n).1 ≤ C n ∧ ∀ j, ‖((x n).2 j : ℂ)‖ ≤ n+1} := by
  have e : {x : Configuration | ∀ n, (x n).1 ≤ C n ∧ ∀ j, ‖((x n).2 j : ℂ)‖ ≤ n+1} =
      univ.pi fun n => Iic (C n) ×ˢ univ.pi fun _ => {z : Outside n | ‖(z:ℂ)‖ ≤ n+1} := by
    ext x; simp [Set.mem_pi]
  rw [e]
  refine isCompact_univ_pi fun n => (finite_Iic (C n)).isCompact.prod (isCompact_univ_pi fun _ => ?_)
  have c := (isClosed_le continuous_const continuous_norm : IsClosed {z : ℂ | (n:ℝ) ≤ ‖z‖}).isClosedEmbedding_subtypeVal
  have := c.isCompact_preimage (isCompact_closedBall (0:ℂ) (n+1))
  convert this using 1
  ext z; simp

end SparseEdge.Limit
