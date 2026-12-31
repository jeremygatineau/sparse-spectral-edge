module

public import SparseEdge.Assembly.Statistic
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section


/-! # A measurable enumeration of random points

Let X be a random finite multiset of complex numbers such that the sums of test functions over X are measurable. Then
the number of points in each Borel set is measurable (`measurable_count`): the indicator of an open set is a limit of
test functions, and open sets generate the Borel sets. To enumerate the points in a Borel set S we carry them to the real
line by a Borel isomorphism of ℂ with ℝ and sort them. The j-th point `pick S d j X` is measurable (`measurable_pick`),
because in a sorted list the j-th entry is at most t if and only if more than j entries are at most t. -/

open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly

/-! ### Counts -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Multiset ℂ}

/-- A pointwise limit of functions with measurable sums has measurable sums. -/
lemma measurable_statistic_lim {g : ℕ → ℂ → ℝ} {f : ℂ → ℝ} (h : ∀ k, Measurable fun ω => statistic (g k) (X ω))
    (lim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) : Measurable fun ω => statistic f (X ω) := by
  refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 fun ω => ?_)
  induction X ω using Multiset.induction with
  | empty => simp [statistic]
  | cons x Y ih =>
    simp only [statistic, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    exact (lim x).add ih

lemma statistic_add (f g : ℂ → ℝ) (Y : Multiset ℂ) :
    statistic (fun x => f x+g x) Y = statistic f Y+statistic g Y := Multiset.sum_map_add

variable (mX : ∀ f, Test f → Measurable fun ω => statistic f (X ω))
include mX

/-- The number of points in an open set is measurable. -/
lemma measurable_count_open {U : Set ℂ} (hU : IsOpen U) : Measurable fun ω => statistic (U.indicator 1) (X ω) := by
  obtain ⟨h, sh, ch, rh⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  choose χ tχ χ0 χ1 using fun k : ℕ => exists_plateau (k:ℝ)
  have nn (x) : 0 ≤ h x := (rh ⟨x, rfl⟩).1
  refine measurable_statistic_lim (g := fun k x => Real.smoothTransition (k*h x)*χ k x) (fun k => mX _
    ⟨(Real.smoothTransition.contDiff.comp (contDiff_const.mul ch)).mul (tχ k).smooth, (tχ k).compact.mul_left⟩)
    fun x => ?_
  by_cases hx : x ∈ U
  · have pos : 0 < h x := (nn x).lt_of_ne' (by rw [← Function.mem_support, sh]; exact hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊, eventually_ge_atTop ⌈1/h x⌉₊] with k h1 h2
    have a : 1 ≤ k*h x := by rw [← div_le_iff₀ pos]; exact Nat.ceil_le.1 h2
    rw [Real.smoothTransition.one_of_one_le a, χ1 k x (Nat.ceil_le.1 h1), mul_one, indicator_of_mem hx, Pi.one_apply]
  · have z : h x = 0 := by rw [← Function.notMem_support, sh]; exact hx
    simp [z, hx]

/-- **The number of points in a Borel set is measurable.** -/
theorem measurable_count {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun ω => statistic (B.indicator 1) (X ω) := by
  induction B, hB using MeasurableSpace.induction_on_inter
    (s := {U : Set ℂ | IsOpen U}) (BorelSpace.measurable_eq (α := ℂ)) isPiSystem_isOpen with
  | empty => simp [statistic]
  | basic U hU => exact measurable_count_open mX hU
  | compl B _ ih =>
    have e (ω) : statistic (Bᶜ.indicator 1) (X ω) =
        statistic ((univ : Set ℂ).indicator 1) (X ω)-statistic (B.indicator 1) (X ω) := by
      rw [eq_sub_iff_add_eq, ← statistic_add]
      congr 1; funext x
      by_cases hx : x ∈ B <;> simp [hx]
    simp only [e]
    exact (measurable_count_open mX isOpen_univ).sub ih
  | iUnion B d _ ih =>
    refine measurable_statistic_lim (g := fun k x => ∑ i ∈ Finset.range k, (B i).indicator 1 x) (fun k => ?_) fun x => ?_
    · induction k with
      | zero => simp [statistic]
      | succ k ik => simp only [Finset.sum_range_succ, statistic_add]; exact ik.add (ih k)
    · by_cases hx : x ∈ ⋃ i, B i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        refine tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun k hk => ?_)
        beta_reduce
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hk) fun j _ ne => indicator_of_notMem
          (fun hj => (d ne).le_bot ⟨hj, hi⟩) _, indicator_of_mem hi, indicator_of_mem hx]
      · have no (i) : x ∉ B i := fun h => hx (mem_iUnion.2 ⟨i, h⟩)
        simp [no]
end

/-! ### Sorted lists -/

/-- In a sorted list the j-th entry is at most t if and only if more than j entries are at most t. -/
lemma sorted_le {L : List ℝ} (h : L.Pairwise (· ≤ ·)) (a t : ℝ) {j : ℕ} (hj : j < L.length) :
    L.getD j a ≤ t ↔ j < L.countP (· ≤ t) := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    by_cases c : x ≤ t
    · rw [List.countP_cons_of_pos (by simpa using c)]
      cases j with
      | zero => simpa using c
      | succ j => simpa using ih hl (by simpa using hj)
    · have z : l.countP (· ≤ t) = 0 := List.countP_eq_zero.2 fun y hy => by simpa using (not_le.1 c).trans_le (hx y hy)
      rw [List.countP_cons_of_neg (by simpa using c), z]
      cases j with
      | zero => simpa using c
      | succ j =>
        have hj : j < l.length := by simpa using hj
        simp only [List.getD_cons_succ, not_lt_zero, iff_false, not_le]
        rw [List.getD_eq_getElem _ _ hj]
        exact (not_le.1 c).trans_le (hx _ (List.getElem_mem hj))

lemma sum_getD (L : List ℝ) (a : ℝ) (f : ℝ → ℝ) : ∑ j ∈ Finset.range L.length, f (L.getD j a) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp

/-! ### The enumeration -/

/-- A Borel isomorphism of the plane with the line. -/
def code : ℂ ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable
  (fun h => not_countable_complex (countable_univ_iff.2 h)) (fun h => Cardinal.not_countable_real (countable_univ_iff.2 h))

open scoped Classical in
/-- The codes of the points in S, sorted. -/
def codes (S : Set ℂ) (Y : Multiset ℂ) : List ℝ := ((Y.filter (· ∈ S)).map code).sort (· ≤ ·)

/-- The number of points in S. -/
def number (S : Set ℂ) (Y : Multiset ℂ) : ℕ := (codes S Y).length

/-- The j-th point in S, or d if there are at most j points in S. -/
def pick (S : Set ℂ) (d : ℂ) (j : ℕ) (Y : Multiset ℂ) : ℂ := code.symm ((codes S Y).getD j (code d))

variable {S : Set ℂ} {d : ℂ}

lemma number_eq (S : Set ℂ) (Y : Multiset ℂ) : (number S Y : ℝ) = statistic (S.indicator 1) Y := by
  classical
  simp only [number, codes, Multiset.length_sort, Multiset.card_map]
  induction Y using Multiset.induction with
  | empty => simp [statistic]
  | cons x Y ih =>
    simp only [statistic, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    by_cases hx : x ∈ S <;> simp [hx, ih, add_comm]

lemma pick_mem (hd : d ∈ S) (j : ℕ) (Y : Multiset ℂ) : pick S d j Y ∈ S := by
  classical
  rcases lt_or_ge j (codes S Y).length with h | h
  · have m := List.getElem_mem h
    simp only [codes, Multiset.mem_sort, Multiset.mem_map, Multiset.mem_filter] at m
    obtain ⟨x, ⟨-, hx⟩, e⟩ := m
    rw [pick, List.getD_eq_getElem _ _ h]
    simp only [codes, ← e, MeasurableEquiv.symm_apply_apply]; exact hx
  · rw [pick, List.getD_eq_default _ _ h, MeasurableEquiv.symm_apply_apply]; exact hd

/-- The sum over the enumerated points. -/
lemma sum_pick (S : Set ℂ) (d : ℂ) (f : ℂ → ℝ) (Y : Multiset ℂ) :
    ∑ j ∈ Finset.range (number S Y), f (pick S d j Y) = statistic (S.indicator f) Y := by
  classical
  refine (sum_getD (codes S Y) (code d) fun t => f (code.symm t)).trans ?_
  have e : ((codes S Y).map fun t => f (code.symm t)).sum = (((codes S Y : List ℝ) : Multiset ℝ).map
      fun t => f (code.symm t)).sum := by simp
  rw [e, codes, Multiset.sort_eq, Multiset.map_map]
  clear e
  simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply]
  induction Y using Multiset.induction with
  | empty => simp [statistic]
  | cons x Y ih =>
    simp only [statistic, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    by_cases hx : x ∈ S <;> simp [hx, ih]

lemma count_codes (S : Set ℂ) (t : ℝ) (Y : Multiset ℂ) :
    (codes S Y).countP (· ≤ t) = number (S ∩ code ⁻¹' Iic t) Y := by
  classical
  have e : (codes S Y).countP (· ≤ t) = ((codes S Y : List ℝ) : Multiset ℝ).countP (· ≤ t) := by simp
  rw [e, codes, Multiset.sort_eq, number, codes, Multiset.length_sort, Multiset.card_map, Multiset.countP_map,
    Multiset.filter_filter]
  congr 2
  funext x
  simp [and_comm]

section
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Multiset ℂ} (mX : ∀ f, Test f → Measurable fun ω => statistic f (X ω))
  (hS : MeasurableSet S)
include mX hS

/-- The number of points is measurable. -/
lemma measurable_number : Measurable fun ω => number S (X ω) := by
  have m := measurable_count mX hS
  simp only [← number_eq] at m
  exact measurable_to_countable' fun n => by
    have := m (measurableSet_singleton (n:ℝ))
    convert this using 1
    ext ω; simp

/-- **The j-th point is measurable.** -/
theorem measurable_pick (d : ℂ) (j : ℕ) : Measurable fun ω => pick S d j (X ω) := by
  refine code.symm.measurable.comp (measurable_of_Iic fun t => ?_)
  have e : (fun ω => (codes S (X ω)).getD j (code d)) ⁻¹' Iic t =
      {ω | j < number S (X ω) ∧ j < number (S ∩ code ⁻¹' Iic t) (X ω)} ∪ {ω | number S (X ω) ≤ j ∧ code d ≤ t} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
    rcases lt_or_ge j (number S (X ω)) with h | h
    · rw [sorted_le (L := codes S (X ω)) (Multiset.pairwise_sort _ _) _ _ h, count_codes]
      simp [h, h.not_ge]
    · rw [List.getD_eq_default _ _ h]
      simp [h, h.not_gt]
  rw [e]
  have m := measurable_number mX hS
  have m' := measurable_number mX (hS.inter (code.measurable measurableSet_Iic) : MeasurableSet (S ∩ code ⁻¹' Iic t))
  exact ((measurableSet_lt measurable_const m).inter (measurableSet_lt measurable_const m')).union
    ((measurableSet_le m measurable_const).inter (.const _))
end

end SparseEdge.Limit
