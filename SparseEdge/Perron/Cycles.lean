module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import SparseEdge.Walks.Count

@[expose] public section


/-! # Closed walks

The trace of Mᵏ is the sum of the weights of the closed walks with k steps (`trace_pow`). Every vertex of a closed walk
has an outgoing edge, so there are at least as many edges as vertices. If there are equally many, each vertex has one
successor and the walk is periodic. So a closed walk is of one of three kinds (`closed_cases`):

* a cycle that is traversed once,
* a cycle of length l ≤ k/2 that is traversed at least twice (`Repeats`),
* a walk with more edges than vertices. -/
open Finset Matrix Function
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n k : ℕ}

/-- The closed walks with k steps. -/
def closed (n k : ℕ) : Finset (Fin (k+1) → Fin n) := {v | v (Fin.last k) = v 0}

lemma mem_closed {v : Fin (k+1) → Fin n} : v ∈ closed n k ↔ v (Fin.last k) = v 0 := by simp [closed]

lemma entry_pow (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ∀ a b, (M^j) a b = ∑ v : Fin j → Fin n,
    if (Fin.cons a v : Fin (j+1) → Fin n) (Fin.last j) = b then weight M (Fin.cons a v : Fin (j+1) → Fin n) else 0 := by
  induction j with
  | zero => intro a b; simp [weight, Matrix.one_apply]
  | succ j ih =>
    intro a b
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun c _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : weight M (Fin.cons a (Fin.cons c v : Fin (j+1) → Fin n) : Fin (j+2) → Fin n) =
        M a c*weight M (Fin.cons c v : Fin (j+1) → Fin n) := by
      simp only [weight, Fin.prod_univ_succ (n := j), edge_cons, edge_cons_zero, Fin.cons_zero]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, e, ← Fin.succ_last, Fin.cons_succ, mul_ite, mul_zero]

/-- **The trace of a power is the sum over the closed walks.** -/
theorem trace_pow (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : (M^k).trace = ∑ v ∈ closed n k, weight M v := by
  rw [closed, sum_filter, ← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, entry_pow]
  rfl

/-- A walk with period l ≤ k/2, that uses each of its l edges at least twice. -/
structure Repeats (v : Fin (k+1) → Fin n) (l : ℕ) : Prop where
  pos : 0 < l
  le : 2*l ≤ k
  card : #(edges v) = l
  period : ∀ s t : Fin (k+1), s.1%l = t.1%l → v s = v t
  twice : ∀ e ∈ edges v, 2 ≤ uses v e

lemma vertices_eq_sources (hk : 0 < k) {v : Fin (k+1) → Fin n} (hv : v ∈ closed n k) :
    vertices v = (edges v).image Prod.fst := by
  ext x
  simp only [vertices, edges, image_image, mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using Fin.lastCases with
    | last => exact ⟨⟨0, hk⟩, (mem_closed.1 hv).symm⟩
    | cast i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩

/-- If a closed walk has no more edges than vertices, it is an orbit of a map. -/
lemma exists_map (hk : 0 < k) {v : Fin (k+1) → Fin n} (hv : v ∈ closed n k) (h : #(edges v) ≤ #(vertices v)) :
    ∃ f : Fin n → Fin n, ∀ t : Fin (k+1), v t = f^[t] (v 0) := by
  classical
  have inj : Set.InjOn Prod.fst (edges v : Set (Fin n × Fin n)) := by
    refine card_image_iff.1 (le_antisymm card_image_le ?_)
    rwa [← vertices_eq_sources hk hv]
  let f (a : Fin n) : Fin n := if h : ∃ i : Fin k, v i.castSucc = a then v h.choose.succ else a
  have step (i : Fin k) : f (v i.castSucc) = v i.succ := by
    have ex : ∃ j : Fin k, v j.castSucc = v i.castSucc := ⟨i, rfl⟩
    simp only [f, dite_eq_left ex]
    exact congrArg Prod.snd (inj (mem_coe.2 (mem_image_of_mem (edge v) (mem_univ ex.choose)))
      (mem_coe.2 (mem_image_of_mem (edge v) (mem_univ i))) ex.choose_spec)
  refine ⟨f, fun ⟨t, ht⟩ => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ← ih (by lia)]
    exact (step ⟨t, by lia⟩).symm

/-- **The three kinds of closed walks.** -/
theorem closed_cases (hk : 0 < k) {v : Fin (k+1) → Fin n} (hv : v ∈ closed n k) :
    Injective (fun i : Fin k => v i.castSucc) ∨ (∃ l, Repeats v l) ∨ #(vertices v)+1 ≤ #(edges v) := by
  by_cases h : #(vertices v)+1 ≤ #(edges v)
  · exact .inr (.inr h)
  have card : #(edges v) = #(vertices v) := by
    refine le_antisymm (by lia) ?_
    rw [vertices_eq_sources hk hv]; exact card_image_le
  obtain ⟨f, hf⟩ := exists_map hk hv card.le
  have per : IsPeriodicPt f k (v 0) := (hf (Fin.last k)).symm.trans (mem_closed.1 hv)
  let l := minimalPeriod f (v 0)
  have l0 : 0 < l := per.minimalPeriod_pos hk
  have dvd : l ∣ k := per.minimalPeriod_dvd
  have period (s t : Fin (k+1)) (e : s.1%l = t.1%l) : v s = v t := by
    rw [hf s, hf t, ← iterate_mod_minimalPeriod_eq (n := s), ← iterate_mod_minimalPeriod_eq (n := t)]
    exact congrArg (fun m => f^[m] (v 0)) e
  have inj {s t : ℕ} (hs : s < l) (ht : t < l) (e : f^[s] (v 0) = f^[t] (v 0)) : s = t :=
    iterate_injOn_Iio_minimalPeriod hs ht e
  obtain ⟨m, hm⟩ := dvd
  have m0 : m ≠ 0 := by rintro rfl; simp at hm; lia
  by_cases m1 : m = 1
  · left
    intro i j e
    replace e : v i.castSucc = v j.castSucc := e
    rw [hf i.castSucc, hf j.castSucc] at e
    rw [m1, mul_one] at hm
    exact Fin.ext (inj (hm ▸ i.2) (hm ▸ j.2) e)
  right; left
  have le : 2*l ≤ k := by rw [hm, mul_comm]; exact Nat.mul_le_mul_left l (by lia)
  refine ⟨l, l0, le, ?_, period, fun e he => ?_⟩
  · have : vertices v = (range l).image fun t => f^[t] (v 0) := by
      ext x
      simp only [vertices, mem_image, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t%l, Nat.mod_lt _ l0, by rw [hf t, iterate_mod_minimalPeriod_eq]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, by lia⟩, hf _⟩
    rw [card, this, card_image_of_injOn, card_range]
    intro s hs t ht e
    exact inj (mem_range.1 (mem_coe.1 hs)) (mem_range.1 (mem_coe.1 ht)) e
  · obtain ⟨i, -, rfl⟩ := mem_image.1 he
    have key (j : Fin k) (c : j.1%l = i.1%l) : edge v j = edge v i := by
      refine Prod.ext (period _ _ c) (period _ _ ?_)
      simp only [Fin.val_succ]
      rw [Nat.add_mod, c, ← Nat.add_mod]
    obtain ⟨j, ne, c⟩ : ∃ j : Fin k, j ≠ i ∧ j.1%l = i.1%l := by
      by_cases h : i.1+l < k
      · exact ⟨⟨i+l, h⟩, fun e => by have := congrArg Fin.val e; simp at this; lia, Nat.add_mod_right _ _⟩
      · refine ⟨⟨i-l, by lia⟩, fun e => by have := congrArg Fin.val e; simp at this; lia, ?_⟩
        exact (Nat.mod_eq_sub_mod (by lia)).symm
    exact one_lt_card.2 ⟨j, by simp [key j c], i, by simp, ne⟩

open Classical in
/-- A repeated cycle is determined by its first l vertices. -/
lemma card_repeats (l : ℕ) : #{v : Fin (k+1) → Fin n | Repeats v l} ≤ n^l := by
  by_cases hl : 0 < l ∧ 2*l ≤ k
  · have : Fintype.card (Fin l → Fin n) = n^l := by simp
    rw [← this, ← card_univ]
    refine card_le_card_of_injOn (fun v (t : Fin l) => v ⟨t, by lia⟩) (fun _ _ => mem_univ _) fun v hv w hw e => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
    funext t
    have m : t.1%l < l := Nat.mod_lt _ hl.1
    have := congrFun e ⟨t.1%l, m⟩
    rw [hv.period t ⟨t.1%l, by lia⟩ (Nat.mod_mod _ _).symm, hw.period t ⟨t.1%l, by lia⟩ (Nat.mod_mod _ _).symm]
    exact this
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    · exact filter_eq_empty_iff.2 fun v _ h => hl ⟨h.pos, h.le⟩

open Classical in
/-- The cycles that are traversed once. -/
def cycles (n k : ℕ) : Finset (Fin (k+1) → Fin n) := {v ∈ closed n k | Injective fun i : Fin k => v i.castSucc}

lemma card_cycles (hk : 0 < k) : #(cycles n k) ≤ n^k := by
  have : Fintype.card (Fin k → Fin n) = n^k := by simp
  rw [← this, ← card_univ]
  refine card_le_card_of_injOn (fun v (t : Fin k) => v t.castSucc) (fun _ _ => mem_univ _) fun v hv w hw e => ?_
  have hv := mem_closed.1 (mem_filter.1 (mem_coe.1 hv)).1
  have hw := mem_closed.1 (mem_filter.1 (mem_coe.1 hw)).1
  funext t
  induction t using Fin.lastCases with
  | cast i => exact congrFun e i
  | last =>
    rw [hv, hw]
    exact congrFun e ⟨0, hk⟩

lemma cycle_uses {v : Fin (k+1) → Fin n} (hv : v ∈ cycles n k) (e : Fin n × Fin n) : uses v e ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact (mem_filter.1 hv).2 (congrArg Prod.fst (ha.trans hb.symm))

lemma cycle_edges {v : Fin (k+1) → Fin n} (hv : v ∈ cycles n k) : #(edges v) = k := by
  rw [edges, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun a b h => (mem_filter.1 hv).2 (congrArg Prod.fst h)

/-- At most k cycles have the same edges: they differ in the first vertex. -/
lemma card_rotations (hk : 0 < k) {v : Fin (k+1) → Fin n} (hv : v ∈ cycles n k) :
    #{w ∈ cycles n k | edges w = edges v} ≤ k := by
  have c : #(univ.image fun i : Fin k => v i.castSucc) ≤ k := card_image_le.trans (by simp)
  refine (card_le_card_of_injOn (fun w => w 0) (fun w hw => ?_) fun w hw w' hw' e => ?_).trans c
  · have e := (mem_filter.1 hw).2
    have : edge w ⟨0, hk⟩ ∈ edges v := e ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact mem_coe.2 (mem_image.2 ⟨i, mem_univ _, congrArg Prod.fst hi⟩)
  · have ew := (mem_filter.1 (mem_coe.1 hw)).2
    have ew' := (mem_filter.1 (mem_coe.1 hw')).2
    funext ⟨t, ht⟩
    induction t with
    | zero => exact e
    | succ t ih =>
      have a : edge w ⟨t, by lia⟩ ∈ edges v := ew ▸ mem_image_of_mem _ (mem_univ _)
      have b : edge w' ⟨t, by lia⟩ ∈ edges v := ew' ▸ mem_image_of_mem _ (mem_univ _)
      obtain ⟨i, -, hi⟩ := mem_image.1 a
      obtain ⟨j, -, hj⟩ := mem_image.1 b
      have ij : i = j := (mem_filter.1 hv).2
        ((congrArg Prod.fst hi).trans ((ih (by lia)).trans (congrArg Prod.fst hj).symm))
      rw [ij] at hi
      exact congrArg Prod.snd (hi.symm.trans hj)

end SparseEdge.Perron
