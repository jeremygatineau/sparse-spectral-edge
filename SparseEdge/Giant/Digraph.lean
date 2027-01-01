module

public import SparseEdge.Matrix.Model

@[expose] public section


/-! # Branching vertices of a directed graph

The edge i → j is present if A i j. A vertex v is *branching* if two of its successors reach v, that is, if v has at
least two edges inside its strong component. A strong component contains a branching vertex if and only if it has more
edges than vertices.

`Split A O w`: O is the set of the vertices which do not reach the branching vertex w, and w reaches every branching
vertex outside O. Such a pair exists as soon as there is a branching vertex (`exists_split`). The main observation is
that the statement `Split A O w` concerns only the edges with an end outside O (`Split.congr`). So the edges into O are
fresh randomness. If no vertex of the graph induced on O is branching, then O is unique (`Split.unique`). -/
open Finset Relation
namespace SparseEdge.Giant
variable {n : ℕ} {A B : Sample n} {O : Finset (Fin n)} {i j v w : Fin n}

/-- There is a path from i to j, possibly of length zero. -/
def Reach (A : Sample n) : Fin n → Fin n → Prop := ReflTransGen fun i j => A i j = true

/-- Two distinct successors of v reach v. A loop is allowed. -/
def Branching (A : Sample n) (v : Fin n) : Prop := ∃ i j, i ≠ j ∧ A v i ∧ A v j ∧ Reach A i v ∧ Reach A j v

/-- The strong component of v. -/
def Same (A : Sample n) (v i : Fin n) : Prop := Reach A v i ∧ Reach A i v

/-- The graph induced on a set of vertices. -/
def inside (O : Finset (Fin n)) (A : Sample n) : Sample n := fun i j => A i j && decide (i ∈ O ∧ j ∈ O)

/-- The two graphs have the same edges with an end outside O. -/
def Agree (O : Finset (Fin n)) (A B : Sample n) : Prop := ∀ i, ∀ j ∉ O, A i j = B i j

lemma Reach.trans (h : Reach A i j) (k : Reach A j v) : Reach A i v := ReflTransGen.trans h k
lemma Reach.edge (h : A i j) : Reach A i j := .single h
lemma Reach.refl (A : Sample n) (i : Fin n) : Reach A i i := ReflTransGen.refl

lemma Agree.symm (h : Agree O A B) : Agree O B A := fun i j hj => (h i j hj).symm

/-- A set which no edge leaves is not left by a path. -/
lemma Reach.stays (h : Reach A i j) (closed : ∀ i ∈ O, ∀ j ∉ O, A i j = false) (hi : i ∈ O) : j ∈ O := by
  induction h with
  | refl => exact hi
  | tail _ e ih => by_contra hj; simp [closed _ ih _ hj] at e

/-- In the induced graph on a set which no edge leaves the paths are the same. -/
lemma Reach.inside (h : Reach A i j) (closed : ∀ i ∈ O, ∀ j ∉ O, A i j = false) (hi : i ∈ O) :
    Reach (inside O A) i j := by
  induction h with
  | refl => exact .refl _ _
  | @tail b c h e ih =>
    have hb := Reach.stays h closed hi
    have hc : c ∈ O := by by_contra hc; simp [closed _ hb _ hc] at e
    exact ih.trans (.edge (by simp [Giant.inside, e, hb, hc]))

/-- O is the set of the vertices which do not reach w, and w is a branching vertex which reaches all those outside O. -/
structure Split (A : Sample n) (O : Finset (Fin n)) (w : Fin n) : Prop where
  branching : Branching A w
  above : ∀ i, Reach A i w ↔ i ∉ O
  least : ∀ v, Branching A v → v ∉ O → Reach A w v

namespace Split

/-- No edge leaves O. -/
lemma closed (h : Split A O w) : ∀ i ∈ O, ∀ j ∉ O, A i j = false := fun i hi j hj => by
  by_contra c
  exact (h.above i).1 ((Reach.edge (by simpa using c)).trans ((h.above j).2 hj)) hi

lemma not_mem (h : Split A O w) : w ∉ O := (h.above w).1 (.refl _ _)

/-- A path to a vertex outside O has all its edges in common with B. -/
lemma reach (h : ∀ i ∈ O, ∀ j ∉ O, A i j = false) (g : Agree O A B) (r : Reach A i j) (hj : j ∉ O) :
    Reach B i j ∧ i ∉ O := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl _ _, hj⟩
  | @head a c e _ ih =>
    refine ⟨(Reach.edge (by rw [← g _ _ ih.2]; exact e)).trans ih.1, fun ha => ?_⟩
    simp [h _ ha _ ih.2] at e

/-- **The split depends only on the edges with an end outside O.** -/
theorem congr (h : Split A O w) (g : Agree O A B) : Split B O w := by
  have cB : ∀ i ∈ O, ∀ j ∉ O, B i j = false := fun i hi j hj => by rw [← g i j hj]; exact h.closed i hi j hj
  have r {i j} (hj : j ∉ O) : Reach A i j ↔ Reach B i j :=
    ⟨fun k => (reach h.closed g k hj).1, fun k => (reach cB g.symm k hj).1⟩
  have b {v} (hv : v ∉ O) : Branching A v ↔ Branching B v := by
    constructor
    · rintro ⟨i, j, ne, ei, ej, ri, rj⟩
      exact ⟨i, j, ne, by rwa [← g _ _ (reach h.closed g ri hv).2], by rwa [← g _ _ (reach h.closed g rj hv).2],
        (r hv).1 ri, (r hv).1 rj⟩
    · rintro ⟨i, j, ne, ei, ej, ri, rj⟩
      exact ⟨i, j, ne, by rwa [g _ _ (reach cB g.symm ri hv).2], by rwa [g _ _ (reach cB g.symm rj hv).2],
        (r hv).2 ri, (r hv).2 rj⟩
  exact ⟨(b h.not_mem).1 h.branching, fun i => (r h.not_mem).symm.trans (h.above i),
    fun v bv hv => (r hv).1 (h.least v ((b hv).2 bv) hv)⟩

/-- A branching vertex in O is branching in the induced graph. -/
lemma inside_branching (h : Split A O w) (b : Branching A v) (hv : v ∈ O) : Branching (inside O A) v := by
  obtain ⟨i, j, ne, ei, ej, ri, rj⟩ := b
  have m {i} (e : A v i) : i ∈ O := (Reach.edge e).stays h.closed hv
  exact ⟨i, j, ne, by simp [inside, ei, hv, m ei], by simp [inside, ej, hv, m ej], ri.inside h.closed (m ei),
    rj.inside h.closed (m ej)⟩

/-- **Uniqueness.** -/
theorem unique {O' : Finset (Fin n)} {w' : Fin n} (h : Split A O w) (h' : Split A O' w')
    (u : ∀ v, ¬Branching (inside O A) v) (u' : ∀ v, ¬Branching (inside O' A) v) : O = O' := by
  have m : w' ∉ O := fun c => u _ (h.inside_branching h'.branching c)
  have m' : w ∉ O' := fun c => u' _ (h'.inside_branching h.branching c)
  have r := h.least _ h'.branching m
  have r' := h'.least _ h.branching m'
  ext i
  rw [← not_iff_not, ← h.above, ← h'.above]
  exact ⟨fun k => k.trans r, fun k => k.trans r'⟩

end Split

/-- **Existence.** Take a branching vertex which is reached by as few vertices as possible. -/
theorem exists_split (h : ∃ v, Branching A v) : ∃ O w, Split A O w := by
  classical
  let Y (v : Fin n) : Finset (Fin n) := {i | Reach A i v}
  obtain ⟨w, hw, least⟩ := exists_min_image ({v | Branching A v} : Finset (Fin n)) (fun v => #(Y v))
    (by obtain ⟨v, hv⟩ := h; exact ⟨v, by simpa using hv⟩)
  refine ⟨(Y w)ᶜ, w, by simpa using hw, fun i => by simp [Y], fun v bv hv => ?_⟩
  have r : Reach A v w := by simpa [Y] using hv
  have sub : Y v ⊆ Y w := fun i hi => by simp only [Y, mem_filter_univ] at hi ⊢; exact hi.trans r
  have := eq_of_subset_of_card_le sub (least v (by simpa using bv))
  have k : w ∈ Y v := by rw [this]; simp [Y, Reach.refl]
  simpa [Y] using k

/-! ### The transposed graph -/

/-- The graph with all edges reversed. -/
def flip (A : Sample n) : Sample n := fun i j => A j i

lemma reach_flip : Reach (flip A) i j ↔ Reach A j i := reflTransGen_swap

/-- **Branching is symmetric for components.** A component with more edges than vertices has also a vertex with two
incoming edges. -/
theorem Branching.flip (h : Branching A v) : ∃ u, Same A v u ∧ Branching (flip A) u := by
  classical
  let H : Finset (Fin n) := {i | Same A v i}
  have mem {i} : i ∈ H ↔ Same A v i := by simp [H]
  let out (i : Fin n) : Finset (Fin n) := {j ∈ H | A i j}
  let inn (j : Fin n) : Finset (Fin n) := {i ∈ H | A i j}
  have count : ∑ i ∈ H, #(out i) = ∑ j ∈ H, #(inn j) := by simp only [out, inn, card_filter]; exact sum_comm
  obtain ⟨a, b, ne, ea, eb, ra, rb⟩ := h
  have hv : v ∈ H := mem.2 ⟨.refl _ _, .refl _ _⟩
  have two : 1 < #(out v) := one_lt_card.2 ⟨a, mem_filter.2 ⟨mem.2 ⟨.edge ea, ra⟩, ea⟩, b,
    mem_filter.2 ⟨mem.2 ⟨.edge eb, rb⟩, eb⟩, ne⟩
  have one : ∀ i ∈ H, 1 ≤ #(out i) := fun i hi => by
    by_cases e : i = v
    · subst e; exact two.le
    obtain ⟨c, ec, rc⟩ := (ReflTransGen.cases_head (mem.1 hi).2).resolve_left e
    exact card_pos.2 ⟨c, mem_filter.2 ⟨mem.2 ⟨(mem.1 hi).1.trans (.edge ec), rc⟩, ec⟩⟩
  obtain ⟨u, hu, lt⟩ : ∃ u ∈ H, 1 < #(inn u) := by
    by_contra! c
    have := (sum_lt_sum one ⟨v, hv, two⟩).trans_le (count.le.trans (sum_le_sum c))
    exact this.false
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 lt
  rw [mem_filter, mem] at hx hy
  exact ⟨u, mem.1 hu, x, y, ne, hx.2, hy.2, reach_flip.2 ((mem.1 hu).2.trans hx.1.1),
    reach_flip.2 ((mem.1 hu).2.trans hy.1.1)⟩

end SparseEdge.Giant
