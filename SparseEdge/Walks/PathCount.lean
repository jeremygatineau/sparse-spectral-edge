module

public import SparseEdge.Walks.Moment

@[expose] public section


/-! # Counting connected triples of paths

Each new path touching the previous ones adds at least as many edges as
vertices. Charging n⁻¹ per vertex then suffices to sum over all labels. -/
open Finset MeasureTheory
noncomputable section
namespace SparseEdge.Walks.PathWave

variable {n L : ℕ}

abbrev Word (n : ℕ) := Σ j : ℕ, Fin (j+2) → Fin n
abbrev E (v : Word n) := edges v.2
abbrev V (v : Word n) := vertices v.2

def paths (n L : ℕ) : Finset (Word n) :=
  (range L).sigma fun j => {v : Fin (j+2) → Fin n | v.Injective}

def near (L : ℕ) (s : Finset (Fin n × Fin n)) : Finset (Word n) :=
  (paths n L).filter fun w => ¬Disjoint s (E w)

lemma near_sub (s : Finset (Fin n × Fin n)) : near L s ⊆ paths n L := filter_subset _ _

lemma mem_paths {v : Word n} : v ∈ paths n L ↔ v.1 < L ∧ v.2.Injective := by
  simp [paths]

lemma vertices_bound {v : Word n} (h : v ∈ paths n L) : #(V v) ≤ L+1 :=
  card_image_le.trans (by rw [card_univ, Fintype.card_fin]; have := (mem_paths.1 h).1; omega)

lemma edges_bound {v : Word n} (h : v ∈ paths n L) : #(E v) ≤ L :=
  card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact (mem_paths.1 h).1)

private lemma add_connected {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (h : #V ≤ #E+1) :
    ∀ {j : ℕ} (v : Fin (j+1) → Fin n), #(V ∪ vertices v) ≤ #(E ∪ edges v)+1 ∨
      v.Injective ∧ Disjoint V (vertices v) ∧ #(V ∪ vertices v) ≤ #(E ∪ edges v)+2 := by
  intro j
  induction j with
  | zero =>
    intro v
    have e : vertices v = {v 0} := by simp [vertices]
    by_cases hx : v 0 ∈ V
    · exact .inl (by rw [e, union_eq_left.2 (by simpa)]; exact h.trans (Nat.add_le_add_right (card_le_card subset_union_left) _))
    · refine .inr ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, by simpa [e], ?_⟩
      have := card_union_le V (vertices v)
      have := card_le_card (subset_union_left (s₁ := E) (s₂ := edges v))
      simp only [e, card_singleton] at *
      lia
  | succ j ih =>
    intro v
    obtain ⟨x, v, rfl⟩ : ∃ x w, v = Fin.cons x w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hF : ∀ e ∈ E ∪ edges v, e.1 ∈ V ∪ vertices v ∧ e.2 ∈ V ∪ vertices v := fun e he => by
      rcases mem_union.1 he with he | he
      · exact ⟨mem_union_left _ (hE e he).1, mem_union_left _ (hE e he).2⟩
      · exact ⟨mem_union_right _ (edges_mem he).1, mem_union_right _ (edges_mem he).2⟩
    rw [vertices_cons, edges_cons, union_insert, union_insert]
    by_cases hx : x ∈ V ∪ vertices v
    · left
      rw [insert_eq_of_mem hx]
      rcases ih v with a | ⟨inj, dis, a⟩
      · exact a.trans (Nat.add_le_add_right (card_le_card (subset_insert _ _)) _)
      rwa [card_insert_of_notMem]
      rw [mem_union, not_or]
      refine ⟨fun he => disjoint_left.1 dis (hE _ he).2 (mem_vertices v 0), fun he => ?_⟩
      obtain ⟨t, -, ht⟩ := mem_image.1 he
      exact Fin.succ_ne_zero t (inj (congrArg Prod.snd ht))
    · rw [card_insert_of_notMem hx, card_insert_of_notMem fun he => hx (hF _ he).1]
      rw [mem_union, not_or] at hx
      refine (ih v).imp (by lia) fun ⟨inj, dis, a⟩ => ⟨?_, ?_, by lia⟩
      · refine Fin.cons_injective_iff.2 ⟨?_, inj⟩
        rintro ⟨t, rfl⟩
        exact hx.2 (mem_vertices v t)
      · exact disjoint_insert_right.2 ⟨hx.1, dis⟩

private lemma add_near {S : Finset (Fin n)} {F : Finset (Fin n × Fin n)}
    (inc : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) (h : #S ≤ #F+1) {v : Word n} (hv : v ∈ near L F) :
    #(S ∪ V v) ≤ #(F ∪ E v)+1 := by
  refine (add_connected inc h v.2).resolve_right fun q => (mem_filter.1 hv).2 ?_
  exact disjoint_left.2 fun e he he' => disjoint_left.1 q.2.1 (inc _ he).1 (edges_mem he').1

lemma connected {u v w : Word n} (hu : u ∈ paths n L)
    (hv : v ∈ near L (E u)) (hw : w ∈ near L (E u ∪ E v)) :
    #(V u ∪ V v ∪ V w) ≤ #(E u ∪ E v ∪ E w)+1 := by
  have h : #(V u) ≤ #(E u)+1 := by
    have eq : #(E u) = u.1+1 := by
      rw [E, edges, card_image_of_injective, card_univ, Fintype.card_fin]
      exact fun a b e => Fin.castSucc_injective _ ((mem_paths.1 hu).2 (congrArg Prod.fst e))
    rw [eq]; exact card_image_le.trans (by simp)
  refine add_near (fun e he => ?_) (add_near (fun _ he => edges_mem he) h hv) hw
  rcases mem_union.1 he with he|he
  · exact ⟨mem_union_left _ (edges_mem he).1, mem_union_left _ (edges_mem he).2⟩
  · exact ⟨mem_union_right _ (edges_mem he).1, mem_union_right _ (edges_mem he).2⟩

def cost (L : ℕ) : ℝ := L*((3*(L+1:ℕ):ℕ)+1:ℝ)^(L+1)

private lemma extend (hn : 0 < n) (S : Finset (Fin n)) (hs : #S ≤ 2*(L+1)) :
    ∑ v ∈ paths n L, (n:ℝ)⁻¹^#(S ∪ V v) ≤ cost L*(n:ℝ)⁻¹^#S := by
  let K := 3*(L+1)
  have aux (b : ℝ) : (L:ℝ)*b = ∑ _i ∈ range L, b := by simp
  rw [paths, sum_sigma, cost, mul_assoc, aux]
  refine sum_le_sum fun i hi => ?_
  have il := mem_range.1 hi
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  refine (sum_vertices_le (r := (n:ℝ)⁻¹) (K := K) (by positivity)
    (by rw [mul_inv_cancel₀ (by positivity)]) (i+2) S (by unfold K; omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by unfold K; simp; positivity) (by omega)) (by positivity)

/-- A uniform bound on the sum over all triples, even without connectivity
once the vertex cost has been extracted. -/
theorem triples (hn : 0 < n) :
    ∑ u ∈ paths n L, ∑ v ∈ near L (E u), ∑ w ∈ near L (E u ∪ E v),
      (n:ℝ)⁻¹^#(V u ∪ V v ∪ V w) ≤ cost L^3 := by
  have c : 0 ≤ cost L := by unfold cost; positivity
  have b : ∑ u ∈ paths n L, (n:ℝ)⁻¹^#(V u) ≤ cost L := by
    simpa using extend (L := L) hn ∅ (by simp)
  have a (u : Word n) (hu : u ∈ paths n L) :
      ∑ v ∈ near L (E u), (n:ℝ)⁻¹^#(V u ∪ V v) ≤ cost L*(n:ℝ)⁻¹^#(V u) :=
    (sum_le_sum_of_subset_of_nonneg (near_sub _) fun _ _ _ => by positivity).trans
      (extend hn _ (by have := vertices_bound hu; omega))
  have d (u : Word n) (hu : u ∈ paths n L) (v : Word n) (hv : v ∈ near L (E u)) :
      ∑ w ∈ near L (E u ∪ E v), (n:ℝ)⁻¹^#(V u ∪ V v ∪ V w) ≤ cost L*(n:ℝ)⁻¹^#(V u ∪ V v) :=
    (sum_le_sum_of_subset_of_nonneg (near_sub _) fun _ _ _ => by positivity).trans
      (extend hn _ ((card_union_le _ _).trans (by
        have := vertices_bound hu; have := vertices_bound (near_sub _ hv); omega)))
  refine (sum_le_sum fun u hu => sum_le_sum (d u hu)).trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum a) c).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b c) c).trans_eq (by ring)

end SparseEdge.Walks.PathWave
