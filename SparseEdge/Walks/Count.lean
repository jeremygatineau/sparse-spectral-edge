module

public import SparseEdge.Walks.Paths

@[expose] public section


/-! # Walks which return to a vertex

The union of two walks which both visit some vertex twice has at least as many edges as vertices
(`vertices_le_edges`). On the other hand the sum of n^(-number of vertices) over all pairs of walks is bounded
(`sum_vertices`). So the walks of this kind contribute O(1) to the second moment of the number of walks
(`returning_second_moment`), while the main term is of order n. -/
open Finset Matrix MeasureTheory
noncomputable section
namespace SparseEdge.Walks
open SingularValues

variable {n i j : ℕ}

/-- The set of the vertices of a walk. -/
def vertices (v : Fin j → Fin n) : Finset (Fin n) := univ.image v

lemma vertices_cons (x : Fin n) (v : Fin j → Fin n) :
    vertices (Fin.cons x v : Fin (j+1) → Fin n) = insert x (vertices v) := by
  ext y; simp [vertices, Fin.exists_fin_succ, eq_comm]

lemma edges_cons (x : Fin n) (v : Fin (j+1) → Fin n) :
    edges (Fin.cons x v : Fin (j+2) → Fin n) = insert (x, v 0) (edges v) := by
  ext y; simp [edges, Fin.exists_fin_succ, edge_cons, edge_cons_zero, eq_comm]

lemma mem_vertices (v : Fin j → Fin n) (t : Fin j) : v t ∈ vertices v := mem_image_of_mem _ (mem_univ t)

lemma edges_mem {v : Fin (j+1) → Fin n} {e : Fin n × Fin n} (h : e ∈ edges v) :
    e.1 ∈ vertices v ∧ e.2 ∈ vertices v := by
  obtain ⟨t, -, rfl⟩ := mem_image.1 h
  exact ⟨mem_vertices _ _, mem_vertices _ _⟩

/-- Add a walk to a graph with at least as many edges as vertices. The property persists, unless the walk has
distinct vertices and does not meet the graph. -/
lemma add_walk {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (h : #V ≤ #E) :
    ∀ {j : ℕ} (v : Fin (j+1) → Fin n), #(V ∪ vertices v) ≤ #(E ∪ edges v) ∨
      v.Injective ∧ Disjoint V (vertices v) ∧ #(V ∪ vertices v) ≤ #(E ∪ edges v)+1 := by
  intro j
  induction j with
  | zero =>
    intro v
    have e : vertices v = {v 0} := by simp [vertices]
    by_cases hx : v 0 ∈ V
    · exact .inl (by rw [e, union_eq_left.2 (by simpa)]; exact h.trans (card_le_card subset_union_left))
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
      · exact a.trans (card_le_card (subset_insert _ _))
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

/-- **The union of two walks which return to a vertex has at least as many edges as vertices.** -/
theorem vertices_le_edges {v : Fin (i+1) → Fin n} {w : Fin (j+1) → Fin n} (hv : ¬v.Injective) (hw : ¬w.Injective) :
    #(vertices v ∪ vertices w) ≤ #(edges v ∪ edges w) := by
  have a := (add_walk (V := ∅) (E := ∅) (by simp) (by simp) v).resolve_right fun h => hv h.1
  simp only [empty_union] at a
  exact (add_walk (fun e he => edges_mem he) a w).resolve_right fun h => hw h.1

/-! ### Summation over the walks -/

lemma sum_vertices_le {r : ℝ} (r0 : 0 ≤ r) (hr : n*r ≤ 1) {K : ℕ} (j : ℕ) : ∀ S : Finset (Fin n), #S+j ≤ K →
    ∑ v : Fin j → Fin n, r^#(S ∪ vertices v) ≤ (K+1:ℝ)^j*r^#S := by
  induction j with
  | zero => intro S _; simp [vertices]
  | succ j ih =>
    intro S hS
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, vertices_cons, union_insert, ← insert_union]
    calc _ ≤ ∑ x, (K+1:ℝ)^j*r^#(insert x S) := sum_le_sum fun x _ => ih _ (by
            have := card_insert_le x S; lia)
      _ ≤ (K+1:ℝ)^j*(∑ x, ((if x ∈ S then r^#S else 0)+r*r^#S)) := by
          rw [← mul_sum]
          gcongr with x
          split_ifs with h
          · rw [insert_eq_of_mem h]; linarith [mul_nonneg r0 (pow_nonneg r0 #S)]
          · rw [card_insert_of_notMem h, pow_succ']; simp
      _ = (K+1:ℝ)^j*((#S+n*r)*r^#S) := by
          congr 1; simp [sum_add_distrib]; ring
      _ ≤ (K+1:ℝ)^j*((K+1)*r^#S) := by
          have : (#S:ℝ) ≤ K := by exact_mod_cast (by lia : #S ≤ K)
          gcongr
      _ = _ := by ring

/-- The sum of n^(-number of vertices) over all pairs of walks is bounded. -/
lemma sum_vertices {r : ℝ} (r0 : 0 ≤ r) (hr : n*r ≤ 1) (i j : ℕ) :
    ∑ v : Fin i → Fin n, ∑ w : Fin j → Fin n, r^#(vertices v ∪ vertices w) ≤ (i+j+1:ℝ)^(i+j) := by
  have c (v : Fin i → Fin n) : #(vertices v) ≤ i := card_image_le.trans (by simp)
  have a := sum_vertices_le r0 hr (K := i+j) i ∅ (by simp)
  simp only [empty_union, card_empty, pow_zero, mul_one] at a
  calc _ ≤ ∑ v : Fin i → Fin n, ((i+j:ℕ)+1:ℝ)^j*r^#(vertices v) :=
        sum_le_sum fun v _ => sum_vertices_le r0 hr j _ (by have := c v; lia)
    _ ≤ ((i+j:ℕ)+1:ℝ)^j*((i+j:ℕ)+1:ℝ)^i := by rw [← mul_sum]; gcongr
    _ = _ := by push_cast; ring

/-- The sum over the walks with distinct vertices. -/
def simpleTotal (p : ℝ) (j : ℕ) (A : Sample n) : ℝ :=
  ∑ v : Fin (j+1) → Fin n with v.Injective, weight (centered p A) v

/-- The sum over the walks which return to a vertex. -/
def returning (p : ℝ) (j : ℕ) (A : Sample n) : ℝ :=
  ∑ v : Fin (j+1) → Fin n with ¬v.Injective, weight (centered p A) v

lemma total_split (p : ℝ) (j : ℕ) (A : Sample n) : total (centered p A^j) = simpleTotal p j A+returning p j A := by
  rw [total_pow, simpleTotal, returning, sum_filter_add_sum_filter_not]

/-- **The walks which return to a vertex have a bounded second moment.** -/
theorem returning_second_moment {C : ℝ} (hC : 1 ≤ C) (p : unitInterval) (hp : 2*(p:ℝ) ≤ C/n) (hn : 0 < n) (j : ℕ) :
    ∫ A, returning p j A^2 ∂bernoulliMatrix n p ≤ C^(2*j)*(2*j+3)^(2*j+2) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have r1 : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
  have card (v : Fin (j+1) → Fin n) : #(edges v) ≤ j := card_image_le.trans (by simp)
  have t (v w : Fin (j+1) → Fin n) (hv : ¬v.Injective) (hw : ¬w.Injective) :
      ∫ A, weight (centered p A) v*weight (centered p A) w ∂bernoulliMatrix n p ≤
        C^(2*j)*(n:ℝ)⁻¹^#(vertices v ∪ vertices w) := by
    refine (le_abs_self _).trans ((mean_weight_le p v w).trans ?_)
    have e : #(edges v ∪ edges w) ≤ 2*j := (card_union_le _ _).trans (by linarith [card v, card w])
    calc _ ≤ (C*(n:ℝ)⁻¹)^#(edges v ∪ edges w) := by
          have := p.2.1
          exact pow_le_pow_left₀ (by positivity) (by rwa [← div_eq_mul_inv]) _
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul (pow_le_pow_right₀ hC e)
            (pow_le_pow_of_le_one (by positivity) r1 (vertices_le_edges hv hw)) (by positivity) (by positivity)
  simp only [returning, sq, sum_mul_sum]
  mean_simp
  calc _ ≤ ∑ v : Fin (j+1) → Fin n with ¬v.Injective, ∑ w : Fin (j+1) → Fin n with ¬w.Injective,
        C^(2*j)*(n:ℝ)⁻¹^#(vertices v ∪ vertices w) :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => t v w (mem_filter.1 hv).2 (mem_filter.1 hw).2
    _ ≤ ∑ v : Fin (j+1) → Fin n, ∑ w : Fin (j+1) → Fin n, C^(2*j)*(n:ℝ)⁻¹^#(vertices v ∪ vertices w) := by
        refine (sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ?_) <;> positivity
    _ ≤ _ := by
        simp only [← mul_sum]
        gcongr
        refine (sum_vertices (by positivity) (by rw [mul_inv_cancel₀ (by positivity)]) (j+1) (j+1)).trans_eq ?_
        push_cast; ring_nf

end SparseEdge.Walks
