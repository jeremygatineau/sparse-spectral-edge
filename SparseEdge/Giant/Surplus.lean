module

public import SparseEdge.Giant.Twice
public import SparseEdge.Giant.Tree

@[expose] public section


/-! # Sums over walks with one surplus edge

Let i be a vertex such that the set F of the vertices reached from i inside O has at most one surplus edge, and let
0 ≤ w < 1. We show that the sum over all walks from i to j inside O of w^(length) is at most 1/(1-w) (`walk_sum`).

If F is a tree there is at most one walk. Otherwise there is an edge a → b inside F without which i still reaches all of
F (`exists_cut`), and F is a tree without this edge. Then there is at most one walk from i to j that avoids the edge, and
at most one from b to j, since i reaches b. A walk which uses the edge gains a factor w each time.

It follows that a nonnegative solution of u ≤ f + wAu has norm at most σ‖f‖, where σ is |F|/(1-w) up to the choice of the
largest set (`bounded_of`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {O : Finset (Fin n)} {A : Sample n} {i j a b : Fin n} {w σ L : ℝ}

/-- The graph without the edge from a to b. -/
def del (A : Sample n) (a b : Fin n) : Sample n := fun i j => A i j && decide ((i, j) ≠ (a, b))

lemma del_iff : inside O (del A a b) i j = true ↔ inside O A i j = true ∧ (i, j) ≠ (a, b) := by
  simp only [inside_iff, del, Bool.and_eq_true, decide_eq_true_eq]; tauto

lemma reach_del (h : Reach (inside O (del A a b)) i j) : Reach (inside O A) i j :=
  Relation.ReflTransGen.mono (fun _ _ e => (del_iff.1 e).1) _ _ h

/-- **The choice of the edge.** -/
theorem exists_cut (c : Cyclic O (flip A) i) : ∃ a b, inside O A a b ∧ a ∈ below O A i ∧ b ∈ below O A i ∧
    ∀ j ∈ below O A i, Reach (inside O (del A a b)) i j := by
  obtain ⟨b, x, y, ex, ey, mx, my, h⟩ := c
  rw [inside_flip] at ex ey
  change inside O A x b = true at ex
  change inside O A y b = true at ey
  have mb : b ∈ below O A i := mem_below.2 ((mem_below.1 mx).trans (.edge ex))
  -- it is enough to reach b
  have enough {a} (hb : Reach (inside O (del A a b)) i b) : ∀ j ∈ below O A i, Reach (inside O (del A a b)) i j := by
    intro j hj
    replace hj := mem_below.1 hj
    induction hj with
    | refl => exact .refl _ _
    | @tail c e _ ed ih =>
      by_cases k : (c, e) = (a, b)
      · rw [(Prod.mk.inj k).2]; exact hb
      · exact ih.trans (.edge (del_iff.2 ⟨ed, k⟩))
  rcases h with rfl | ne
  · exact ⟨x, b, ex, mx, mb, enough (.refl _ _)⟩
  -- without both edges i still reaches b, x or y
  let D := inside O (del (del A x b) y b)
  have key : Reach D i b ∨ Reach D i x ∨ Reach D i y := by
    have hb := mem_below.1 mb
    have main : ∀ j, Reach (inside O A) i j → Reach D i j ∨ Reach D i x ∨ Reach D i y := by
      intro j hj
      induction hj with
      | refl => exact .inl (.refl _ _)
      | @tail c e _ ed ih =>
        rcases ih with ih | ih
        · by_cases k1 : (c, e) = (x, b)
          · rw [(Prod.mk.inj k1).1] at ih; exact .inr (.inl ih)
          by_cases k2 : (c, e) = (y, b)
          · rw [(Prod.mk.inj k2).1] at ih; exact .inr (.inr ih)
          exact .inl (ih.trans (.edge (del_iff.2 ⟨del_iff.2 ⟨ed, k1⟩, k2⟩)))
        · exact .inr ih
    exact main b hb
  have toy {j} (h : Reach D i j) : Reach (inside O (del A y b)) i j :=
    Relation.ReflTransGen.mono (fun _ _ e => by
      have := del_iff.1 e; exact del_iff.2 ⟨(del_iff.1 this.1).1, this.2⟩) _ _ h
  have tox {j} (h : Reach D i j) : Reach (inside O (del A x b)) i j := reach_del h
  rcases key with h | h | h
  · exact ⟨x, b, ex, mx, mb, enough (tox h)⟩
  · exact ⟨y, b, ey, my, mb, enough ((toy h).trans (.edge (del_iff.2 ⟨ex, by simpa using ne⟩)))⟩
  · exact ⟨x, b, ex, mx, mb, enough ((tox h).trans (.edge (del_iff.2 ⟨ey, by simpa using ne.symm⟩)))⟩

/-- **Without the edge the set is a tree.** -/
theorem cut_tree (t : ¬Twice O (flip A) i) (e : inside O A a b) (ma : a ∈ below O A i) (mb : b ∈ below O A i)
    (r : ∀ j ∈ below O A i, Reach (inside O (del A a b)) i j) : ¬Cyclic O (flip (del A a b)) i := by
  rintro ⟨c, x, y, ex, ey, mx, my, h⟩
  rw [inside_flip] at ex ey
  change inside O (del A a b) x c = true at ex
  change inside O (del A a b) y c = true at ey
  have sub {j} (hj : j ∈ below O (del A a b) i) : j ∈ below O A i := mem_below.2 (reach_del (mem_below.1 hj))
  have ex' := del_iff.1 ex
  have ey' := del_iff.1 ey
  have mc : c ∈ below O A i := mem_below.2 ((mem_below.1 (sub mx)).trans (.edge ex'.1))
  refine t ⟨(b, a), (c, x), fun k => ex'.2 ?_, ?_, fun j hj ji => ?_⟩
  · simp only [Prod.mk.injEq] at k ⊢; exact ⟨k.2.symm, k.1.symm⟩
  · rintro _ (rfl | rfl)
    · exact ⟨(inside_iff.1 e).1, mb, ma⟩
    · exact ⟨(inside_iff.1 ex'.1).1, mc, sub mx⟩
  · by_cases k : j = c
    · subst k
      exact ⟨y, sub my, (inside_iff.1 ey'.1).1, fun k => ey'.2 (by simp only [Prod.mk.injEq] at k ⊢; exact ⟨k.2, k.1⟩),
        fun k => (h.resolve_left ji) (by simp only [Prod.mk.injEq] at k; exact k.2.symm)⟩
    · obtain ⟨l, rl, el⟩ := (Relation.ReflTransGen.cases_tail (r j hj)).resolve_left ji
      have el := del_iff.1 el
      exact ⟨l, mem_below.2 (reach_del rl), (inside_iff.1 el.1).1,
        fun k => el.2 (by simp only [Prod.mk.injEq] at k ⊢; exact ⟨k.2, k.1⟩),
        fun k' => k (by simp only [Prod.mk.injEq] at k'; exact k'.1)⟩

lemma paths_add (k m : ℕ) (i j : Fin n) : paths O A (k+m) i j = ∑ l, paths O A k i l*paths O A m l j := by
  simp only [paths, pow_add, Matrix.mul_apply]

lemma reach_paths (h : Reach (inside O A) i j) : ∃ m, paths O A m i j ≠ 0 := by
  induction h with
  | refl => exact ⟨0, by simp [paths_zero]⟩
  | @tail b c _ e ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m+1, fun h => hm ?_⟩
    rw [paths_succ, sum_eq_zero_iff] at h
    have := h b (mem_univ b)
    rwa [ite_eq_left e, mul_one] at this

/-- In a tree there is also at most one walk from every other vertex of the tree. -/
lemma paths_le_of_reach (t : ¬Cyclic O (flip A) i) (r : Reach (inside O A) i b) (N : ℕ) (j : Fin n) :
    ∑ k ∈ range N, paths O A k b j ≤ 1 := by
  obtain ⟨m, hm⟩ := reach_paths r
  calc _ ≤ ∑ k ∈ range N, paths O A (m+k) i j := sum_le_sum fun k _ => by
        rw [paths_add]
        exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)).trans
          (single_le_sum (f := fun l => paths O A m i l*paths O A k l j) (fun _ _ => Nat.zero_le _) (mem_univ b))
    _ ≤ ∑ k ∈ range (m+N), paths O A k i j := by
        rw [sum_range_add]; exact Nat.le_add_left _ _
    _ ≤ 1 := paths_le t _ j

/-- **The sum over all walks.** -/
theorem walk_sum (t : ¬Twice O (flip A) i) (w0 : 0 ≤ w) (w1 : w < 1) (N : ℕ) (j : Fin n) :
    ∑ k ∈ range N, w^k*(paths O A k i j : ℝ) ≤ if j ∈ below O A i then (1-w)⁻¹ else 0 := by
  have s0 : 0 < 1-w := by linarith
  split_ifs with hj
  swap
  · refine (sum_eq_zero fun k _ => ?_).le
    rw [show paths O A k i j = 0 by by_contra c; exact hj (paths_reach c)]; simp
  by_cases c : Cyclic O (flip A) i
  swap
  · calc _ ≤ ∑ k ∈ range N, (paths O A k i j : ℝ) := sum_le_sum fun k _ =>
          mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ w0 w1.le)
      _ ≤ 1 := by exact_mod_cast paths_le c N j
      _ ≤ _ := (one_le_inv₀ s0).2 (by linarith)
  obtain ⟨a, b, e, ma, mb, r⟩ := exists_cut c
  have T := cut_tree t e ma mb r
  let g (N : ℕ) (x j : Fin n) : ℝ := ((∑ k ∈ range N, paths O (del A a b) k x j : ℕ) : ℝ)
  have g1 (N j) : g N i j ≤ 1 := by simp only [g]; exact_mod_cast paths_le T N j
  have g2 (N j) : g N b j ≤ 1 := by simp only [g]; exact_mod_cast paths_le_of_reach T (r b mb) N j
  have g0 (N x j) : 0 ≤ g N x j := Nat.cast_nonneg _
  have gs (N x j) : g (N+1) x j = (if x = j then 1 else 0)+∑ l, g N x l*(if inside O (del A a b) l j then 1 else 0) := by
    simp only [g]
    rw [sum_range_succ', paths_zero]
    simp only [paths_succ]
    rw [sum_comm]
    push_cast
    rw [add_comm]; congr 1
    exact sum_congr rfl fun l _ => by rw [sum_mul]
  -- one induction for all j
  have main (N) : ∀ j, ∑ k ∈ range N, w^k*(paths O A k i j : ℝ) ≤ g N i j+w*(1-w)⁻¹*g N b j := by
    induction N with
    | zero => intro j; simp [g]
    | succ N ih =>
      intro j
      have fs : ∑ k ∈ range (N+1), w^k*(paths O A k i j : ℝ) = (if i = j then 1 else 0)+
          w*∑ l, (∑ k ∈ range N, w^k*(paths O A k i l : ℝ))*(if inside O A l j then 1 else 0) := by
        rw [sum_range_succ', paths_zero]
        simp only [paths_succ]
        push_cast
        rw [add_comm]; congr 1
        · simp
        · simp only [sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
      have split (l) : (if inside O A l j then (1:ℝ) else 0) =
          (if inside O (del A a b) l j then 1 else 0)+if l = a then (if b = j then 1 else 0) else 0 := by
        by_cases h1 : inside O A l j
        · by_cases h2 : (l, j) = (a, b)
          · have h3 : ¬inside O (del A a b) l j := fun h => (del_iff.1 h).2 h2
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
            simp only at h1 h3 ⊢
            simp [h1, h3]
          · have h3 : inside O (del A a b) l j := del_iff.2 ⟨h1, h2⟩
            have : ¬(l = a ∧ b = j) := fun h => h2 (by rw [h.1, h.2])
            by_cases h4 : l = a
            · have h5 : ¬b = j := fun h => this ⟨h4, h⟩
              simp [h1, h3, h5]
            · simp [h1, h3, h4]
        · have h3 : ¬inside O (del A a b) l j := fun h => h1 (del_iff.1 h).1
          have : ¬(l = a ∧ b = j) := fun h => h1 (by rw [h.1, ← h.2]; exact e)
          by_cases h4 : l = a
          · have h5 : ¬b = j := fun h => this ⟨h4, h⟩
            simp [h1, h3, h5]
          · simp [h1, h3, h4]
      have one : ∑ k ∈ range N, w^k*(paths O A k i a : ℝ) ≤ (1-w)⁻¹ := by
        refine (ih a).trans ?_
        calc _ ≤ 1+w*(1-w)⁻¹*1 := by gcongr; exacts [g1 N a, g2 N a]
          _ = _ := by field_simp; ring
      let P (x : Fin n) := ∑ l, g N x l*(if inside O (del A a b) l j then (1:ℝ) else 0)
      have P0 (x) : 0 ≤ P x := sum_nonneg fun l _ => mul_nonneg (g0 _ _ _) (by split_ifs <;> norm_num)
      have b1 : ∑ l, (∑ k ∈ range N, w^k*(paths O A k i l : ℝ))*(if inside O A l j then 1 else 0) ≤
          P i+w*(1-w)⁻¹*P b+(1-w)⁻¹*(if b = j then 1 else 0) := by
        simp only [split, mul_add, sum_add_distrib]
        refine add_le_add ?_ ?_
        · simp only [P]
          rw [mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun l _ => ?_
          rw [← mul_assoc, ← add_mul]
          exact mul_le_mul_of_nonneg_right (ih l) (by split_ifs <;> norm_num)
        · simp only [mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]
          split_ifs
          · exact one
          · exact le_rfl
      rw [fs, gs, gs]
      change _ ≤ _+P i+w*(1-w)⁻¹*(_+P b)
      have b3 := mul_le_mul_of_nonneg_left b1 w0
      have b5 := mul_le_mul_of_nonneg_right w1.le (P0 i)
      have b6 := mul_le_mul_of_nonneg_right w1.le (show 0 ≤ w*(1-w)⁻¹*P b from
        mul_nonneg (by positivity) (P0 b))
      linarith
  refine (main N j).trans ?_
  calc _ ≤ 1+w*(1-w)⁻¹*1 := by gcongr; exacts [g1 N j, g2 N j]
    _ = _ := by field_simp; ring

/-! ### Nonnegative solutions -/

/-- Schur's test for a matrix with nonnegative entries. -/
lemma schur {G : Fin n → Fin n → ℝ} (G0 : ∀ i j, 0 ≤ G i j) (r : ∀ i, ∑ j, G i j ≤ σ) (c : ∀ j, ∑ i, G i j ≤ σ)
    (f : Fin n → ℝ) : ∑ i, (∑ j, G i j*f j)^2 ≤ σ^2*∑ j, f j^2 := by
  calc _ ≤ ∑ i, σ*∑ j, G i j*f j^2 := by
        refine sum_le_sum fun i _ => ?_
        have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun j => G i j*f j) (f := fun j => G i j)
          (g := fun j => G i j*f j^2) (fun j _ => G0 i j) (fun j _ => mul_nonneg (G0 i j) (sq_nonneg _))
          (fun j _ => by ring_nf; rfl)
        refine this.trans (mul_le_mul_of_nonneg_right (r i) (sum_nonneg fun j _ => mul_nonneg (G0 i j) (sq_nonneg _)))
    _ = σ*∑ j, (∑ i, G i j)*f j^2 := by
        rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun j _ => by rw [sum_mul]
    _ ≤ σ*∑ j, σ*f j^2 := by
        rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨x⟩⟩
        · simp
        have s0 : 0 ≤ σ := (sum_nonneg fun j _ => G0 x j).trans (r x)
        gcongr with j; exact c j
    _ = _ := by rw [← mul_sum]; ring

/-- A nonnegative solution u of u ≤ f+wAu inside O is bounded by f. -/
def Bounded (w : ℝ) (O : Finset (Fin n)) (A : Sample n) (σ : ℝ) : Prop := ∀ u f : Fin n → ℝ, (∀ i, 0 ≤ u i) →
  (∀ i, 0 ≤ f i) → (∀ i, u i ≤ f i+w*∑ j, if inside O A i j then u j else 0) → ∑ i, u i^2 ≤ σ^2*∑ i, f i^2

lemma Bounded.mono {O' : Finset (Fin n)} (h : Bounded w O A σ) (w0 : 0 ≤ w) (sub : O' ⊆ O) : Bounded w O' A σ := by
  refine fun u f u0 f0 e => h u f u0 f0 fun i => (e i).trans ?_
  gcongr with j
  split_ifs with a b b
  · exact le_rfl
  · obtain ⟨x, y, z⟩ := inside_iff.1 a
    exact absurd (inside_iff.2 ⟨x, sub y, sub z⟩) b
  · exact u0 j
  · exact le_rfl

lemma above_outside {v : Fin n} (hv : v ∉ O) : above O A v = {v} := by
  ext i
  rw [mem_above, mem_singleton]
  refine ⟨fun h => ?_, fun h => by rw [h]; exact .refl _ _⟩
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, e⟩
  · exact h.symm
  · exact absurd (inside_iff.1 e).2.2 hv

/-- **The bound for the solutions.** -/
theorem bounded_of (t : ∀ i ∈ O, ¬Twice O (flip A) i) (L1 : 1 ≤ L) (hb : ∀ i ∈ O, (#(below O A i) : ℝ) ≤ L)
    (ha : ∀ i ∈ O, (#(above O A i) : ℝ) ≤ L) (w0 : 0 ≤ w) (w1 : w < 1) : Bounded w O A (L*(1-w)⁻¹) := by
  have s0 : 0 < 1-w := by linarith
  have t' (i) : ¬Twice O (flip A) i := by
    by_cases hi : i ∈ O
    · exact t i hi
    rintro ⟨e₁, e₂, ne, he, -⟩
    have h1 := he e₁ (.inl rfl)
    have h2 := he e₂ (.inr rfl)
    rw [above_outside hi, mem_singleton, mem_singleton] at h1 h2
    exact ne (Prod.ext (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm))
  have hb' (i) : (#(below O A i) : ℝ) ≤ L := by
    by_cases hi : i ∈ O
    · exact hb i hi
    · rw [below, above_outside hi]; simpa using L1
  have ha' (i) : (#(above O A i) : ℝ) ≤ L := by
    by_cases hi : i ∈ O
    · exact ha i hi
    · rw [above_outside hi]; simpa using L1
  have nn (i j k) : 0 ≤ w^k*(paths O A k i j : ℝ) := by positivity
  have sm (i j) : Summable fun k => w^k*(paths O A k i j : ℝ) :=
    summable_of_sum_range_le (nn i j) fun N => (walk_sum (t' i) w0 w1 N j).trans
      (show _ ≤ (1-w)⁻¹ by split_ifs; exacts [le_rfl, by positivity])
  let G (i j : Fin n) : ℝ := ∑' k, w^k*(paths O A k i j : ℝ)
  have G0 (i j) : 0 ≤ G i j := tsum_nonneg (nn i j)
  have G1 (i j) : G i j ≤ if j ∈ below O A i then (1-w)⁻¹ else 0 :=
    (sm i j).tsum_le_of_sum_range_le fun N => walk_sum (t' i) w0 w1 N j
  have row (i) : ∑ j, G i j ≤ L*(1-w)⁻¹ := by
    refine (sum_le_sum fun j _ => G1 i j).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; gcongr; exact hb' i
  have col (j) : ∑ i, G i j ≤ L*(1-w)⁻¹ := by
    refine (sum_le_sum fun i _ => G1 i j).trans ?_
    have flip (i) : j ∈ below O A i ↔ i ∈ above O A j := mem_below.trans mem_above.symm
    simp only [flip]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; gcongr; exact ha' j
  intro u f u0 f0 h
  -- the iteration
  have iter (i) (N : ℕ) : u i ≤ ∑ j, (∑ k ∈ range N, w^k*(paths O A k i j : ℝ))*f j+∑ j, w^N*(paths O A N i j : ℝ)*u j := by
    induction N with
    | zero => simp [paths_zero]
    | succ N ih =>
      refine ih.trans ?_
      have e : ∑ j, w^(N+1)*(paths O A (N+1) i j : ℝ)*u j =
          ∑ j, w^N*(paths O A N i j : ℝ)*(w*∑ l, if inside O A j l then u l else 0) := by
        simp only [paths_succ]; push_cast
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      rw [e]
      simp only [sum_range_succ, add_mul, sum_add_distrib]
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h j) (nn i j N)
  have le (i) : u i ≤ ∑ j, G i j*f j := by
    have lim : Filter.Tendsto (fun N => ∑ j, G i j*f j+∑ j, w^N*(paths O A N i j : ℝ)*u j) Filter.atTop
        (nhds (∑ j, G i j*f j+∑ j, 0*u j)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => (sm i j).tendsto_atTop_zero.mul_const _)
    simp only [zero_mul, sum_const_zero, add_zero] at lim
    refine ge_of_tendsto' lim fun N => (iter i N).trans ?_
    gcongr with j
    · exact f0 j
    · exact (sm i j).sum_le_tsum _ fun k _ => nn i j k
  calc _ ≤ ∑ i, (∑ j, G i j*f j)^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (u0 i) (le i) 2
    _ ≤ _ := schur G0 row col f

end SparseEdge.Giant
