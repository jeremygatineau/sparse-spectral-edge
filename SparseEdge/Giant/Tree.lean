module

public import SparseEdge.Giant.WalkCount
public import SparseEdge.Giant.Blocks
public import SparseEdge.Giant.Components

@[expose] public section


/-! # The rows of the outer block

Let S be the inverse of the block M[O,O] of M = A/√d - z, |z|√d ≥ 1, and let i be a vertex of O such that the vertices F
reached from i inside O form a tree with root i. Then there is at most one walk from i to each vertex j (`paths_le`),
and none with |F| or more steps. So the expansion of S in powers of A ends, and

    z S_ij = -(z√d)^(-k)  if there is a walk with k steps from i to j,   S_ij = 0 otherwise.

This gives |z S_ij| ≤ 1 (`tree_entry`), the square of the norm of the row (`tree_row`) and its sum (`tree_sum`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {O : Finset (Fin n)} {A : Sample n} {i j : Fin n}

/-- The number of walks with k steps from i to j inside O. -/
def paths (O : Finset (Fin n)) (A : Sample n) (k : ℕ) (i j : Fin n) : ℕ :=
  ((of fun i j => if inside O A i j then 1 else 0 : Matrix (Fin n) (Fin n) ℕ)^k) i j

/-- The vertices reached from i inside O. -/
abbrev below (O : Finset (Fin n)) (A : Sample n) (i : Fin n) : Finset (Fin n) := above O (flip A) i

lemma mem_below : j ∈ below O A i ↔ Reach (inside O A) i j := by rw [mem_above, inside_flip, reach_flip]

lemma paths_zero : paths O A 0 i j = if i = j then 1 else 0 := by simp [paths, Matrix.one_apply]

lemma paths_succ (k : ℕ) : paths O A (k+1) i j = ∑ l, paths O A k i l*if inside O A l j then 1 else 0 := by
  simp [paths, pow_succ, Matrix.mul_apply]

lemma paths_cast (k : ℕ) : ((paths O A k i j : ℕ) : ℝ) = (adjacency (inside O A)^k) i j := by
  have : adjacency (inside O A) =
      (of fun i j => if inside O A i j then 1 else 0 : Matrix (Fin n) (Fin n) ℕ).map (Nat.castRingHom ℝ) := by
    ext i j; simp [adjacency]
  rw [this, ← Matrix.map_pow]; rfl

/-- A walk is a path. -/
lemma paths_reach {k : ℕ} (h : paths O A k i j ≠ 0) : j ∈ below O A i := by
  induction k generalizing j with
  | zero =>
    rw [paths_zero] at h
    have : i = j := by by_contra c; simp [c] at h
    subst this; exact self_mem_above _
  | succ k ih =>
    rw [paths_succ] at h
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
    have e : inside O A l j := by by_contra c; simp [c] at hl
    exact mem_below.2 ((mem_below.1 (ih (left_ne_zero_of_mul hl))).trans (.edge e))

section tree
variable (t : ¬Cyclic O (flip A) i)
include t

/-- **At most one walk leads to each vertex.** -/
theorem paths_le (N : ℕ) (j : Fin n) : ∑ k ∈ range N, paths O A k i j ≤ 1 := by
  -- a vertex has at most one incoming edge from the set, and the root has none
  have tree {a b c : Fin n} (ha : a ∈ below O A i) (hb : b ∈ below O A i) (ea : inside O A a c) (eb : inside O A b c) :
      c ≠ i ∧ a = b := by
    by_contra h
    refine t ⟨c, a, b, by rw [inside_flip]; exact ea, by rw [inside_flip]; exact eb, ha, hb, ?_⟩
    by_contra h'; push Not at h'; exact h ⟨h'.1, h'.2⟩
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    have e : ∑ k ∈ range (N+1), paths O A k i j =
        ∑ l, (∑ k ∈ range N, paths O A k i l)*(if inside O A l j then 1 else 0)+if i = j then 1 else 0 := by
      rw [sum_range_succ', paths_zero]
      simp only [paths_succ, sum_mul]
      rw [sum_comm]
    rw [e]
    by_cases c : ∃ l, (∑ k ∈ range N, paths O A k i l)*(if inside O A l j then 1 else 0) ≠ 0
    · obtain ⟨l, hl⟩ := c
      have mem {l} (hl : (∑ k ∈ range N, paths O A k i l)*(if inside O A l j then 1 else 0) ≠ 0) :
          l ∈ below O A i ∧ inside O A l j := by
        obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hl)
        exact ⟨paths_reach hk, by by_contra c; simp [c] at hl⟩
      obtain ⟨m, el⟩ := mem hl
      rw [sum_eq_single_of_mem l (mem_univ _) fun l' _ ne => by
        by_contra h; exact ne (tree (mem h).1 m (mem h).2 el).2, ite_eq_right (tree m m el el).1.symm, ite_eq_left el]
      simpa using ih l
    · push Not at c
      rw [sum_eq_zero fun l _ => c l]; split_ifs <;> simp

/-- **There are no long walks.** -/
theorem paths_end {N : ℕ} (hN : #(below O A i) ≤ N) (j : Fin n) : paths O A N i j = 0 := by
  by_contra h
  have back : ∀ k ≤ N, ∃ j, paths O A k i j ≠ 0 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨j, h⟩
    | of_succ k _ ih =>
      obtain ⟨j, hj⟩ := ih
      rw [paths_succ] at hj
      obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hj
      exact ⟨l, left_ne_zero_of_mul hl⟩
  have a : N+1 ≤ ∑ k ∈ range (N+1), ∑ j, paths O A k i j := by
    calc N+1 = ∑ k ∈ range (N+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun k hk => by
        obtain ⟨j, hj⟩ := back k (Nat.le_of_lt_succ (mem_range.1 hk))
        exact (Nat.one_le_iff_ne_zero.2 hj).trans (single_le_sum (f := fun j => paths O A k i j) (by simp) (mem_univ j))
  have b : ∑ k ∈ range (N+1), ∑ j, paths O A k i j ≤ #(below O A i) := by
    rw [sum_comm, ← sum_subset (subset_univ (below O A i)) fun j _ hj => sum_eq_zero fun k _ => by
      by_contra c; exact hj (paths_reach c)]
    exact (sum_le_sum fun j _ => paths_le t _ j).trans (by simp)
  lia

end tree

/-! ### The expansion of the block -/
section block
variable {d : ℝ} {z : ℂ} (hd : 0 ≤ d) (h1 : 1 ≤ ‖z‖^2*d) {S : Matrix (Fin n) (Fin n) ℂ}
  (hS : ind O*shifted d z A*ind O*S = ind O)

/-- The coefficient of the walks with k steps. -/
def coef (d : ℝ) (z : ℂ) (k : ℕ) : ℂ := ((z*√d)^k)⁻¹

include hd in
lemma coef_sq (k : ℕ) : ‖coef d z k‖^2 = ((‖z‖^2*d)^k)⁻¹ := by
  have : ‖(√d:ℂ)‖ = √d := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [coef, norm_inv, norm_pow, norm_mul, this, inv_pow, ← pow_mul, mul_comm k, pow_mul, mul_pow, Real.sq_sqrt hd]

include hd h1 in
lemma coef_le (k : ℕ) : ‖coef d z k‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [coef_sq hd, one_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

include h1 in
lemma shift_ne : z ≠ 0 := by rintro rfl; norm_num at h1

include h1 hS in
/-- One step of the expansion. -/
lemma block_step {l : Fin n} (hl : l ∈ O) (j : Fin n) :
    z*S l j = (z*√d)⁻¹*∑ m, (if inside O A l m then 1 else 0 : ℕ)*(z*S m j)-if l = j then 1 else 0 := by
  have z0 := shift_ne h1
  have h := congrFun (congrFun hS l) j
  have e : ind O l j = if l = j then 1 else 0 := by
    by_cases c : l = j
    · subst c; simp [ind, hl]
    · simp [ind, c]
  rw [e, Matrix.mul_apply] at h
  have t (m) : (ind O*shifted d z A*ind O) l m*S m j =
      (z*√d : ℂ)⁻¹*((if inside O A l m then 1 else 0 : ℕ)*(z*S m j))-(if l = m then z*S m j else 0) := by
    rw [mul_ind_apply, ind_mul_apply, ite_eq_left hl, mul_inv]
    by_cases a : m ∈ O
    · rcases eq_or_ne l m with rfl | c
      · by_cases b : A l l <;> simp [shifted, inside, hl, b]; field_simp
      · by_cases b : A l m <;> simp [shifted, inside, hl, a, b, c]; field_simp
    · have : l ≠ m := by rintro rfl; exact a hl
      simp [inside, a, this]
  rw [sum_congr rfl fun m _ => t m, sum_sub_distrib, ← mul_sum, sum_ite_eq] at h
  simp only [mem_univ, ite_true] at h
  rw [← h]; ring

include h1 hS in
/-- The expansion with a remainder. -/
lemma block_expand (hi : i ∈ O) (N : ℕ) (j : Fin n) : z*S i j =
    -∑ k ∈ range N, coef d z k*paths O A k i j+coef d z N*∑ l, paths O A N i l*(z*S l j) := by
  induction N with
  | zero => simp [paths_zero, coef]
  | succ N ih =>
    rw [ih, sum_range_succ]
    have t (l) : (paths O A N i l : ℂ)*(z*S l j) = (z*√d)⁻¹*∑ m, paths O A N i l*
        ((if inside O A l m then 1 else 0 : ℕ)*(z*S m j))-paths O A N i l*if l = j then 1 else 0 := by
      by_cases h : paths O A N i l = 0
      · simp [h]
      have hl : l ∈ O := above_subset hi (paths_reach h)
      conv_lhs => rw [block_step h1 hS hl j]
      rw [← mul_sum]; ring
    have u : ∑ l, ∑ m, (paths O A N i l : ℂ)*((if inside O A l m then 1 else 0 : ℕ)*(z*S m j)) =
        ∑ m, paths O A (N+1) i m*(z*S m j) := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [paths_succ]; push_cast; rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl fun l _ => t l, sum_sub_distrib, ← mul_sum, u]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, coef, pow_succ, mul_inv]
    ring

variable (hi : i ∈ O) (t : ¬Cyclic O (flip A) i)
include h1 hS hi t

/-- **The row of a tree.** -/
theorem tree_formula (j : Fin n) : z*S i j = -∑ k ∈ range n, coef d z k*paths O A k i j := by
  rw [block_expand h1 hS hi n j, sum_eq_zero (s := univ) fun l _ => ?_, mul_zero, add_zero]
  rw [paths_end t ((card_le_univ _).trans_eq (Fintype.card_fin n))]; simp

include hd
/-- The entries are at most one and vanish outside the tree. -/
theorem tree_entry (j : Fin n) : ‖z*S i j‖ ≤ if j ∈ below O A i then 1 else 0 := by
  rw [tree_formula h1 hS hi t, norm_neg]
  have a : ‖∑ k ∈ range n, coef d z k*paths O A k i j‖ ≤ ((∑ k ∈ range n, paths O A k i j : ℕ) : ℝ) := by
    push_cast
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (coef_le hd h1 k)
  split_ifs with h
  · exact a.trans (by exact_mod_cast paths_le t n j)
  · refine a.trans (le_of_eq ?_)
    rw [sum_eq_zero fun k _ => ?_, Nat.cast_zero]
    by_contra c; exact h (paths_reach c)

/-- **The norm of the row.** -/
theorem tree_row : ∑ j, ‖z*S i j‖^2 = ∑ k ∈ range n, ((‖z‖^2*d)^k)⁻¹*steps O A k i := by
  have one (j) : ‖z*S i j‖^2 = ∑ k ∈ range n, ((‖z‖^2*d)^k)⁻¹*(paths O A k i j : ℝ) := by
    rw [tree_formula h1 hS hi t, norm_neg]
    have le := paths_le t n j
    by_cases c : ∃ k ∈ range n, paths O A k i j ≠ 0
    · obtain ⟨k, hk, h⟩ := c
      have other : ∀ l ∈ range n, l ≠ k → paths O A l i j = 0 := fun l hl ne => by
        by_contra h'
        have := (add_le_sum (f := fun k => paths O A k i j) (fun _ _ => Nat.zero_le _) hl hk ne).trans le
        have := Nat.one_le_iff_ne_zero.2 h; have := Nat.one_le_iff_ne_zero.2 h'; lia
      have e : paths O A k i j = 1 := by
        have := (single_le_sum (f := fun k => paths O A k i j) (fun _ _ => Nat.zero_le _) hk).trans le
        have := Nat.one_le_iff_ne_zero.2 h; lia
      rw [sum_eq_single_of_mem k hk fun l hl ne => by rw [other l hl ne]; simp,
        sum_eq_single_of_mem k hk fun l hl ne => by rw [other l hl ne]; simp, e]
      simp [coef_sq hd]
    · push Not at c
      rw [sum_eq_zero fun k hk => by rw [c k hk]; simp, sum_eq_zero fun k hk => by rw [c k hk]; simp]; simp
  simp only [one]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [steps, mul_sum]; exact sum_congr rfl fun j _ => by rw [paths_cast]

omit hd in
/-- The sum of the row. -/
theorem tree_sum : ∑ j, z*S i j = -∑ k ∈ range n, coef d z k*(steps O A k i : ℝ) := by
  simp only [tree_formula h1 hS hi t, sum_neg_distrib]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun k _ => by
    rw [steps, Complex.ofReal_sum, mul_sum]; exact sum_congr rfl fun j _ => by rw [← paths_cast]; simp

end block
end SparseEdge.Giant
