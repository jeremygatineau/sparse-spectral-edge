module

public import SparseEdge.Giant.Concentration
public import SparseEdge.Giant.Coordinates
public import SparseEdge.Giant.Outer

@[expose] public section


/-! # The inverse of a block without an inverse of the matrix

Let N be a matrix and O a set of indices such that ‖u‖ ≤ s‖N[O,O]u‖ for all u supported on O. Then N[O,O] is invertible
and its inverse S = `block O N` has the norm at most s (`block_unit`, `block_bound`). If N_ij = 0 for all i ∈ F and
j ∈ O \ F, then S_ij = 0 for i ∈ F and j ∉ F, since the inverse of a block triangular matrix is block triangular
(`block_support`).

For the shifted matrix of a graph S_ij ≠ 0 only if j is reached from i inside O (`outer_support`). The rows of the good
vertices are sums over trees. The bad rows are few and have norm at most s. So up to a small error the sum of the
squares of the entries and the sum of the entries are sums over the walks from the good vertices (`outer_square`,
`outer_plain`), and the j-th column sum is at most the number of vertices above j (`outer_col`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {O F : Finset (Fin n)} {N : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} {i j : Fin n}

section
variable (low : ∀ u, lift (ind O) u = u → ‖u‖ ≤ s*‖lift (ind O*N) u‖)
include low

/-- The block, completed by the identity, is invertible. -/
lemma block_complete : (ind O*N*ind O+(1-ind O))*(ind O*N*ind O+(1-ind O))⁻¹ = 1 := by
  set T := ind O*N*ind O+(1-ind O)
  have i := ind_mul_ind (J := O)
  have a : ind O*T = ind O*N*ind O := by simp only [T, mul_add, mul_sub, mul_one, ← mul_assoc, i, sub_self, add_zero]
  have b : ind O+(1-ind O)*T = 1 := by
    simp only [T, sub_mul, mul_add, mul_sub, mul_one, one_mul, ← mul_assoc, i]; abel
  refine mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ?_))
  refine (injective_iff_map_eq_zero (mulVecLin T)).2 fun v hv => ?_
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hu : lift T u = 0 := WithLp.ofLp_injective _ hv
  have c : lift (ind O) u = 0 := by
    have := low _ (ind_idem u)
    rw [← lift_mul, ← a, lift_mul, hu, map_zero, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have e : u = lift (ind O) u+lift ((1-ind O)*T) u := by
    rw [← LinearMap.add_apply, ← map_add, b]; exact WithLp.ofLp_injective _ (by simp)
  rw [c, lift_mul, hu, map_zero, add_zero] at e
  exact congrArg WithLp.ofLp e

/-- `block O N` is the inverse of the block. -/
lemma block_unit : ind O*N*ind O*block O N = ind O ∧ block O N*(ind O*N*ind O) = ind O := by
  have i := ind_mul_ind (J := O)
  have h : ind O*N*ind O*block O N = ind O := by
    have a : ind O*(ind O*N*ind O+(1-ind O)) = ind O*N*ind O := by
      simp only [mul_add, mul_sub, mul_one, ← mul_assoc, i, sub_self, add_zero]
    have := ring_first i (by rw [a, mul_assoc _ (ind O), i]) (block_complete low)
    rwa [a, mul_assoc (ind O*N), i] at this
  exact ⟨h, (block_eq h).2⟩

/-- **The a priori bound makes the block invertible.** -/
theorem block_inverse_of (cl : ∀ i ∈ O, ∀ j ∉ O, N i j = 0) : block O N*N = ind O ∧ ind O*N*block O N = ind O := by
  obtain ⟨a, b⟩ := block_unit low
  constructor
  · rw [← block_right, mul_assoc, ind_closed cl, b]
  · rw [← block_left, ← mul_assoc, a]

/-- **The norm of the inverse.** -/
lemma block_bound (s0 : 0 ≤ s) (u : EuclideanSpace ℂ (Fin n)) : ‖lift (block O N) u‖ ≤ s*‖u‖ := by
  have := low (lift (block O N) u) (by rw [← lift_mul, block_left])
  rw [← lift_mul, ← block_left, ← mul_assoc, (block_unit low).1, block_left] at this
  exact this.trans (by gcongr; exact ind_norm O u)

omit low in
lemma block_adj : (block O N)ᴴ = block O Nᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub,
    conjTranspose_one, ind_conj, mul_assoc]

lemma block_bound_adj (s0 : 0 ≤ s) (u : EuclideanSpace ℂ (Fin n)) : ‖lift (block O N)ᴴ u‖ ≤ s*‖u‖ := by
  rw [block_adj]; exact block_bound (apriori_adj low) s0 u

/-- The rows of the inverse. -/
lemma block_row (s0 : 0 ≤ s) (i : Fin n) : ∑ j, ‖block O N i j‖^2 ≤ s^2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (block_bound_adj low s0 (EuclideanSpace.single i 1)) 2
  rw [norm_lift] at this
  simpa using this

lemma block_entry (s0 : 0 ≤ s) (i j : Fin n) : ‖block O N i j‖ ≤ s :=
  le_of_sq_le_sq ((single_le_sum (f := fun j => ‖block O N i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (block_row low s0 i)) s0

/-- **The inverse of a triangular block is triangular.** -/
theorem block_support (hF : ∀ i ∈ F, ∀ j ∈ O, j ∉ F → N i j = 0) (hi : i ∈ F) (hj : j ∉ F) :
    block O N i j = 0 := by
  have t := (outer_block (O := F) (block_complete low) fun a ha b hb => ?_).2
  · have := congrFun (congrFun t i) j
    rw [ind_mul_apply, mul_ind_apply, ite_eq_left hi, ite_eq_right hj] at this
    rw [block, mul_ind_apply, ind_mul_apply, this]; simp
  · have ne : a ≠ b := by rintro rfl; exact hb ha
    rw [Matrix.add_apply, Matrix.sub_apply, mul_ind_apply, ind_mul_apply, one_apply_ne ne, ind, diagonal_apply_ne _ ne]
    split_ifs with x y
    · simp [hF a ha b x hb]
    all_goals simp

omit low in
lemma block_zero (h : i ∉ O) (j : Fin n) : block O N i j = 0 := by rw [← block_left, ind_mul_apply, ite_eq_right h]

end

/-! ### The shifted matrix of a graph -/
variable {A : Sample n} {d : ℝ} {ζ : ℂ} (low : ∀ u, lift (ind O) u = u → ‖u‖ ≤ s*‖lift (ind O*shifted d ζ A) u‖)

/-- If all r_i vanish outside O and are at most R, then the bad vertices contribute little to their sum. -/
lemma good_sum {E : Type*} [NormedAddCommGroup E] {r : Fin n → E} {R : ℝ} (out : ∀ i ∉ O, r i = 0)
    (bd : ∀ i ∈ O, ‖r i‖ ≤ R) : ‖∑ i, r i-∑ i ∈ O \ bad O A, r i‖ ≤ #(bad O A)*R := by
  have sub : bad O A ⊆ O := by classical exact filter_subset _ _
  rw [← sum_subset (subset_univ O) fun i _ hi => out i hi, ← sum_sdiff sub, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i hi => bd i (sub hi)).trans_eq (by rw [sum_const, nsmul_eq_mul]))

include low

/-- **The entries of the outer block are on the paths.** -/
lemma outer_support (h : outer O d ζ A i j ≠ 0) : i ∈ O ∧ j ∈ below O A i := by
  have hi : i ∈ O := by by_contra c; exact h (block_zero c j)
  refine ⟨hi, by_contra fun c => h (block_support low (fun a ha b hb nb => ?_) (self_mem_above i) c)⟩
  have ne : a ≠ b := by rintro rfl; exact nb ha
  have : A a b = false := by
    by_contra e
    exact nb (mem_below.2 ((mem_below.1 ha).trans (.edge (inside_iff.2 ⟨by simpa using e, above_subset hi ha, hb⟩))))
  simp [shifted, this, ne]

/-- **The outer block is sparse.** -/
theorem outer_sparse {C L : ℝ} (s0 : 0 ≤ s) (t : Tame C O A) (h1 : s ≤ L) (h2 : C*Real.log n ≤ L) :
    Sparse L (outer O d ζ A) := by
  have L0 : 0 ≤ L := s0.trans h1
  refine ⟨fun i j => (block_entry low s0 i j).trans h1, fun i => ?_, fun j => ?_⟩
  · by_cases hi : i ∈ O
    · exact (Nat.cast_le.2 (card_le_card fun j hj => (outer_support low (mem_filter.1 hj).2).2)).trans
        ((t.below i hi).trans h2)
    · simpa [block_zero hi] using L0
  · by_cases hj : j ∈ O
    · exact (Nat.cast_le.2 (card_le_card fun i hi =>
        mem_above.2 (mem_below.1 (outer_support low (mem_filter.1 hi).2).2))).trans ((t.above j hj).trans h2)
    · rw [filter_eq_empty_iff.2 fun i _ c => hj (above_subset (outer_support low c).1 (outer_support low c).2)]
      simpa using L0

section
variable (s0 : 0 ≤ s) (h1 : 1 ≤ ‖ζ‖^2*d)
include s0 h1

/-- The sum of the squares of all entries. -/
lemma outer_square (hd : 0 ≤ d) : |‖ζ‖^2*frob (outer O d ζ A)-
    ∑ i ∈ O \ bad O A, ∑ k ∈ range n, ((‖ζ‖^2*d)^k)⁻¹*steps O A k i| ≤ #(bad O A)*(‖ζ‖^2*s^2) := by
  have e : ‖ζ‖^2*frob (outer O d ζ A) = ∑ i, ∑ j, ‖ζ*outer O d ζ A i j‖^2 := by
    simp only [frob, norm_mul, mul_pow, mul_sum]
  rw [e, ← sum_congr rfl fun i hi => tree_row hd h1 (block_unit low).1 (mem_sdiff.1 hi).1
    (good_tree (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2), ← Real.norm_eq_abs]
  refine good_sum (fun i hi => by simp [block_zero hi]) fun i _ => ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [norm_mul, mul_pow, ← mul_sum]
  gcongr; exact block_row low s0 i

/-- The sum of all entries. -/
lemma outer_plain {K : ℝ} (hK : ∀ i ∈ O, (#(below O A i) : ℝ) ≤ K) : ‖ζ*∑ i, ∑ j, outer O d ζ A i j+
    ∑ i ∈ O \ bad O A, ∑ k ∈ range n, coef d ζ k*(steps O A k i : ℂ)‖ ≤ #(bad O A)*(‖ζ‖*(K*s)) := by
  rw [← sub_neg_eq_add, ← sum_neg_distrib, ← sum_congr rfl fun i hi => tree_sum h1 (block_unit low).1 (mem_sdiff.1 hi).1
    (good_tree (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2), mul_sum]
  simp only [mul_sum]
  refine good_sum (fun i hi => by simp [block_zero hi]) fun i hi => ?_
  rw [← mul_sum, norm_mul, ← sum_subset (subset_univ (below O A i)) fun j _ hj =>
    by_contra fun c => hj (outer_support low c).2]
  gcongr
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => block_entry low s0 i j).trans ?_)
  rw [sum_const, nsmul_eq_mul]; gcongr; exact hK i hi

/-- **The column sums.** -/
lemma outer_col (hd : 0 ≤ d) : ∑ j, ‖∑ i, outer O d ζ A i j‖^2 ≤ 2*((‖ζ‖^2)⁻¹*squares O A+(#(bad O A)*s)^2) := by
  have z0 : 0 < ‖ζ‖ := norm_pos_iff.2 (shift_ne h1)
  let r (i : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (outer O d ζ A i)
  have sum (S : Finset (Fin n)) : ‖∑ i ∈ S, r i‖^2 = ∑ j, ‖∑ i ∈ S, outer O d ζ A i j‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun j _ => ?_
    simp only [r, WithLp.ofLp_sum]; congr 2; exact Finset.sum_apply j S _
  have rest : ‖∑ i, r i-∑ i ∈ O \ bad O A, r i‖ ≤ #(bad O A)*s := by
    refine good_sum (fun i hi => ?_) fun i _ => le_of_sq_le_sq ?_ s0
    · ext j; exact block_zero hi j
    · rw [EuclideanSpace.norm_sq_eq]; exact block_row low s0 i
  have good : ‖∑ i ∈ O \ bad O A, r i‖^2 ≤ (‖ζ‖^2)⁻¹*squares O A := by
    have one (j) : ‖ζ‖*‖∑ i ∈ O \ bad O A, outer O d ζ A i j‖ ≤ #{i ∈ O | j ∈ below O A i} := by
      rw [← norm_mul, mul_sum, card_filter, Nat.cast_sum]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => ?_).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _))
      obtain ⟨a, b⟩ := mem_sdiff.1 hi
      exact (tree_entry hd h1 (block_unit low).1 a (good_tree a b) j).trans_eq (by push_cast; rfl)
    rw [sum, le_inv_mul_iff₀ (by positivity), mul_sum, squares, ← sum_subset (subset_univ O) fun j _ hj => ?_]
    · refine sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      gcongr
      exact (one j).trans (Nat.cast_le.2 (card_le_card fun i hi => mem_above.2 (mem_below.1 (mem_filter.1 hi).2)))
    · rw [sum_eq_zero fun i _ => by_contra fun c => hj ?_]
      · simp
      · obtain ⟨a, b⟩ := outer_support low c
        exact above_subset a b
  rw [← sum]
  have t := norm_add_le (∑ i, r i-∑ i ∈ O \ bad O A, r i) (∑ i ∈ O \ bad O A, r i)
  rw [sub_add_cancel] at t
  have := pow_le_pow_left₀ (norm_nonneg _) rest 2
  have := pow_le_pow_left₀ (norm_nonneg _) t 2
  linarith [sq_nonneg (‖∑ i, r i-∑ i ∈ O \ bad O A, r i‖-‖∑ i ∈ O \ bad O A, r i‖)]

end
end SparseEdge.Giant
