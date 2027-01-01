module

public import SparseEdge.Giant.WalkCount
public import SparseEdge.Giant.Tree

@[expose] public section


/-!
# Sums over the trees in the outer set

The vertices reached from a vertex i of O inside O form a tree, except for a bounded number of i in the mean
(`few_bad`). Let a_j be the number of vertices which reach j inside O. The sum of a_j² over j is of order n
(`squares_likely`), so the number of pairs (i,j), where j is reached from i, is of order n (`sizes`). There is at most
one walk from a good vertex i to each j (`steps_good`).
-/
open Finset Real MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d p : ℝ} {O : Finset (Fin n)} {A : Sample n}

open Classical in
/-- The vertices of O from which one does not see a tree. -/
def bad (O : Finset (Fin n)) (A : Sample n) : Finset (Fin n) := {i ∈ O | Cyclic O (flip A) i}

lemma good_tree {i : Fin n} (hi : i ∈ O) (h : i ∉ bad O A) : ¬Cyclic O (flip A) i := fun c =>
  h (by classical exact mem_filter.2 ⟨hi, c⟩)

lemma bad_congr {B : Sample n} (h : inside O A = inside O B) : bad O A = bad O B := by
  have f : inside O (flip A) = inside O (flip B) := by rw [inside_flip, inside_flip, h]
  have c : Cyclic O (flip A) = Cyclic O (flip B) := by funext i; simp only [Cyclic, f, above_congr f]
  unfold bad; rw [c]

/-- The pairs of vertices connected inside O. -/
def pairs (O : Finset (Fin n)) (A : Sample n) : ℝ := ∑ i ∈ O, (#(below O A i) : ℝ)

/-- **There are few bad vertices.** -/
theorem few_bad (hd : 1 < d) (h : Root d p) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → (#(bad O x.2) : ℝ) ≤ log x.1 := by
  have d0 : 0 < d := by linarith
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine outer_likely_inside (R := fun n O A => (#(bad O A) : ℝ) ≤ log n) hd h
    (tendsto_const_nhds.div_atTop lg : Tendsto (fun n : ℕ => heavy ((1+d*p)/2)/log n) atTop (𝓝 0))
    (fun n O A B e b => by rwa [← bad_congr e]) (margin_pos hd h) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d, lg.eventually_gt_atTop 0]
    with n hn dn L O hO
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have sub := hO.sub hn d0.le hq
  rw [margin_sub hd] at sub
  have mean : ∫ A, (#(bad O A) : ℝ) ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤ heavy ((1+d*p)/2) := by
    refine le_trans (le_of_eq ?_) (cyclic_few l0 l1 sub)
    have e (A : Sample n) : (#(bad O A) : ℝ) =
        ∑ i ∈ O, Set.indicator {A : Sample n | Cyclic O (flip A) i} (1 : Sample n → ℝ) A := by
      classical
      rw [bad, card_filter]; push_cast
      exact sum_congr rfl fun i _ => by rw [Set.indicator_apply]; rfl
    mean_simp [e]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    exact flip_law.measureReal_preimage (s := {A | Cyclic O A i}) (Set.toFinite _).measurableSet.nullMeasurableSet
  exact (markov (fun A => Nat.cast_nonneg _) L).trans (by gcongr)

/-- The sum of the squares of the numbers of vertices which reach a given vertex inside O. -/
def squares (O : Finset (Fin n)) (A : Sample n) : ℝ := ∑ j ∈ O, (#(above O A j) : ℝ)^2

lemma pairs_le (O : Finset (Fin n)) (A : Sample n) : pairs O A ≤ squares O A := by
  classical
  have e {i : Fin n} (hi : i ∈ O) : #(below O A i) = ∑ j ∈ O, if Reach (inside O A) i j then 1 else 0 := by
    rw [← card_filter]; congr 1; ext j
    rw [mem_below, mem_filter]; exact ⟨fun h => ⟨above_subset hi (mem_below.2 h), h⟩, fun h => h.2⟩
  have f {j : Fin n} (hj : j ∈ O) : #(above O A j) = ∑ i ∈ O, if Reach (inside O A) i j then 1 else 0 := by
    rw [← card_filter]; congr 1; ext i
    rw [mem_above, mem_filter]; exact ⟨fun h => ⟨above_subset hj (mem_above.2 h), h⟩, fun h => h.2⟩
  calc _ = ((∑ j ∈ O, #(above O A j) : ℕ) : ℝ) := by
        rw [pairs, ← Nat.cast_sum, sum_congr rfl fun i hi => e hi, sum_congr rfl fun j hj => f hj, sum_comm]
    _ ≤ _ := by push_cast; exact sum_le_sum fun j _ => by exact_mod_cast Nat.le_self_pow two_ne_zero _

/-- **The sum of the squares has order n.** -/
theorem squares_likely (hd : 1 < d) (h : Root d p) {η : ℝ} (hη : 0 < η) : ∃ C, 0 < C ∧
    ∀ᶠ n in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬∀ O w, Split A O w → squares O A ≤ C*n} ≤ η := by
  have d0 : 0 < d := by linarith
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have H := heavy_nonneg l0
  let C := (heavy ((1+d*p)/2)+1)/d*(3/η)
  have C0 : 0 < C := by positivity
  refine ⟨C, C0, ?_⟩
  have key := outer_prob_inside (R := fun n O A => squares O A ≤ C*n) hd h (show 0 < η/3 by positivity)
    (fun n O A B e b => by simpa only [squares, above_congr e] using b) (margin_pos hd h) ?_
  · filter_upwards [key] with n hn; linarith
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn dn O hO
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have sub := hO.sub hn d0.le hq
  rw [margin_sub hd] at sub
  have mean := above_mean l0 l1 sub (by rw [hq]; positivity)
  rw [hq, ← integral_finsetSum _ fun _ _ => .of_finite] at mean
  refine (markov (fun A => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    ((div_le_div_of_nonneg_right mean (by positivity)).trans ?_)
  simp only [C]
  rw [div_div_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  have : η/3*(d*((heavy ((1+d*p)/2)+1)/d*(3/η)*n)) = (heavy ((1+d*p)/2)+1)*n := by field_simp
  rw [this]; gcongr; linarith

/-- **The number of pairs connected inside O has order n.** -/
theorem sizes (hd : 1 < d) (h : Root d p) {η : ℝ} (hη : 0 < η) : ∃ C, 0 < C ∧
    ∀ᶠ n in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬∀ O w, Split A O w → pairs O A ≤ C*n} ≤ η := by
  obtain ⟨C, C0, hC⟩ := squares_likely hd h hη
  refine ⟨C, C0, hC.mono fun n hn => (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans hn⟩
  exact fun k => hA fun O w s => (pairs_le O A).trans (k O w s)

/-- The number of walks from a good vertex. -/
lemma steps_good {i : Fin n} (t : ¬Cyclic O (flip A) i) (N : ℕ) : ∑ k ∈ range N, steps O A k i ≤ #(below O A i) := by
  unfold steps
  rw [sum_comm]
  calc _ ≤ ∑ j, (if j ∈ below O A i then 1 else 0 : ℝ) := sum_le_sum fun j _ => by
        have e : ∑ k ∈ range N, (adjacency (inside O A)^k) i j = ((∑ k ∈ range N, paths O A k i j : ℕ) : ℝ) := by
          push_cast; exact sum_congr rfl fun k _ => (paths_cast k).symm
        rw [e]
        split_ifs with h
        · exact_mod_cast paths_le t N j
        · rw [sum_eq_zero fun k _ => by_contra fun c => h (paths_reach c)]; simp
    _ = _ := by simp

lemma steps_nonneg (k : ℕ) (i : Fin n) : 0 ≤ steps O A k i :=
  sum_nonneg fun j _ => by rw [← paths_cast]; positivity

/-- The number of walks from an arbitrary vertex. -/
lemma steps_le (k : ℕ) (i : Fin n) : steps O A k i ≤ (#(below O A i) : ℝ)^k := by
  induction k with
  | zero => simp [steps, Matrix.one_apply]
  | succ k ih =>
    have e : steps O A (k+1) i = ∑ l, (adjacency (inside O A)^k) i l*∑ j, adjacency (inside O A) l j := by
      simp only [steps, pow_succ, Matrix.mul_apply, mul_sum]; exact sum_comm
    rw [e, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _))
    rw [steps, sum_mul]
    refine sum_le_sum fun l _ => ?_
    by_cases z : paths O A k i l = 0
    · rw [← paths_cast, z]; simp
    have hl := mem_below.1 (paths_reach z)
    refine mul_le_mul_of_nonneg_left ?_ (by rw [← paths_cast]; positivity)
    calc _ ≤ ∑ j, (if j ∈ below O A i then 1 else 0 : ℝ) := sum_le_sum fun j _ => by
          by_cases c : inside O A l j
          · rw [ite_eq_left (mem_below.2 (hl.trans (.edge c)))]; simp [adjacency, c]
          · simp only [adjacency, Matrix.of_apply, c]; split_ifs <;> simp_all
      _ = _ := by simp

end SparseEdge.Giant
