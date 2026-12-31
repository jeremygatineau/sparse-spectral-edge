module

public import SparseEdge.Tools.InProbability
public import SparseEdge.Walks.Moment
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The growth rate and the centered walks

Let a_k = 1ᵀAᵏ1/(n dᵏ) be the normalized number of walks and t_j = 1ᵀĀʲ1/(n dʲ) the same for the centered matrix
Ā = A - (d/n)·11ᵀ. Sorting the walks by the first use of the rank one part gives the recursion

    a_{k+1} - a_k = ∑_{i=1}^{k+1} t_i + ∑_{i=1}^k t_i (a_{k-i} - 1)      (`normalized_succ`).

By `walkMean_second_moment` the t_i are of order n^(-1/2) in probability. So a_k → 1, the second sum is O(1/n), and
√n(a_{k+1}/a_k - 1) is close to √n ∑ t_i. This is `growth_sub_walkStat`. -/
open Finset Matrix MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Walks
open SingularValues

/-! ### The recursion -/

section algebra
variable {n : ℕ}

lemma pow_add_expand {R : Type*} [Ring R] (M N : R) (k : ℕ) :
    (M+N)^k = M^k+∑ i ∈ range k, M^i*N*(M+N)^(k-1-i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', pow_succ', add_mul]
    nth_rw 1 [ih]
    rw [mul_add, ← pow_succ', mul_sum]
    simp only [pow_zero, one_mul, add_tsub_cancel_right, tsub_zero, add_assoc]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ', show k-(i+1) = k-1-i by lia]
    simp only [mul_assoc]

lemma total_add (M N : Matrix (Fin n) (Fin n) ℝ) : total (M+N) = total M+total N := by
  simp [total, sum_add_distrib]

lemma total_sum (s : Finset ℕ) (M : ℕ → Matrix (Fin n) (Fin n) ℝ) : total (∑ i ∈ s, M i) = ∑ i ∈ s, total (M i) := by
  simp only [total, Matrix.sum_apply]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

/-- A matrix with constant entries separates the two factors. -/
lemma total_const (M N : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    total (M*(of fun _ _ => p)*N) = p*(total M*total N) := by
  have e (i j) : (M*(of fun _ _ => p)*N : Matrix (Fin n) (Fin n) ℝ) i j = p*((∑ a, M i a)*∑ b, N b j) := by
    simp only [Matrix.mul_apply, of_apply, ← sum_mul, ← mul_sum]; ring
  simp only [total, e, ← mul_sum, ← sum_mul]
  rw [sum_comm (f := fun i j => N i j)]

/-- The normalized number of walks. -/
def normalized (d : ℝ) (k : ℕ) (A : Sample n) : ℝ := walks A k/(n*d^k)

lemma total_one : total (1 : Matrix (Fin n) (Fin n) ℝ) = n := by simp [total, Matrix.one_apply]

lemma normalized_zero (hn : 0 < n) (d : ℝ) (A : Sample n) : normalized d 0 A = 1 := by
  have : (n:ℝ) ≠ 0 := by positivity
  simp [normalized, walks, total_one, this]

/-- The number of walks with k+1 steps, sorted by the first use of the rank one part of A. -/
lemma walks_expand (p : ℝ) (A : Sample n) (k : ℕ) :
    walks A k = total (centered p A^k)+∑ i ∈ range k, p*(total (centered p A^i)*walks A (k-1-i)) := by
  have e : adjacency A = centered p A+of fun _ _ => p := by ext i j; simp [adjacency, centered]
  simp only [walks]
  nth_rw 1 [e]
  rw [pow_add_expand, total_add, total_sum, ← e]
  simp only [total_const]

/-- **The recursion for the number of walks.** -/
lemma normalized_succ {d : ℝ} (hd : 0 < d) (hn : 0 < n) (A : Sample n) (k : ℕ) :
    normalized d (k+1) A = normalized d k A+∑ i ∈ range (k+1), walkMean d (d/n) (i+1) A+
      ∑ i ∈ range k, walkMean d (d/n) (i+1) A*(normalized d (k-(i+1)) A-1) := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have t (i : ℕ) (hi : i ∈ range k) : d/n*(total (centered (d/n) A^(i+1))*walks A (k+1-1-(i+1)))/(n*d^(k+1)) =
      walkMean d (d/n) (i+1) A*normalized d (k-(i+1)) A := by
    have : k = i+1+(k-(i+1)) := by have := mem_range.1 hi; lia
    simp only [walkMean, normalized, add_tsub_cancel_right]
    nth_rw 2 [this]
    rw [pow_succ d (i+1+_), pow_add d (i+1)]
    field_simp
  have z : d/n*(total (centered (d/n) A^0)*walks A (k+1-1-0))/(n*d^(k+1)) = normalized d k A := by
    simp only [normalized, pow_zero, total_one, add_tsub_cancel_right, tsub_zero, pow_succ]
    field_simp
  rw [normalized, walks_expand (d/n), add_div, sum_div, sum_range_succ', z, sum_congr rfl t, sum_range_succ]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [← walkMean]
  ring

end algebra

/-! ### The limit in probability -/

variable {d : ℝ}

lemma edgeProb_eq (hd : 0 < d) {n : ℕ} (hn : d ≤ n) : (edgeProb d.toNNReal n : ℝ) = d/n := by
  simp only [edgeProb, Real.coe_toNNReal d hd.le]
  exact min_eq_left ((div_le_one (hd.trans_le hn)).2 hn)

lemma edgeProb_degree (hd : 0 < d) : Tendsto (fun n : ℕ => (n:ℝ)*edgeProb d.toNNReal n) atTop (𝓝 d) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  have := hd.trans_le hn
  rw [edgeProb_eq hd hn]; field_simp

/-- Convergence in probability for the sparse matrices. -/
abbrev sparse (d : ℝ) : Filter (Σ n, Sample n) :=
  inProbability (fun n => bernoulliMatrix n (edgeProb d.toNNReal n)) atTop

/-- The variable √n t_{i+1}. -/
def walkTerm (d : ℝ) (i : ℕ) (x : Σ n, Sample n) : ℝ := √x.1*walkMean d (d/x.1) (i+1) x.2

lemma walkTerm_moment (hd : 0 < d) (i : ℕ) :
    Tendsto (fun n => ∫ A, walkTerm d i ⟨n, A⟩^2 ∂bernoulliMatrix n (edgeProb d.toNNReal n)) atTop
      (𝓝 ((1/d)^(i+1))) := by
  refine (walkMean_second_moment hd (edgeProb_degree hd) i).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  simp only [walkTerm, edgeProb_eq hd hn]

lemma sqrt_atTop : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- A product of two variables √n t_i is o(√n). -/
lemma walkTerm_mul (hd : 0 < d) (i l : ℕ) :
    Tendsto (fun x => walkTerm d i x*walkMean d (d/x.1) (l+1) x.2) (sparse d) (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_of_mean (fun _ => abs_nonneg _) ?_)
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    (((walkTerm_moment hd i).add (walkTerm_moment hd l)).div_atTop sqrt_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have b (A : Sample n) : ‖|walkTerm d i ⟨n, A⟩*walkMean d (d/n) (l+1) A|‖ ≤
      (walkTerm d i ⟨n, A⟩^2+walkTerm d l ⟨n, A⟩^2)/√n := by
    have e : walkTerm d i ⟨n, A⟩*walkMean d (d/n) (l+1) A = walkTerm d i ⟨n, A⟩*walkTerm d l ⟨n, A⟩/√n := by
      simp only [walkTerm]; field_simp
    rw [norm_abs_eq_norm, Real.norm_eq_abs, e, abs_div, abs_of_pos s0, abs_mul, ← sq_abs (walkTerm d i _),
      ← sq_abs (walkTerm d l _)]
    gcongr
    nlinarith [sq_nonneg (|walkTerm d i ⟨n, A⟩|-|walkTerm d l ⟨n, A⟩|), sq_nonneg (|walkTerm d i ⟨n, A⟩|),
      sq_nonneg (|walkTerm d l ⟨n, A⟩|)]
  refine (le_abs_self _).trans ?_
  integrate b
  rfl

lemma walkMean_zero (hd : 0 < d) (i : ℕ) :
    Tendsto (fun x : Σ n, Sample n => walkMean d (d/x.1) (i+1) x.2) (sparse d) (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_of_mean (fun _ => abs_nonneg _) ?_)
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    (((walkTerm_moment hd i).add_const 1).div_atTop sqrt_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have b (A : Sample n) : ‖|walkMean d (d/n) (i+1) A|‖ ≤ (walkTerm d i ⟨n, A⟩^2+1)/√n := by
    have e : walkMean d (d/n) (i+1) A = walkTerm d i ⟨n, A⟩/√n := by simp only [walkTerm]; field_simp
    rw [norm_abs_eq_norm, Real.norm_eq_abs, e, abs_div, abs_of_pos s0, ← sq_abs (walkTerm d i _)]
    gcongr
    nlinarith [sq_nonneg (|walkTerm d i ⟨n, A⟩|-1)]
  refine (le_abs_self _).trans ?_
  integrate b
  rfl

lemma eventually_pos (d : ℝ) : ∀ᶠ x in sparse d, 0 < x.1 := tendsto_index.eventually (eventually_gt_atTop 0)

/-- The normalized number of walks tends to one, with an error of order n^(-1/2). -/
lemma normalized_limit (hd : 0 < d) (k : ℕ) :
    Tendsto (fun x : Σ n, Sample n => normalized d k x.2) (sparse d) (𝓝 1) ∧
      ∀ i, Tendsto (fun x => walkTerm d i x*(normalized d k x.2-1)) (sparse d) (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · constructor
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_pos d] with x hx
        rw [normalized_zero hx]
      · intro i
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_pos d] with x hx
        rw [normalized_zero hx, sub_self, mul_zero]
    have low (i : ℕ) := ih (k-(i+1)) (by lia)
    constructor
    · have := ((ih k (by lia)).1.add (tendsto_finsetSum (range (k+1)) fun i _ => walkMean_zero hd i)).add
        (tendsto_finsetSum (range k) fun i _ => (walkMean_zero hd i).mul ((low i).1.sub_const 1))
      simp only [sum_const_zero, add_zero, zero_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_pos d] with x hx
      rw [normalized_succ hd hx]
    · intro i
      have := (((ih k (by lia)).2 i).add (tendsto_finsetSum (range (k+1)) fun l _ => walkTerm_mul hd i l)).add
        (tendsto_finsetSum (range k) fun l _ => (walkMean_zero hd l).mul ((low l).2 i))
      simp only [sum_const_zero, add_zero, mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_pos d] with x hx
      rw [normalized_succ hd hx, ← mul_sum]
      simp only [mul_left_comm (walkMean d _ _ _) (walkTerm d i x)]
      rw [← mul_sum]
      ring

/-- The growth rate is close to the walk statistic, as convergence along the filter. -/
theorem growth_sub_walkStat_tendsto (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : Σ n, Sample n => growth d k x.2-walkStat d (d/x.1) k x.2) (sparse d) (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have := ((tendsto_finsetSum (range k) fun i _ => (normalized_limit hd (k-(i+1))).2 i).sub
    (tendsto_finsetSum (range (k+1)) fun i _ => (normalized_limit hd k).2 i)).div (normalized_limit hd k).1 one_ne_zero
  simp only [sum_const_zero, sub_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [eventually_pos d, (normalized_limit hd k).1.eventually_const_lt one_pos] with x hx h
  have n0 : (x.1:ℝ) ≠ 0 := by positivity
  have e : growth d (k+1) x.2 = √x.1*(normalized d (k+1) x.2/normalized d k x.2-1) := by
    simp only [growth, normalized, add_tsub_cancel_right, pow_succ]
    congr 2
    have : walks x.2 k ≠ 0 := fun h0 => by simp [normalized, h0] at h
    field_simp
  simp only [e, normalized_succ hd hx, walkStat, walkTerm, Pi.div_apply, ← sum_mul, mul_assoc √(x.1:ℝ), ← mul_sum]
  generalize (∑ i ∈ range k, walkMean d (d/x.1) (i+1) x.2*(normalized d (k-(i+1)) x.2-1)) = V,
    (∑ i ∈ range (k+1), walkMean d (d/x.1) (i+1) x.2) = U, normalized d k x.2 = F at h ⊢
  field_simp
  ring

/-- **The growth rate of the number of walks is the walk statistic up to o(1) in probability.** -/
theorem growth_sub_walkStat (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ε ≤ |growth d k A-walkStat d (d/n) k A|}) atTop (𝓝 0) := by
  have := eventually_inProbability.1 ((growth_sub_walkStat_tendsto hd hk).abs.eventually_lt_const
    (show |(0:ℝ)| < ε by simpa))
  simpa only [not_lt] using this

end SparseEdge.Walks
