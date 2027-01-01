module

public import SparseEdge.Giant.FirstMoment

@[expose] public section


/-! # A subcritical graph

For every t > 0 the binomial probability `bin m q k` is at most t^(-k) (1+x(t-1))^m (`bin_tilt`). With t = 1/μ this is
(μe^(1-μ))^k as soon as m x/k and 1 are on opposite sides of μ (`bin_small`). As μe^(1-μ) < 1 for μ ≠ 1, large sets are
rare.

Let O have at most λ/q vertices, λ < 1. With C a constant that depends only on λ, the graph induced on O has a branching
vertex with probability at most C q (`no_branching`). The number of vertices that reach a given vertex inside O is
larger than K for some vertex with probability at most C r^K/q, r < 1 (`above_large`), the sum of the squares of these
numbers has mean at most C/q (`above_mean`), and the mean number of vertices v for which this set is not a tree with
root v is at most C (`cyclic_few`). -/
open Finset MeasureTheory Real
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ} {p : unitInterval} {O : Finset (Fin n)}

/-- One term of the binomial formula. -/
lemma bin_tilt (m k : ℕ) {t : ℝ} (ht : 0 < t) : bin m p k ≤ (t⁻¹)^k*(1+hit p k*(t-1))^m := by
  have x0 := hit_nonneg p k
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  have e : 1+hit p k*(t-1) = t*hit p k+(1-hit p k) := by ring
  rcases lt_or_ge m k with h | h
  · rw [bin, Nat.choose_eq_zero_of_lt h, e]; simp only [Nat.cast_zero, zero_mul]; positivity
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), e, add_pow]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => (t*hit p k)^j*(1-hit p k)^(m-j)*(m.choose j : ℝ))
    (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le h)))
  rw [bin, mul_pow]; ring

/-- **Exponential decay in k.** -/
theorem bin_small (m k : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : (m*hit p k-μ*k)*(μ⁻¹-1) ≤ 0) :
    bin m p k ≤ (μ*exp (1-μ))^k := by
  have x0 := hit_nonneg p k
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  have t0 := inv_pos.2 hμ
  have e : 0 ≤ 1+hit p k*(μ⁻¹-1) := by nlinarith [mul_nonneg x0 t0.le]
  refine (bin_tilt m k t0).trans ?_
  rw [inv_inv, mul_pow, ← exp_nat_mul]
  gcongr
  calc _ ≤ exp (hit p k*(μ⁻¹-1))^m := by gcongr; linarith [add_one_le_exp (hit p k*(μ⁻¹-1))]
    _ = exp (m*hit p k*(μ⁻¹-1)) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
        have : μ*k*(μ⁻¹-1) = k*(1-μ) := by field_simp
        exact exp_le_exp.2 (by linarith)

/-- The rate μe^(1-μ) is less than one. -/
lemma rate_lt_one {μ : ℝ} (h : μ ≠ 1) : μ*exp (1-μ) < 1 := by
  have := add_one_lt_exp (sub_ne_zero.2 h)
  rw [show 1-μ = -(μ-1) by ring, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]; linarith

lemma hit_upper (k : ℕ) : hit p k ≤ k*p := by
  have := one_add_mul_le_pow (a := -(p:ℝ)) (by linarith [p.2.2]) k
  unfold hit; rw [← sub_eq_add_neg] at this; linarith

/-- The subcritical case. -/
lemma bin_sub {l : ℝ} (l0 : 0 < l) (l1 : l < 1) {m : ℕ} (hm : m*(p:ℝ) ≤ l) (k : ℕ) :
    bin m p k ≤ (l*exp (1-l))^k := by
  refine bin_small m k l0 (mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.2 ((one_le_inv₀ l0).2 l1.le)))
  have a := mul_le_mul_of_nonneg_left (hit_upper (p := p) k) m.cast_nonneg
  have b := mul_le_mul_of_nonneg_right hm k.cast_nonneg
  linarith

/-- The constant: the sum of 4k²r^k. -/
def heavy (l : ℝ) : ℝ := ∑' k : ℕ, 4*((k:ℝ)^2*(l*exp (1-l))^k)

lemma heavy_summable {l : ℝ} (l0 : 0 < l) (l1 : l ≠ 1) : Summable fun k : ℕ => 4*((k:ℝ)^2*(l*exp (1-l))^k) := by
  have : ‖l*exp (1-l)‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact rate_lt_one l1
  exact Summable.mul_left 4 (summable_pow_mul_geometric_of_norm_lt_one 2 this)

lemma heavy_nonneg {l : ℝ} (l0 : 0 < l) : 0 ≤ heavy l := tsum_nonneg fun k => by positivity

section
variable {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (hO : #O*(p:ℝ) ≤ l)

include l1 hO in
private lemma small_k {k : ℕ} (hk : k ≤ #O) : k*(p:ℝ) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) p.2.1).trans (hO.trans l1.le)

include l0 l1 hO

/-- **No branching vertex.** -/
theorem no_branching : (bernoulliMatrix n p).real {A | ∃ v, Branching (inside O A) v} ≤ heavy l*p := by
  have r0 : 0 ≤ l*exp (1-l) := by positivity
  calc _ ≤ (bernoulliMatrix n p).real (⋃ k ∈ range (#O+1),
        {A | ∃ v, Branching (inside O A) v ∧ #(above O A v) = k}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        obtain ⟨v, hv⟩ := hA
        have m : v ∈ O := by obtain ⟨a, b, -, e, -⟩ := hv; exact (inside_iff.1 e).2.1
        exact Set.mem_biUnion (mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (card_le_card (above_subset m)))))
          ⟨v, hv, rfl⟩
    _ ≤ ∑ k ∈ range (#O+1), (4*((k:ℝ)^2*(l*exp (1-l))^k))*p := by
        refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k hk => ?_)
        have hk := Nat.le_of_lt_succ (mem_range.1 hk)
        refine (branching_size (small_k l1 hO hk)).trans ?_
        have := p.2.1
        calc _ ≤ (1+1)*(k:ℝ)^2*p*(l*exp (1-l))^k := by gcongr; exact bin_sub l0 l1 hO k
          _ ≤ _ := by
            have : 0 ≤ (k:ℝ)^2*p*(l*exp (1-l))^k := by positivity
            linarith
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((heavy_summable l0 l1.ne).sum_le_tsum _ fun k _ => by positivity) p.2.1

/-- **Few vertices are not the root of a tree.** -/
theorem cyclic_few : ∑ v ∈ O, (bernoulliMatrix n p).real {A | Cyclic O A v} ≤ heavy l := by
  have r0 : 0 ≤ l*exp (1-l) := by positivity
  calc _ ≤ ∑ v ∈ O, ∑ k ∈ range (#O+1), (bernoulliMatrix n p).real {A | #(above O A v) = k ∧ Cyclic O A v} := by
        refine sum_le_sum fun v hv => ?_
        refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
        exact Set.mem_biUnion (x := #(above O A v))
          (mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (card_le_card (above_subset hv))))) ⟨rfl, hA⟩
    _ = ∑ k ∈ range (#O+1), ∑ v ∈ O, (bernoulliMatrix n p).real {A | #(above O A v) = k ∧ Cyclic O A v} := sum_comm
    _ ≤ ∑ k ∈ range (#O+1), 4*((k:ℝ)^2*(l*exp (1-l))^k) := by
        refine sum_le_sum fun k hk => ?_
        have hk := Nat.le_of_lt_succ (mem_range.1 hk)
        refine (cyclic_size (small_k l1 hO hk)).trans ?_
        calc _ ≤ (1+1)^2*(k:ℝ)^2*(l*exp (1-l))^k := by gcongr; exact bin_sub l0 l1 hO k
          _ = _ := by ring
    _ ≤ _ := (heavy_summable l0 l1.ne).sum_le_tsum _ fun k _ => by positivity

/-- **No vertex is reached by many.** -/
theorem above_large (p0 : 0 < (p:ℝ)) (K : ℕ) : (bernoulliMatrix n p).real {A | ∃ v ∈ O, K ≤ #(above O A v)} ≤
    2/p*(l*exp (1-l))^K/(1-l*exp (1-l)) := by
  have r0 : 0 ≤ l*exp (1-l) := by positivity
  have r1 := rate_lt_one l1.ne
  calc _ ≤ ∑ v ∈ O, ∑ k ∈ range (#O+1), (bernoulliMatrix n p).real {A | #(above O A v) = K+k} := by
        refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun v _ => measureReal_biUnion_finset_le _ _))
        obtain ⟨v, hv, h⟩ := hA
        exact Set.mem_biUnion hv (Set.mem_biUnion (x := #(above O A v)-K)
          (mem_coe.2 (mem_range.2 (by have := card_le_card (above_subset (A := A) hv); lia)))
          (show #(above O A v) = K+(#(above O A v)-K) by lia))
    _ = ∑ k ∈ range (#O+1), ∑ v ∈ O, (bernoulliMatrix n p).real {A | #(above O A v) = K+k} := sum_comm
    _ ≤ ∑ k ∈ range (#O+1), 2/p*(l*exp (1-l))^K*(l*exp (1-l))^k := by
        refine sum_le_sum fun k hk => ?_
        by_cases h : K+k ≤ #O
        · refine (above_size (small_k l1 hO h) p0).trans ?_
          rw [mul_assoc, ← pow_add]
          calc _ ≤ (1+1)/(p:ℝ)*(l*exp (1-l))^(K+k) := by gcongr; exact bin_sub l0 l1 hO _
            _ = _ := by norm_num
        · rw [sum_eq_zero fun v hv => ?_]
          · positivity
          · rw [show {A : Sample n | #(above O A v) = K+k} = ∅ from Set.eq_empty_of_forall_notMem fun A hA =>
              h ((show #(above O A v) = K+k from hA) ▸ card_le_card (above_subset hv)), measureReal_empty]
    _ ≤ _ := by
        rw [← mul_sum, div_eq_mul_inv (2/(p:ℝ)*_)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one r0 r1]
        exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun k _ => by positivity

/-- **The mean of the sum of the squares of the numbers of vertices above a vertex.** -/
theorem above_mean (p0 : 0 < (p:ℝ)) :
    ∑ v ∈ O, ∫ A, (#(above O A v) : ℝ)^2 ∂bernoulliMatrix n p ≤ heavy l/p := by
  have r0 : 0 ≤ l*exp (1-l) := by positivity
  have one (v) (hv : v ∈ O) : ∫ A, (#(above O A v) : ℝ)^2 ∂bernoulliMatrix n p =
      ∑ k ∈ range (#O+1), (k:ℝ)^2*(bernoulliMatrix n p).real {A | #(above O A v) = k} := by
    have e (A : Sample n) : (#(above O A v) : ℝ)^2 =
        ∑ k ∈ range (#O+1), (k:ℝ)^2*Set.indicator {A : Sample n | #(above O A v) = k} (1 : Sample n → ℝ) A := by
      rw [sum_eq_single_of_mem #(above O A v) (mem_range.2 (Nat.lt_succ_of_le (card_le_card (above_subset hv))))
        fun k _ ne => by simp [ne.symm]]
      simp
    mean_simp [e]
    exact sum_congr rfl fun k _ => by rw [integral_indicator_one (Set.toFinite _).measurableSet]
  rw [sum_congr rfl one, sum_comm]
  simp only [← mul_sum]
  calc _ ≤ ∑ k ∈ range (#O+1), 4*((k:ℝ)^2*(l*exp (1-l))^k)/p := by
        refine sum_le_sum fun k hk => ?_
        have hk := Nat.le_of_lt_succ (mem_range.1 hk)
        calc _ ≤ (k:ℝ)^2*((1+1)/p*(l*exp (1-l))^k) := by
              gcongr; exact (above_size (small_k l1 hO hk) p0).trans (by gcongr; exact bin_sub l0 l1 hO k)
          _ ≤ (k:ℝ)^2*(4/p*(l*exp (1-l))^k) := by gcongr; norm_num
          _ = _ := by ring
    _ ≤ _ := by
        rw [← sum_div]; gcongr
        exact (heavy_summable l0 l1.ne).sum_le_tsum _ fun k _ => by positivity

end
end SparseEdge.Giant
