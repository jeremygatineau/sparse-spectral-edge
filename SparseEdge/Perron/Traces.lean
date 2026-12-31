module

public import SparseEdge.Perron.Cycles
public import SparseEdge.Perron.Entries
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The traces of the powers

For small independent centered entries (`Entries P X q`) whose mean modulus is at most C/n,

    E |Tr Xᵏ| ≤ 2k q^(k/2)+Cᵏ(k+2)ᵏ⁺¹/n      (`trace_mean`).

The closed walks are sorted by `closed_cases`.

* The cycles of length k: two of them are orthogonal unless they are rotations of each other. So their sum has the second
  moment kqᵏ.
* A cycle of length l ≤ k/2 which is repeated has a weight of mean modulus qᵏ⁻ˡn⁻ˡ, and there are nˡ of them.
* All other walks have more edges than vertices. The sum of the mean moduli is O(1/n).

The bound on the mean modulus is needed for the last kind only. A second moment is not needed there, which shortens the
argument on paper. -/
open Finset Matrix MeasureTheory
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Matrix (Fin n) (Fin n) ℝ} {q C : ℝ}

/-- The mean modulus from the second moment. -/
lemma mean_abs_le {f : Ω → ℝ} (mf : AEStronglyMeasurable f P) (hf : Integrable (fun w => f w^2) P) {M : ℝ} (M0 : 0 < M)
    (h : ∫ w, f w^2 ∂P ≤ M^2) : ∫ w, |f w| ∂P ≤ M := by
  have b (w : Ω) : |f w| ≤ (f w^2/M+M)/2 := by
    rw [← sq_abs (f w), le_div_iff₀ two_pos, div_add' _ _ _ M0.ne', le_div_iff₀ M0]
    nlinarith [sq_nonneg (|f w|-M)]
  have i : Integrable (fun w => (f w^2/M+M)/2) P := ((hf.div_const M).add (integrable_const M)).div_const 2
  have ia : Integrable (fun w => |f w|) P :=
    i.mono' mf.norm (.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact b w)
  refine (integral_mono ia i b).trans ?_
  rw [integral_div, integral_add (hf.div_const M) (integrable_const M), integral_div, integral_const, probReal_univ,
    one_smul]
  have := div_le_div_of_nonneg_right h M0.le
  rw [sq, mul_div_cancel_right₀ _ M0.ne'] at this
  linarith

namespace Entries

lemma weight_integrable (h : Entries P X q) (v : Fin (k+1) → Fin n) : Integrable (fun w => weight (X w) v) P := by
  simp only [weight_eq]; exact h.integrable univ _

lemma weight_mul_integrable (h : Entries P X q) (v v' : Fin (k+1) → Fin n) :
    Integrable (fun w => weight (X w) v*weight (X w) v') P := by
  simp only [weight_eq, ← prod_mul_distrib, ← pow_add]; exact h.integrable univ _

/-- The mean modulus of a weight. -/
lemma weight_abs (h : Entries P X q) (v : Fin (k+1) → Fin n) :
    ∫ w, |weight (X w) v| ∂P = ∏ e ∈ edges v, ∫ w, |X w e.1 e.2|^uses v e ∂P := by
  simp only [weight_eq, abs_prod, abs_pow]
  rw [h.product (f := fun e x => |x|^uses v e) fun e => by fun_prop, prod_subset (subset_univ (edges v))]
  intro e _ he
  simp [uses_eq_zero.2 he]

/-- Higher moments of an entry. -/
lemma higher (h : Entries P X q) (q0 : 0 ≤ q) (i j : Fin n) {m : ℕ} (hm : 2 ≤ m) :
    ∫ w, |X w i j|^m ∂P ≤ q^(m-1)/n := by
  have i2 : Integrable (fun w => X w i j^2) P := by simpa using h.integrable {(i, j)} fun _ => 2
  calc _ ≤ ∫ w, q^(m-2)*X w i j^2 ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun w => by positivity) (i2.const_mul _) (.of_forall fun w => ?_)
        dsimp only
        rw [← sq_abs, ← Nat.sub_add_cancel hm, pow_add, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h.bound w i j) _) (sq_nonneg _)
    _ ≤ q^(m-2)*(q/n) := by rw [integral_const_mul]; gcongr; exact h.variance i j
    _ = _ := by rw [show m-1 = m-2+1 by lia, pow_succ]; ring

/-- Moments of an entry, without the factor q. -/
lemma lower (h : Entries P X q) (q1 : q ≤ 1) (abs : ∀ i j, ∫ w, |X w i j| ∂P ≤ C/n) (i j : Fin n) {m : ℕ} (hm : m ≠ 0) :
    ∫ w, |X w i j|^m ∂P ≤ C/n := by
  have i1 : Integrable (fun w => |X w i j|) P := by simpa using (h.integrable {(i, j)} fun _ => 1).abs
  refine le_trans (integral_mono_of_nonneg (.of_forall fun w => by positivity) i1 (.of_forall fun w => ?_)) (abs i j)
  exact pow_le_of_le_one (abs_nonneg _) ((h.bound w i j).trans q1) hm

end Entries

open Classical in
/-- **The cycles that are traversed once.** -/
lemma cycles_moment (h : Entries P X q) (q0 : 0 ≤ q) (hn : 0 < n) (hk : 0 < k) :
    ∫ w, (∑ v ∈ cycles n k, weight (X w) v)^2 ∂P ≤ k*q^k := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pair (v v' : Fin (k+1) → Fin n) (hv : v ∈ cycles n k) (hv' : v' ∈ cycles n k) :
      ∫ w, weight (X w) v*weight (X w) v' ∂P ≤ if edges v' = edges v then (q/n)^k else 0 := by
    simp only [weight_eq, ← prod_mul_distrib, ← pow_add]
    rw [h.monomial]
    split_ifs with e
    · rw [← prod_subset (subset_univ (edges v)) fun e' _ he => ?_]
      · refine (prod_le_prod₀ (g := fun _ => q/n) (fun e' he => ?_) fun e' he => ?_).trans_eq
          (by rw [prod_const, cycle_edges hv])
        all_goals
          have a : uses v e' ≠ 0 := fun z => uses_eq_zero.1 z he
          have b : uses v' e' ≠ 0 := fun z => uses_eq_zero.1 z (e ▸ he)
          have a' := cycle_uses hv e'
          have b' := cycle_uses hv' e'
          rw [show uses v e'+uses v' e' = 2 by lia]
        · exact integral_nonneg fun w => sq_nonneg _
        · exact h.variance _ _
      · simp [uses_eq_zero.2 he, uses_eq_zero.2 (e ▸ he : e' ∉ edges v')]
    · obtain ⟨e', he⟩ : ∃ e', ¬(e' ∈ edges v ↔ e' ∈ edges v') := by
        by_contra! z; exact e (Finset.ext z).symm
      refine (prod_eq_zero (mem_univ e') ?_).le
      have a' := cycle_uses hv e'
      have b' := cycle_uses hv' e'
      rw [← not_iff_not, ← uses_eq_zero, ← uses_eq_zero] at he
      rw [show uses v e'+uses v' e' = 1 by lia]
      simpa using h.centered e'.1 e'.2
  simp only [sq (∑ v ∈ cycles n k, _), sum_mul_sum]
  rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun v' _ => h.weight_mul_integrable v v']
  calc _ ≤ ∑ v ∈ cycles n k, k*(q/n)^k := by
        refine sum_le_sum fun v hv => ?_
        rw [integral_finsetSum _ fun v' _ => h.weight_mul_integrable v v']
        refine (sum_le_sum fun v' hv' => pair v v' hv hv').trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        gcongr
        exact card_rotations hk hv
    _ ≤ n^k*(k*(q/n)^k) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_cycles hk
    _ = _ := by rw [div_pow]; field_simp

open Classical in
/-- **The repeated cycles.** -/
lemma repeats_mean (h : Entries P X q) (q0 : 0 < q) (q1 : q ≤ 1) (hn : 0 < n) (l : ℕ) :
    ∑ v : Fin (k+1) → Fin n with Repeats v l, ∫ w, |weight (X w) v| ∂P ≤ √q^k := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hl : 2*l ≤ k
  · have one (v : Fin (k+1) → Fin n) (hv : Repeats v l) : ∫ w, |weight (X w) v| ∂P ≤ q^(k-l)*(1/n)^l := by
      have total : ∑ e ∈ edges v, uses v e = k := by
        have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := edges v) (f := edge v)
          fun i _ => mem_coe.2 (mem_image_of_mem _ (mem_univ i))
        rw [card_univ, Fintype.card_fin] at this
        exact this.symm
      have sub : ∑ e ∈ edges v, (uses v e-1) = k-l := by
        rw [sum_tsub_distrib _ fun e he => by have := hv.twice e he; lia, total]
        simp [hv.card]
      rw [h.weight_abs, ← sub, ← hv.card, ← prod_pow_eq_pow_sum, ← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun e _ => integral_nonneg fun w => by positivity) fun e he => ?_
      rw [mul_one_div]
      exact h.higher q0.le _ _ (hv.twice e he)
    calc _ ≤ ∑ v : Fin (k+1) → Fin n with Repeats v l, q^(k-l)*(1/n:ℝ)^l :=
          sum_le_sum fun v hv => one v (mem_filter.1 hv).2
      _ ≤ n^l*(q^(k-l)*(1/n)^l) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_repeats l
      _ = √q^(2*(k-l)) := by rw [pow_mul, Real.sq_sqrt q0.le, div_pow, one_pow]; field_simp
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg q) (Real.sqrt_le_one.2 q1) (by lia)
  · rw [filter_eq_empty_iff.2 fun v _ hv => hl hv.le, sum_empty]
    positivity

open Classical in
/-- **The walks with more edges than vertices.** -/
lemma rest_mean (h : Entries P X q) (q1 : q ≤ 1) (hC : 1 ≤ C) (abs : ∀ i j, ∫ w, |X w i j| ∂P ≤ C/n) (hn : 0 < n) :
    ∑ v : Fin (k+1) → Fin n with #(vertices v)+1 ≤ #(edges v), ∫ w, |weight (X w) v| ∂P ≤ C^k*(k+2)^(k+1)/n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have one (v : Fin (k+1) → Fin n) (hv : #(vertices v)+1 ≤ #(edges v)) :
      ∫ w, |weight (X w) v| ∂P ≤ C^k/n*(n:ℝ)⁻¹^#(vertices v) := by
    have c : #(edges v) ≤ k := card_image_le.trans (by simp)
    rw [h.weight_abs]
    calc _ ≤ ∏ e ∈ edges v, C/n := prod_le_prod₀ (fun e _ => integral_nonneg fun w => by positivity) fun e he =>
          h.lower q1 abs _ _ fun z => uses_eq_zero.1 z he
      _ = C^#(edges v)*(n:ℝ)⁻¹^#(edges v) := by rw [prod_const, div_eq_mul_inv, mul_pow]
      _ ≤ C^k*(n:ℝ)⁻¹^(#(vertices v)+1) := mul_le_mul (pow_le_pow_right₀ hC c)
          (pow_le_pow_of_le_one (by positivity) n1 hv) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have s := sum_vertices_le (n := n) (r := (n:ℝ)⁻¹) (by positivity) (by rw [mul_inv_cancel₀ n0.ne']) (K := k+1) (k+1) ∅
    (by simp)
  simp only [empty_union, card_empty, pow_zero, mul_one] at s
  calc _ ≤ ∑ v : Fin (k+1) → Fin n with #(vertices v)+1 ≤ #(edges v), C^k/n*(n:ℝ)⁻¹^#(vertices v) :=
        sum_le_sum fun v hv => one v (mem_filter.1 hv).2
    _ ≤ ∑ v : Fin (k+1) → Fin n, C^k/n*(n:ℝ)⁻¹^#(vertices v) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ C^k/n*((k+1:ℕ)+1:ℝ)^(k+1) := by rw [← mul_sum]; gcongr
    _ = _ := by push_cast; ring

/-- **The traces of the powers** of a matrix with small independent centered entries. -/
theorem trace_mean (h : Entries P X q) (q0 : 0 < q) (q1 : q ≤ 1) (hC : 1 ≤ C)
    (abs : ∀ i j, ∫ w, |X w i j| ∂P ≤ C/n) (hn : 0 < n) (hk : 0 < k) :
    ∫ w, |(X w^k).trace| ∂P ≤ 2*k*√q^k+C^k*(k+2)^(k+1)/n := by
  classical
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have s0 : 0 < √q := Real.sqrt_pos.2 q0
  have int (v : Fin (k+1) → Fin n) := h.weight_integrable v
  have main : ∫ w, |∑ v ∈ cycles n k, weight (X w) v| ∂P ≤ k*√q^k := by
    refine mean_abs_le (integrable_finsetSum _ fun v _ => int v).aestronglyMeasurable ?_ (by positivity)
      ((cycles_moment h q0.le hn hk).trans ?_)
    · simp only [sq (∑ v ∈ cycles n k, _), sum_mul_sum]
      exact integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun v' _ => h.weight_mul_integrable v v'
    · rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt q0.le]
      gcongr
      nlinarith
  -- the pointwise bound
  let A := fun w => ∑ l ∈ Icc 1 k, ∑ v : Fin (k+1) → Fin n with Repeats v l, |weight (X w) v|
  let B := fun w => ∑ v : Fin (k+1) → Fin n with #(vertices v)+1 ≤ #(edges v), |weight (X w) v|
  have point (w : Ω) : |(X w^k).trace| ≤ |∑ v ∈ cycles n k, weight (X w) v|+(A w+B w) := by
    rw [trace_pow, ← sum_filter_add_sum_filter_not (closed n k) fun v => Function.Injective fun i : Fin k => v i.castSucc]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
    let g (v : Fin (k+1) → Fin n) : ℝ := (∑ l ∈ Icc 1 k, if Repeats v l then |weight (X w) v| else 0)+
      if #(vertices v)+1 ≤ #(edges v) then |weight (X w) v| else 0
    have e0 (p : Prop) [Decidable p] (v : Fin (k+1) → Fin n) : 0 ≤ if p then |weight (X w) v| else 0 := by
      split_ifs; exacts [abs_nonneg _, le_rfl]
    have g0 (v) : 0 ≤ ∑ l ∈ Icc 1 k, if Repeats v l then |weight (X w) v| else 0 := sum_nonneg fun l _ => e0 _ v
    have cover (v) (hv : v ∈ closed n k ∧ ¬Function.Injective fun i : Fin k => v i.castSucc) : |weight (X w) v| ≤ g v := by
      rcases closed_cases hk hv.1 with a | ⟨l, a⟩ | a
      · exact absurd a hv.2
      · have := single_le_sum (f := fun l => if Repeats v l then |weight (X w) v| else 0) (s := Icc 1 k)
          (fun l _ => e0 _ v) (mem_Icc.2 ⟨a.pos, by have := a.le; lia⟩ : l ∈ Icc 1 k)
        simp only [a, ite_true] at this
        exact this.trans (le_add_of_nonneg_right (e0 _ v))
      · simp only [g, a, ite_true]
        exact le_add_of_nonneg_left (g0 v)
    refine (sum_le_sum fun v hv => cover v (mem_filter.1 hv)).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun v _ _ => add_nonneg (g0 v) (e0 _ v)).trans_eq ?_)
    simp only [A, B, sum_add_distrib, sum_filter]
    rw [sum_comm]
  have iA : Integrable A P := integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun v _ => (int v).abs
  have iB : Integrable B P := integrable_finsetSum _ fun v _ => (int v).abs
  have i0 : Integrable (fun w => |∑ v ∈ cycles n k, weight (X w) v|) P := (integrable_finsetSum _ fun v _ => int v).abs
  have iAB : Integrable (fun w => A w+B w) P := iA.add iB
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i0.add iAB) (.of_forall point)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i0 iAB, integral_add iA iB]
  have a : ∫ w, A w ∂P ≤ k*√q^k := by
    simp only [A]
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun v _ => (int v).abs]
    refine (sum_le_card_nsmul _ _ (√q^k) fun l _ => ?_).trans_eq (by simp)
    rw [integral_finsetSum _ fun v _ => (int v).abs]
    exact repeats_mean h q0 q1 hn l
  have b : ∫ w, B w ∂P ≤ C^k*(k+2)^(k+1)/n := by
    simp only [B]
    rw [integral_finsetSum _ fun v _ => (int v).abs]
    exact rest_mean h q1 hC abs hn
  linarith

end SparseEdge.Perron
