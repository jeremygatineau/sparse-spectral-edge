module

public import SparseEdge.Giant.Supercritical
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The number of vertices that reach a branching vertex

For d > 1 and the root p of `Root` this number is (1-p+o(1))n for every branching vertex, with high probability
(`branching_above`). -/
open Finset MeasureTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {q : unitInterval} {d p : ℝ}

lemma inside_univ (A : Sample n) : inside univ A = A := by funext i j; simp [inside]

/-- Away from the two zeros the function 1-exp(-dy)-y is bounded below. -/
lemma Root.gap (h : Root d p) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ c, 0 < c ∧ ∀ y, δ ≤ y → y ≤ 1 → ε ≤ |y-(1-p)| →
    c ≤ |1-exp (-(d*y))-y| := by
  let K : Set ℝ := Set.Icc δ 1 ∩ {y | ε ≤ |y-(1-p)|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases K.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun y a b c => absurd (show y ∈ K from ⟨⟨a, b⟩, c⟩) (by simp [e])⟩
  obtain ⟨y, hy, m⟩ := hK.exists_isMinOn ne (show ContinuousOn (fun y => |1-exp (-(d*y))-y|) K by fun_prop)
  refine ⟨_, abs_pos.2 fun z => ?_, fun y a b c => m ⟨⟨a, b⟩, c⟩⟩
  have := h.only (hδ.trans_le hy.1.1) z
  have a : ε ≤ |y-(1-p)| := hy.2
  rw [this, sub_self, abs_zero] at a; linarith

/-- A small set. -/
lemma bin_first (hd : 1 < d) (hn : 0 < n) (hq : (q:ℝ) = d/n) {k : ℕ} (hk : (k:ℝ) ≤ (d-1)/(d*(1+d))*n) :
    bin n q k ≤ ((1+d)/2*exp (1-(1+d)/2))^k := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : 0 < (1+d)/2 := by linarith
  refine bin_small n k m0 (mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.2 (inv_le_one_of_one_le₀ (by linarith))))
  have a := hit_lower (le_refl (k*(q:ℝ)))
  have b : 1+k*(q:ℝ) ≤ 2*d/(1+d) := by
    have := mul_le_mul_of_nonneg_right hk q.2.1
    rw [hq] at this ⊢
    refine (add_le_add le_rfl this).trans_eq ?_
    field_simp; ring
  have c := a.trans (mul_le_mul_of_nonneg_right b (hit_nonneg q k))
  have e : k*(q:ℝ)*n = k*d := by rw [hq]; field_simp
  have := mul_le_mul_of_nonneg_right c n0.le
  rw [e] at this
  have f : (1+d)/2*(k*d) ≤ d*(n*hit q k) := by
    calc _ ≤ (1+d)/2*(2*d/(1+d)*hit q k*n) := by gcongr
      _ = _ := by field_simp
  have : d*((1+d)/2*k) ≤ d*(n*hit q k) := by linarith
  linarith [le_of_mul_le_mul_left this (by linarith)]

/-- **The set above a branching vertex has about (1-p)n elements.** -/
theorem branching_above (hd : 1 < d) (h : Root d p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, ∀ v, Branching x.2 v →
    |#(above univ x.2 v)-(1-p)*x.1| ≤ ε*x.1 := by
  have d0 : 0 < d := by linarith
  have δ0 : 0 < (d-1)/(d*(1+d)) := div_pos (by linarith) (by positivity)
  obtain ⟨c, c0, gap⟩ := h.gap δ0 hε
  let μ := (1+d)/2
  have μ0 : 0 < μ := by simp only [μ]; linarith
  have μ1 : μ ≠ 1 := by simp only [μ]; intro e; linarith
  let B (n : ℕ) : ℝ := (1+d)*(heavy μ*(d/n))+(1+d)*d*((n+1)*(n*exp (-(c^2/16*n))))
  have lim : Tendsto B atTop (𝓝 0) := by
    have a := (tendsto_const_div_atTop_nhds_zero_nat d).const_mul (heavy μ) |>.const_mul (1+d)
    have t (j : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^j*exp (-(c^2/16*n))) atTop (𝓝 0) := by
      have := (isLittleO_pow_exp_pos_mul_atTop (k := j) (show 0 < c^2/16 by positivity)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]; rw [exp_neg, div_eq_mul_inv]
    have b := ((t 2).add (t 1)).const_mul ((1+d)*d)
    have := a.add b
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [B]; ring
  refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ lim)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d,
    (tendsto_const_div_atTop_nhds_zero_nat (d^2)).eventually_le_const (half_pos c0)] with n hn dn small
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  generalize edgeProb d.toNNReal n = q at hq
  have r0 : 0 ≤ μ*exp (1-μ) := by positivity
  have kq {k : ℕ} (hk : k ≤ n) : k*(q:ℝ) ≤ d := by
    rw [hq, mul_div_assoc', div_le_iff₀ n0, mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) d0.le
  have piece {k : ℕ} (hk : k ≤ n) (bad : ¬|k-(1-p)*n| ≤ ε*n) :
      (1+d)*k^2*q*bin n q k ≤ (1+d)*(4*((k:ℝ)^2*(μ*exp (1-μ))^k)*(d/n))+(1+d)*d*(n*exp (-(c^2/16*n))) := by
    have b0 := bin_nonneg q n k
    have k0 : (k:ℝ) ≤ n := by exact_mod_cast hk
    rcases le_total (k:ℝ) ((d-1)/(d*(1+d))*n) with s | s
    · have t : (1+d)*k^2*q*bin n q k ≤ (1+d)*(k^2*(μ*exp (1-μ))^k*(d/n)) := by
        rw [← hq]
        calc _ ≤ (1+d)*k^2*q*(μ*exp (1-μ))^k := by have := q.2.1; gcongr; exact bin_first hd hn hq s
          _ = _ := by ring
      have u : 0 ≤ (1+d)*(k^2*(μ*exp (1-μ))^k*(d/n)) := by positivity
      have w : 0 ≤ (1+d)*d*(n*exp (-(c^2/16*n))) := by positivity
      linarith
    · have y1 : (k:ℝ)/n ≤ 1 := (div_le_one n0).2 k0
      have far := gap (k/n) ((le_div_iff₀ n0).2 s) y1 (by
        have e : (k:ℝ)/n-(1-p) = (k-(1-p)*n)/n := by field_simp
        rw [e, abs_div, abs_of_pos n0, le_div_iff₀ n0]; exact (not_le.1 bad).le)
      have near := hit_exp (q := q) k
      have e1 : (k:ℝ)*q = d*(k/n) := by rw [hq]; ring
      have e2 : (k:ℝ)*(q:ℝ)^2 ≤ c/2 := by
        refine le_trans ?_ small
        rw [hq]
        calc _ ≤ (n:ℝ)*(d/n)^2 := by gcongr
          _ = _ := by field_simp
      rw [e1] at near
      have : c/2 ≤ |hit q k-k/n| := by
        have := abs_sub_abs_le_abs_sub (1-exp (-(d*((k:ℝ)/n)))-k/n) (hit q k-k/n)
        have e : 1-exp (-(d*((k:ℝ)/n)))-k/n-(hit q k-k/n) = -(hit q k-(1-exp (-(d*((k:ℝ)/n))))) := by ring
        rw [e, abs_neg] at this; linarith
      have sq := pow_le_pow_left₀ (half_pos c0).le this 2
      rw [sq_abs] at sq
      have mid : bin n q k ≤ exp (-(c^2/16*n)) := (bin_mid hn hk).trans (exp_le_exp.2 (by nlinarith))
      have w : 0 ≤ (1+d)*(4*((k:ℝ)^2*(μ*exp (1-μ))^k)*(d/n)) := by positivity
      refine le_trans ?_ (le_add_of_nonneg_left w)
      calc _ ≤ (1+d)*(n:ℝ)^2*(d/n)*exp (-(c^2/16*n)) := by rw [← hq]; have := q.2.1; gcongr
        _ = _ := by field_simp
  calc _ ≤ (bernoulliMatrix n q).real (⋃ k ∈ {k ∈ range (n+1) | ¬|((k:ℕ):ℝ)-(1-p)*n| ≤ ε*n},
        {A | ∃ v, Branching (inside univ A) v ∧ #(above univ A v) = k}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq, not_forall] at hA
        obtain ⟨v, bv, hv⟩ := hA
        exact Set.mem_biUnion (x := #(above univ A v)) (mem_coe.2 (mem_filter.2 ⟨mem_range.2
          (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))), hv⟩))
          ⟨v, by rwa [inside_univ], rfl⟩
    _ ≤ ∑ k ∈ range (n+1) with ¬|((k:ℕ):ℝ)-(1-p)*n| ≤ ε*n, (bernoulliMatrix n q).real
        {A | ∃ v, Branching (inside univ A) v ∧ #(above univ A v) = k} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (n+1) with ¬|((k:ℕ):ℝ)-(1-p)*n| ≤ ε*n, ((1+d)*(4*((k:ℝ)^2*(μ*exp (1-μ))^k)*(d/n))+
        (1+d)*d*(n*exp (-(c^2/16*n)))) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨a, b⟩ := mem_filter.1 hk
        have a := Nat.le_of_lt_succ (mem_range.1 a)
        refine le_trans ?_ (piece a b)
        have := branching_size (n := n) (O := univ) (p := q) (kq a)
        simp only [card_univ, Fintype.card_fin] at this
        exact this
    _ ≤ ∑ k ∈ range (n+1), ((1+d)*(4*((k:ℝ)^2*(μ*exp (1-μ))^k)*(d/n))+(1+d)*d*(n*exp (-(c^2/16*n)))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by positivity
    _ ≤ B n := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
        have := (heavy_summable μ0 μ1).sum_le_tsum (range (n+1)) fun k _ => by positivity
        have : (1+d)*((∑ k ∈ range (n+1), 4*((k:ℝ)^2*(μ*exp (1-μ))^k))*(d/n)) ≤ (1+d)*(heavy μ*(d/n)) := by
          gcongr; exact this
        simp only [B]; push_cast; linarith

end SparseEdge.Giant
