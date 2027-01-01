module

public import SparseEdge.Giant.Outer

@[expose] public section


/-! # The law of large numbers for the walks in the outer set

Let ρ < 1. For all coefficients with |c_k| ≤ ρᵏ at once, the sum of c_k over all walks inside O from the good vertices
is pn∑c_k(dp)ᵏ + o(n) (`outer_sum`). For k < N this is `outer_walks`, since there are few bad vertices. The remaining
walks are bounded by ρᴺ times the number of connected pairs. -/
open Finset Real MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d p : ℝ} {O : Finset (Fin n)} {A : Sample n}

/-- The long walks from the good vertices. -/
lemma long_walks {c : ℕ → ℂ} {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (bd : ∀ k, ‖c k‖ ≤ ρ^k) (N : ℕ) :
    ‖∑ i ∈ O \ bad O A, ∑ k ∈ Ico N n, c k*(steps O A k i : ℂ)‖ ≤ ρ^N*pairs O A := by
  calc _ ≤ ∑ i ∈ O \ bad O A, ρ^N*(#(below O A i) : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        have hi := mem_sdiff.1 hi
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ k ∈ Ico N n, ρ^N*steps O A k i := sum_le_sum fun k hk => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (steps_nonneg k i)]
              exact mul_le_mul_of_nonneg_right ((bd k).trans (pow_le_pow_of_le_one ρ0 ρ1 (mem_Ico.1 hk).1))
                (steps_nonneg k i)
          _ ≤ ∑ k ∈ range n, ρ^N*steps O A k i := sum_le_sum_of_subset_of_nonneg
              (fun k hk => mem_range.2 (mem_Ico.1 hk).2) fun k _ _ => mul_nonneg (by positivity) (steps_nonneg k i)
          _ ≤ _ := by rw [← mul_sum]; gcongr; exact steps_good (good_tree hi.1 hi.2) n
    _ ≤ _ := by
        rw [← mul_sum, pairs]; gcongr
        exact sdiff_subset

/-- The walks of a fixed length from the good vertices. -/
lemma short_walks {k : ℕ} {L K m ϑ : ℝ} (L0 : 0 ≤ L) (hL : ∀ i ∈ O, (#(below O A i) : ℝ) ≤ L)
    (hK : (#(bad O A) : ℝ) ≤ K) (small : K*L^k ≤ ϑ*n) (h : |∑ i ∈ O, steps O A k i-m| ≤ ϑ*n) :
    |∑ i ∈ O \ bad O A, steps O A k i-m| ≤ 2*(ϑ*n) := by
  have sub : bad O A ⊆ O := by classical exact filter_subset _ _
  have b0 : 0 ≤ ∑ i ∈ bad O A, steps O A k i := sum_nonneg fun i _ => steps_nonneg k i
  have b1 : ∑ i ∈ bad O A, steps O A k i ≤ ϑ*n := by
    refine le_trans ?_ small
    calc _ ≤ ∑ i ∈ bad O A, L^k := sum_le_sum fun i hi => (steps_le k i).trans (by gcongr; exact hL i (sub hi))
      _ = #(bad O A)*L^k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have e := sum_sdiff sub (f := fun i => steps O A k i)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma log_small (C : ℝ) (k : ℕ) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ n : ℕ in atTop, log n*(C*log n)^k ≤ ϑ*n := by
  have a := (isLittleO_pow_log_id_atTop (n := k+1)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t := a.const_mul (C^k)
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const hϑ, eventually_gt_atTop 0] with n h hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, id] at h
  rw [mul_div_assoc', div_le_iff₀ n0] at h
  rw [mul_pow]; exact le_trans (le_of_eq (by ring)) h

/-- The bound for the small sets is not negative. -/
lemma logConst_nonneg (hd : 1 < d) (h : Root d p) (n : ℕ) : 0 ≤ logConst (rate d p)*log n := by
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have : log (rate d p) ≤ 0 := log_nonpos (by unfold rate; positivity) (rate_lt_one l1.ne).le
  have : 0 ≤ 2/(-log (rate d p)) := div_nonneg two_pos.le (by linarith)
  have := log_natCast_nonneg n
  unfold logConst; positivity

/-- **The law of large numbers for the walks in the outer set**, for all coefficients at once. -/
theorem outer_sum (hd : 1 < d) (h : Root d p) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ ρ^k) →
      ‖∑ i ∈ O \ bad O x.2, ∑ k ∈ range x.1, c k*(steps O x.2 k i : ℂ)-p*x.1*∑' k, c k*((d*p : ℝ) : ℂ)^k‖
        ≤ η*x.1 := by
  have p0 := h.pos
  have r0 : 0 ≤ d*p := by positivity
  have s0 : 0 < 1-ρ := by linarith
  refine eventually_of_prob fun ϑ hϑ => ?_
  obtain ⟨L₂, L0, hL₂⟩ := squares_likely hd h hϑ
  refine ⟨fun x => ∀ O w, Split x.2 O w → squares O x.2 ≤ L₂*x.1, hL₂, ?_⟩
  -- the cut
  obtain ⟨N, hN⟩ : ∃ N, ρ^N*(L₂+(1-ρ)⁻¹) ≤ η/2 := by
    have a := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const (L₂+(1-ρ)⁻¹)
    rw [zero_mul] at a
    exact (a.eventually_le_const (by positivity)).exists
  let τ := η/(4*(N+1))
  have τ0 : 0 < τ := by positivity
  have e1 : ∀ᶠ x in sparse d, ∀ k ∈ range N, ∀ O w, Split x.2 O w →
      |∑ i ∈ O, steps O x.2 k i-p*(d*p)^k*x.1| ≤ τ*x.1 := (eventually_all_finset _).2 fun k _ => outer_walks hd h τ0 k
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range N, log n*(logConst (rate d p)*log n)^k ≤ τ*n :=
    (eventually_all_finset _).2 fun k _ => log_small _ k τ0
  filter_upwards [e1, tendsto_index.eventually e2, few_bad hd h, outer_graph hd h,
    tendsto_index.eventually (eventually_ge_atTop N)] with ⟨n, A⟩ e1 e2 fb g hn G O w s c bd
  dsimp only at *
  have L1 := logConst_nonneg hd h n
  let a (k : ℕ) := c k*((d*p : ℝ) : ℂ)^k
  let W (k : ℕ) := ∑ i ∈ O \ bad O A, steps O A k i
  have split : ∑ i ∈ O \ bad O A, ∑ k ∈ range n, c k*(steps O A k i : ℂ) = ∑ k ∈ range N, c k*(W k : ℂ)+
      ∑ i ∈ O \ bad O A, ∑ k ∈ Ico N n, c k*(steps O A k i : ℂ) := by
    simp only [← sum_range_add_sum_Ico _ hn, sum_add_distrib]
    rw [sum_comm]; simp [W, mul_sum]
  have short : ‖∑ k ∈ range N, c k*(W k : ℂ)-p*n*∑ k ∈ range N, a k‖ ≤ N*(2*(τ*n)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
    calc _ = ‖c k*((W k-p*(d*p)^k*n : ℝ) : ℂ)‖ := by congr 1; simp only [a]; push_cast; ring
      _ ≤ 1*(2*(τ*n)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul ((bd k).trans (pow_le_one₀ ρ0 ρ1.le))
            (short_walks L1 (g O w s).below (fb O w s) (e2 k hk) (e1 k hk O w s)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have long := (long_walks (O := O) (A := A) ρ0 ρ1.le bd N).trans
    (mul_le_mul_of_nonneg_left ((pairs_le O A).trans (G O w s)) (by positivity))
  have an (k) : ‖a k‖ ≤ ρ^k := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r0]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r0 h.sub.le)).trans (bd k)
  have tail : ‖p*n*∑ k ∈ range N, a k-p*n*∑' k, a k‖ ≤ n*(ρ^N*(1-ρ)⁻¹) := by
    have sm : Summable a := .of_norm_bounded (summable_geometric_of_lt_one ρ0 ρ1) an
    have t := dist_le_of_le_geometric_of_tendsto ρ 1 ρ1 (fun k => by
      rw [dist_eq_norm, sum_range_succ, sub_add_cancel_left, norm_neg, one_mul]; exact an k) sm.hasSum.tendsto_sum_nat N
    rw [dist_eq_norm, one_mul, div_eq_mul_inv] at t
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg p0.le, Complex.norm_natCast]
    exact mul_le_mul (mul_le_of_le_one_left n.cast_nonneg h.lt_one.le) t (norm_nonneg _) n.cast_nonneg
  have hτ : N*(2*(τ*n)) ≤ η/2*n := by
    have : N*(2*(τ*n)) = η/2*n*(N/(N+1)) := by simp only [τ]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have := mul_le_mul_of_nonneg_right hN n.cast_nonneg (α := ℝ)
  rw [split]
  calc _ = ‖(∑ k ∈ range N, c k*(W k : ℂ)-p*n*∑ k ∈ range N, a k)+
        ∑ i ∈ O \ bad O A, ∑ k ∈ Ico N n, c k*(steps O A k i : ℂ)+
        (p*n*∑ k ∈ range N, a k-p*n*∑' k, a k)‖ := by congr 1; ring
    _ ≤ η/2*n+ρ^N*(L₂*n)+n*(ρ^N*(1-ρ)⁻¹) :=
        (norm_add₃_le).trans (add_le_add (add_le_add (short.trans hτ) long) tail)
    _ ≤ _ := by linarith

end SparseEdge.Giant
