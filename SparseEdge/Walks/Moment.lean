module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Choose
public import SparseEdge.Walks.Count
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The variance of the walk statistic

Let t_j = 1ᵀĀʲ1/(n dʲ) be the normalized sum over the centered walks (`walkMean`). For probabilities with
n·p → d and fixed numbers τ_j,

    E (∑_j τ_j √n t_j)² → ∑_j τ_j² d⁻ʲ      (`combination_second_moment`),

so the √n t_j are asymptotically uncorrelated with variances d⁻ʲ. Every walk is one of two kinds. The walks with
distinct vertices are orthogonal, also for different lengths, and n(n-1)…(n-j) walks with j steps have the second
moment (p(1-p))ʲ each. The walks which return to a vertex have a bounded second moment by
`returning_second_moment`, so their part is O(1/n). For τ = 1 this is `walkStat_second_moment`. -/
open Finset Matrix MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Walks
open SingularValues

variable {n : ℕ}

lemma simple_ne (p : unitInterval) {i j : ℕ} (h : i ≠ j) :
    ∫ A : Sample n, simpleTotal p (i+1) A*simpleTotal p (j+1) A ∂bernoulliMatrix n p = 0 := by
  simp only [simpleTotal, sum_mul_sum]
  mean_simp
  exact sum_eq_zero fun v hv => sum_eq_zero fun w hw => mean_weight_ne p i.succ_pos j.succ_pos
    (mem_filter.1 hv).2 (mem_filter.1 hw).2 fun ⟨e, _⟩ => h (by lia)

lemma simple_self (p : unitInterval) (j : ℕ) :
    ∫ A : Sample n, simpleTotal p (j+1) A*simpleTotal p (j+1) A ∂bernoulliMatrix n p =
      n.descFactorial (j+2)*(p*(1-p))^(j+1) := by
  have c : #{v : Fin (j+1+1) → Fin n | v.Injective} = n.descFactorial (j+2) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [simpleTotal, sum_mul_sum]
  mean_simp
  rw [← c, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_eq_single_of_mem v hv fun w hw h => mean_weight_ne p j.succ_pos j.succ_pos (mem_filter.1 hv).2
    (mem_filter.1 hw).2 fun ⟨_, e⟩ => h e.symm]
  exact mean_weight_self p (mem_filter.1 hv).2

/-- The second moment of a combination of the sums over walks with distinct vertices. -/
lemma simple_second_moment (p : unitInterval) (c : ℕ → ℝ) (k : ℕ) :
    ∫ A : Sample n, (∑ j ∈ range k, c j*simpleTotal p (j+1) A)^2 ∂bernoulliMatrix n p =
      ∑ j ∈ range k, c j^2*(n.descFactorial (j+2)*(p*(1-p))^(j+1)) := by
  simp only [sq (∑ j ∈ range k, _), sum_mul_sum, mul_mul_mul_comm (c _)]
  mean_simp
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi fun j _ h => by rw [simple_ne p h.symm, mul_zero], simple_self, sq]

/-- n(n-1)…(n-j) is asymptotic to nʲ⁺¹. -/
lemma descFactorial_limit (j : ℕ) : Tendsto (fun n : ℕ => (n.descFactorial j : ℝ)/n^j) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).1 (isEquivalent_descFactorial j)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pow_ne_zero j (Nat.cast_ne_zero.2 hn.ne')

variable {d : ℝ} {p : ℕ → unitInterval}

lemma prob_zero (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
  refine (hp.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

/-- **The second moments of the centered walks.** The variables √n t_j are asymptotically uncorrelated with
variances d⁻ʲ. -/
theorem combination_second_moment (hd : 0 < d) (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) (τ : ℕ → ℝ)
    (k : ℕ) : Tendsto (fun n => ∫ A, (√n*∑ j ∈ range k, τ j*walkMean d (p n) (j+1) A)^2 ∂bernoulliMatrix n (p n)) atTop
      (𝓝 (∑ j ∈ range k, τ j^2*(1/d)^(j+1))) := by
  -- the coefficients and the two parts of the sum
  let c (n j : ℕ) : ℝ := √n*τ j/(n*d^(j+1))
  let a (n : ℕ) (A : Sample n) : ℝ := ∑ j ∈ range k, c n j*simpleTotal (p n) (j+1) A
  let b (n : ℕ) (A : Sample n) : ℝ := ∑ j ∈ range k, c n j*returning (p n) (j+1) A
  let E (n : ℕ) (f : Sample n → ℝ) : ℝ := ∫ A, f A ∂bernoulliMatrix n (p n)
  have split (n : ℕ) (A : Sample n) : √n*∑ j ∈ range k, τ j*walkMean d (p n) (j+1) A = a n A+b n A := by
    simp only [a, b, c, ← sum_add_distrib, mul_sum, walkMean, total_split]
    exact sum_congr rfl fun j _ => by ring
  have c2 {n : ℕ} (hn : 0 < n) (j : ℕ) : c n j^2 = τ j^2/(d^(j+1))^2/n := by
    simp only [c, div_pow, mul_pow, Real.sq_sqrt n.cast_nonneg]
    field_simp
  -- the main part
  have ha : Tendsto (fun n => E n fun A => a n A^2) atTop (𝓝 (∑ j ∈ range k, τ j^2*(1/d)^(j+1))) := by
    simp only [E, a, simple_second_moment]
    refine tendsto_finsetSum _ fun j _ => ?_
    have := (((hp.mul ((prob_zero hp).const_sub 1)).pow (j+1)).mul (descFactorial_limit (j+2))).const_mul
      (τ j^2/(d^(j+1))^2)
    rw [show τ j^2/(d^(j+1))^2*((d*(1-0))^(j+1)*1) = τ j^2*(1/d)^(j+1) by
      rw [one_div, inv_pow]; field_simp; ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [c2 hn, mul_assoc (n:ℝ), mul_pow]
    field_simp
    ring
  -- the remainder
  obtain ⟨K, hb⟩ : ∃ K, ∀ᶠ n : ℕ in atTop, (E n fun A => b n A^2) ≤ K/n := by
    let C := 2*(d+1)
    refine ⟨k*∑ j ∈ range k, τ j^2/(d^(j+1))^2*(C^(2*(j+1))*(2*(j+1:ℕ)+3)^(2*(j+1)+2)), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hp.eventually_le_const (lt_add_one d)] with n hn h
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : 2*(p n:ℝ) ≤ C/n := by rw [le_div_iff₀ n0]; simp only [C]; linarith
    have s (A : Sample n) : b n A^2 ≤ k*∑ j ∈ range k, c n j^2*returning (p n) (j+1) A^2 := by
      simpa only [card_range, mul_pow] using
        sq_sum_le_card_mul_sum_sq (s := range k) (f := fun j => c n j*returning (p n) (j+1) A)
    simp only [E]
    integrate s
    rw [mul_div_assoc, sum_div]
    gcongr with j
    rw [c2 hn, div_mul_eq_mul_div]
    gcongr
    exact returning_second_moment (by simp only [C]; linarith) (p n) h2 hn (j+1)
  -- the comparison
  have n1 : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have err : Tendsto (fun n => (E n fun A => (a n A+b n A)^2)-E n fun A => a n A^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => (E n fun A => a n A^2)/√n+(K/√n+K/n)) atTop (𝓝 0) by
      simpa using (ha.div_atTop n1).add ((n1.const_div_atTop K).add (tendsto_const_div_atTop_nhds_zero_nat K)))
    filter_upwards [hb, eventually_gt_atTop 0] with n h hn
    have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have ss := Real.sq_sqrt (n.cast_nonneg (α := ℝ))
    have q (A : Sample n) : ‖(a n A+b n A)^2-a n A^2‖ ≤ a n A^2/√n+(√n*b n A^2+b n A^2) := by
      have e1 : 0 ≤ (a n A-√n*b n A)^2/√n := by positivity
      have e2 : 0 ≤ (a n A+√n*b n A)^2/√n := by positivity
      have f1 : (a n A-√n*b n A)^2/√n = a n A^2/√n+√n*b n A^2-2*(a n A*b n A) := by field_simp; ring
      have f2 : (a n A+√n*b n A)^2/√n = a n A^2/√n+√n*b n A^2+2*(a n A*b n A) := by field_simp; ring
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (b n A)]
    simp only [E] at h ⊢
    rw [← FiniteMean.sub]
    integrate q
    have : √(n:ℝ)*(K/n) = K/√n := by
      rw [← ss, Real.sqrt_sq s0.le]; field_simp
    rw [← this]
    gcongr
  have := err.add ha
  simp only [sub_add_cancel, zero_add] at this
  exact this.congr fun n => by simp only [E, split]

/-- **The variance of the walk statistic** tends to d⁻¹+…+d⁻ᵏ if n·p → d. -/
theorem walkStat_second_moment (hd : 0 < d) (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) (k : ℕ) :
    Tendsto (fun n => ∫ A, walkStat d (p n) k A^2 ∂bernoulliMatrix n (p n)) atTop (𝓝 (walkVar d k)) := by
  simpa [walkStat, walkVar] using combination_second_moment hd hp (fun _ => 1) k

/-- The variance of the walk statistic of the thinned matrix, for T = o(√n). -/
theorem walkStat_second_moment_tilted (hd : 0 < d) {T : ℕ → ℝ} (hT : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0))
    (k : ℕ) : Tendsto (fun n => ∫ A, walkStat d (MicroLaw.Drift.tilt d (T n) n) k A^2 ∂MicroLaw.Drift.tiltedLaw d T n)
      atTop (𝓝 (walkVar d k)) :=
  walkStat_second_moment hd (MicroLaw.Drift.tilt_degree hd hT) k

/-- The second moment of one term of the walk statistic. -/
theorem walkMean_second_moment (hd : 0 < d) (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) (j : ℕ) :
    Tendsto (fun n => ∫ A, (√n*walkMean d (p n) (j+1) A)^2 ∂bernoulliMatrix n (p n)) atTop (𝓝 ((1/d)^(j+1))) := by
  simpa [sum_range_succ, Pi.single_apply, sum_ite_eq] using
    combination_second_moment hd hp (Pi.single j 1) (j+1)

end SparseEdge.Walks
