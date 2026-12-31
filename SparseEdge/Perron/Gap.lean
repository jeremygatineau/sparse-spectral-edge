module

public import SparseEdge.Perron.Tight
public import SparseEdge.Walks.LimitPair
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The Perron root and the growth rate of the number of walks

`perron_sub_growth` is the exchange of limits: for every k ≥ 1 and ε > 0

    limsup_n Pr(|P_n^(∞)-P_n^(k)| ≥ ε) ≤ d⁻ᵏ/((d-1)ε²).

Choose K large. Then P_n^(∞) is close to the walk statistic S_n^(K) by `perron_near_walks`, and P_n^(k) to S_n^(k). The
difference S_n^(K)-S_n^(k) has a second moment with the limit d⁻ᵏ⁻¹+…+d⁻ᴷ ≤ d⁻ᵏ/(d-1). -/
open Finset MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {d : ℝ}

/-- The second moment of the terms with more than k steps. -/
lemma walkStat_gap (hd : 1 < d) {k K : ℕ} (hk : k ≤ K) : ∃ V ≤ (1/d)^k/(d-1), Tendsto (fun n : ℕ =>
    ∫ A : Sample n, (walkStat d (d/n) K A-walkStat d (d/n) k A)^2 ∂bernoulliMatrix n (edgeProb d.toNNReal n)) atTop
      (𝓝 V) := by
  have d0 : 0 < d := by linarith
  let τ (j : ℕ) : ℝ := if k ≤ j then 1 else 0
  refine ⟨_, ?_, (combination_second_moment d0 (edgeProb_degree d0) τ K).congr' ?_⟩
  · have a := walkVar_gap hd k
    have b := walkVar_gap hd K
    have c : 0 ≤ (1/d)^K/(d-1) := div_nonneg (by positivity) (by linarith)
    have e : ∑ j ∈ range K, τ j^2*(1/d)^(j+1) = walkVar d K-walkVar d k := by
      rw [walkVar, walkVar, ← sum_range_add_sum_Ico (fun j => (1/d)^(j+1)) hk, add_sub_cancel_left,
        ← sum_range_add_sum_Ico _ hk, sum_eq_zero fun j hj => by simp [τ, not_le.2 (mem_range.1 hj)], zero_add]
      exact sum_congr rfl fun j hj => by simp [τ, (mem_Ico.1 hj).1]
    rw [e]; linarith
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
    rw [edgeProb_eq d0 hn]
    refine integral_congr_ae (.of_forall fun A => ?_)
    dsimp only
    rw [walkStat, walkStat, ← mul_sub, ← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico _ hk, add_sub_cancel_left,
      sum_eq_zero fun j hj => by simp [τ, not_le.2 (mem_range.1 hj)], zero_add]
    exact congrArg (fun y => (√(n:ℝ)*y)^2) (sum_congr rfl fun j hj => by simp [τ, (mem_Ico.1 hj).1])

/-- The exchange of limits, for all large n. -/
theorem perron_sub_growth_eventually (hd : 1 < d) {k : ℕ} (hk : 1 ≤ k) {ε b : ℝ} (hε : 0 < ε)
    (hb : (1/d)^k/((d-1)*ε^2) < b) : ∀ᶠ n : ℕ in atTop,
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ε ≤ |perron d A-growth d k A|} ≤ b := by
  have d0 : 0 < d := by linarith
  have d1 : 0 < d-1 := by linarith
  let V := (1/d)^k/(d-1)
  have V0 : 0 < V := by positivity
  -- a slightly smaller ε
  obtain ⟨e, ⟨he, eb⟩, e1⟩ : ∃ e, (0 < e ∧ V/e^2 < b) ∧ e < ε := by
    have c : ContinuousAt (fun e : ℝ => V/e^2) ε := continuousAt_const.div (continuous_pow 2).continuousAt
        (pow_ne_zero 2 hε.ne')
    have h : V/ε^2 < b := by rwa [div_div]
    have := ((eventually_gt_nhds hε).and (c.eventually_lt_const h)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio ε))
    exact (this.and self_mem_nhdsWithin).exists
  let η := (b-V/e^2)/3
  have η0 : 0 < η := by simp only [η]; linarith
  let a := (ε-e)/3
  have a0 : 0 < a := by simp only [a]; linarith
  obtain ⟨k₀, h₀⟩ := perron_near_walks hd a0 η0
  let K := max k₀ k
  obtain ⟨V', hV, lim⟩ := walkStat_gap hd (le_max_right k₀ k)
  have s : V' < e^2*(V/e^2+η) := by
    have : e^2*(V/e^2+η) = V+e^2*η := by field_simp
    have : 0 < e^2*η := by positivity
    linarith
  filter_upwards [h₀ K (le_max_left _ _), lim.eventually_le_const s,
    (growth_sub_walkStat d0 hk a0).eventually_le_const η0] with n h1 h2 h3
  let P := bernoulliMatrix n (edgeProb d.toNNReal n)
  let W (k : ℕ) (A : Sample n) := walkStat d (d/n) k A
  have mid : P.real {A | e^2 ≤ (W K A-W k A)^2} ≤ V/e^2+η := by
    have := (mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun A => sq_nonneg (W K A-W k A)) .of_finite
      (e^2)).trans h2
    exact le_of_mul_le_mul_left this (by positivity)
  have cover : {A : Sample n | ε ≤ |perron d A-growth d k A|} ⊆ {A | a < |perron d A-W K A|} ∪
      ({A | e^2 ≤ (W K A-W k A)^2} ∪ {A | a ≤ |growth d k A-W k A|}) := by
    intro A hA
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at q hA
    obtain ⟨q1, q2, q3⟩ := q
    have q2 := abs_lt_of_sq_lt_sq q2 he.le
    have t : perron d A-growth d k A = (perron d A-W K A)+(W K A-W k A)-(growth d k A-W k A) := by ring
    have := (abs_sub ((perron d A-W K A)+(W K A-W k A)) (growth d k A-W k A)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [← t] at this
    have : ε-e = 3*a := by simp only [a]; ring
    linarith
  calc _ ≤ P.real _ := measureReal_mono cover
    _ ≤ η+((V/e^2+η)+η) := (measureReal_union_le _ _).trans (add_le_add h1 ((measureReal_union_le _ _).trans
        (add_le_add mid h3)))
    _ = b := by simp only [η]; ring

/-- **The Perron root and the growth rate of the number of walks**: the limits n → ∞ and k → ∞ can be exchanged. -/
theorem perron_sub_growth (hd : 1 < d) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ => (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ε ≤ |perron d A-growth d k A|}) atTop ≤
      (1/d)^k/((d-1)*ε^2) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => measureReal_nonneg)
    (perron_sub_growth_eventually hd hk hε hb)

end SparseEdge.Perron
