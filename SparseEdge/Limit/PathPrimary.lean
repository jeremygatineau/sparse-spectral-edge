module

public import SparseEdge.Perron.PathSequence
public import SparseEdge.Own.Near

@[expose] public section


/-! # The three observations read the retained path sum

The comparison of the primary trace with finite walk sums suffices.
Both the returning part and the unobserved tail can be removed directly
on the retained graph. -/
open MeasureTheory Filter Topology Finset
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.PathRound
open SingularValues hiding scale
open Walks Perron.PathCoupling MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process

variable {d : ℝ≥0} {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

abbrev thinProb (d : ℝ) := inProbability (tiltedLaw d time) atTop
abbrev SampleSeq := Σ n, Sample n

private lemma remove_returns (hd : 0 < (d:ℝ)) (k : ℕ) :
    Tendsto (fun w : SampleSeq => thinStat d time k w.1 w.2 -
      PathCoupling.partialSum d (retained d w.1) k w.2) (thinProb d) (𝓝 0) := by
  have t := tendsto_finsetSum (range k) (fun j _ =>
    PathCoupling.returning_vanish hd (tilt_degree hd time_slow) j)
  rw [sum_const_zero] at t
  refine t.congr fun w => ?_
  simp only [thinStat,walkStat,walkMean,total_split,PathCoupling.partialSum,PathCoupling.coeff,
    PathCoupling.scale,retained,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem primary_paths (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) (r : Γ) :
    Tendsto (fun w : SampleSeq => (primary d time scale z (offset z) w.1 w.2).1 (r,0) -
      (vector d w.1 w.2).1) (thinProb d) (𝓝 0) := by
  obtain ⟨O,ho⟩ := offset_bound lim
  have d0 : 0 < (d:ℝ) := by linarith
  refine Metric.tendsto_nhds.2 fun ε he => eventually_inProbability.2 ?_
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, fun η hη => ?_⟩
  let a := ε/4
  have ha : 0 < a := by unfold a; positivity
  have b : 0 < η/4 := by positivity
  obtain ⟨k₀,hk₀⟩ := Own.primary_near_walks hd z r ho (walk_inputs hd z hv conv distinct lim) ha b
  have pow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/(d:ℝ)) (by positivity)
    ((div_lt_one d0).2 hd)).div_const ((d:ℝ)-1)
  rw [zero_div] at pow
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop k₀).and (pow.eventually_le_const
    (show 0 < a^2*(η/4) by positivity))).exists
  have mid := eventually_inProbability.1 ((remove_returns d0 k).abs.eventually_lt_const
    (show |(0:ℝ)| < a by simpa))
  filter_upwards [hk₀ k hk, mid.eventually_le_const b] with n h1 h2
  let P := tiltedLaw d time n
  let T := fun A : Sample n => (primary d time scale z (offset z) n A).1 (r,0)
  let S := thinStat d time k n
  let Y := fun A : Sample n => PathCoupling.partialSum d (retained d n) k A
  let Z := fun A : Sample n => (vector d n A).1
  let U := {A | a < |T A-S A|}
  let V := {A | ¬ |S A-Y A| < a}
  let W := {A | a < |Z A-Y A|}
  have hU : P.real U ≤ η/4 := h1
  have hV : P.real V ≤ η/4 := h2
  have hW : P.real W ≤ η/4 := by
    have u := (mul_meas_ge_le_integral_of_nonneg (μ := P)
      (.of_forall fun A => sq_nonneg (Z A-Y A)) .of_finite (a^2)).trans ((tail_bound hd n k).trans hk')
    refine (measureReal_mono (s₂ := {A | a^2 ≤ (Z A-Y A)^2}) fun A hA => ?_).trans
      (le_of_mul_le_mul_left u (by positivity))
    exact (pow_le_pow_left₀ ha.le (le_of_lt hA) 2).trans_eq (sq_abs _)
  refine lt_of_le_of_lt (measureReal_mono (μ := P) (s₂ := U ∪ V ∪ W) ?_)
    ((measureReal_union_le _ _).trans_lt ?_)
  · intro A hA
    by_contra bad
    simp only [Set.mem_union,U,V,W,Set.mem_ofPred_eq,not_or,not_lt,not_le] at bad
    apply hA
    rw [Real.dist_eq,sub_zero]
    change |T A-Z A| < ε
    obtain ⟨⟨u,v⟩,w⟩ := bad
    have t := abs_sub_le (T A) (S A) (Y A)
    have s := abs_sub_le (T A) (Y A) (Z A)
    rw [abs_sub_comm (Y A) (Z A)] at s
    unfold a at u v w
    linarith
  · linarith [measureReal_union_le (μ := P) U V]

end SparseEdge.Limit.PathRound
