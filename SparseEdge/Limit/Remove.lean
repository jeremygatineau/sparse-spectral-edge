module

public import SparseEdge.Limit.Rounding
public import SparseEdge.Limit.Hit

@[expose] public section


/-! # Removing the rounding in every fixed trace

Use the same continuous cutoff of a smooth point count in the central
Ginibre pencils and at the exact center of the graph. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Perron Own

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}

def edgeCap : (Fin 1 → ℝ) →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun t => max 0 (min 1 (t 0))) (by fun_prop) 1 fun t => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

lemma edge_cap {N : Noise} (hN : N = complexNoise ∨ N = realNoise) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ f : ℂ → ℝ, Test f ∧ (∀ w, 0 ≤ f w) ∧ (∀ w, ‖w‖ ≤ 3*r → f w = 1) ∧
      ∫ x, edgeCap (fun _ => ∫ z, f z ∂points x) ∂(edgeLaw N : Measure Configuration) ≤ ε := by
  obtain ⟨R, R0, hit⟩ := edge_hit hN hε
  let f : ContDiffBump (0:ℂ) := ⟨R/2, R, by positivity, by linarith⟩
  have tf : Test f := ⟨f.contDiff, f.hasCompactSupport⟩
  refine ⟨R/6, by positivity, f, tf, fun _ => f.nonneg, fun w hw =>
    f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖w‖ ≤ R/2 by linarith)), ?_⟩
  have h := edge_process hN (f := fun _ : Fin 1 => (f : ℂ → ℝ)) (fun _ => tf)
  refine le_of_tendsto ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h edgeCap) ?_
  filter_upwards [hit, eventually_gt_atTop 0] with m hm m0
  rw [← edge_mean (N := N) m0 (f := fun _ : Fin 1 => (f : ℂ → ℝ)) (fun _ => tf) edgeCap]
  let X := fun g : Fin m × Fin m × Fin N.c → ℝ =>
    ((pencilZeros (edgeMatrix N m g) (edgeSlope m)).map (f : ℂ → ℝ)).sum
  have mx : Measurable X := by
    simp only [X, edge_zeros m0]
    exact (measurable_ginibre N tf).comp measurable_neg
  have ms : MeasurableSet {g | X g ≠ 0} := (mx (measurableSet_singleton _)).compl
  refine le_trans ?_ (le_trans (measureReal_mono (s₁ := {g | X g ≠ 0}) ?_) hm)
  · rw [← integral_indicator_one ms]
    refine integral_mono_of_nonneg (.of_forall fun _ => le_max_left _ _) ((integrable_const _).indicator ms)
      (.of_forall fun g => ?_)
    by_cases hg : X g = 0
    · rw [indicator_of_notMem (show g ∉ {g | X g ≠ 0} from not_not.2 hg)]
      change max 0 (min 1 (X g)) ≤ 0
      simp [hg]
    · rw [indicator_of_mem (show g ∈ {g | X g ≠ 0} from hg)]
      change max 0 (min 1 (X g)) ≤ (1:ℝ)
      exact max_le zero_le_one (min_le_left _ _)
  · intro g hg
    by_contra bad
    apply hg
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    apply f.zero_of_le_dist
    rw [dist_zero_right]
    exact le_of_not_ge fun h => bad ⟨z, hz, h⟩

variable (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  (distinct : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ conj (v j))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include hd hv distinct z hz converges real

theorem remove_rounding (i : Γ) {b ε τ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (graphLaw d n).real {A | τ < |(perronOwn d (z n) δ n A i).trace b - (exactOwn d (z n) n A i).trace b|} ≤ ε := by
  obtain ⟨r, hr, f, tf, pos, major, mean⟩ := edge_cap (symmetry_cases (v i)) (half_pos (half_pos hε))
  have h := (moving_own_joint_limit hd hv distinct z hz converges real (fun _ : Fin 1 => i) (fun _ => f) (fun _ => tf)).continuous_comp
    continuous_snd
  have lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h edgeCap
  have mp := (measurePreserving_eval (fun j => (edgeLaw (symmetry (v j)) : Measure Configuration)) i).comp
    (measurePreserving_snd (μ := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))))
  have m : Measurable fun x => edgeCap (fun _ => ∫ z, f z ∂points x) :=
    edgeCap.continuous.measurable.comp (Measurable.of_eval fun _ =>
      Assembly.measurable_points measurable_points points_finite tf)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m.aestronglyMeasurable] at mean
  filter_upwards [rounding_cost hd hv distinct z hz converges real i hb hr (half_pos hε) hτ pos major] with δ cost
  filter_upwards [cost, lim.eventually_le_const (mean.trans_lt (half_lt_self (half_pos hε)))] with n hn bn
  refine hn.trans ?_
  conv_rhs => rw [← add_halves ε]
  refine add_le_add le_rfl (le_trans ?_ bn)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_mono .of_finite .of_finite fun A => ?_
  by_cases hA : 1 ≤ statistic f (ownPoints d (z n i) A)
  · rw [indicator_of_mem (show A ∈ {A | 1 ≤ statistic f (ownPoints d (z n i) A)} from hA)]
    change (1:ℝ) ≤ max 0 (min 1 (statistic f (ownPoints d (z n i) A)))
    exact le_max_of_le_right (le_min le_rfl hA)
  · rw [indicator_of_notMem (show A ∉ {A | 1 ≤ statistic f (ownPoints d (z n i) A)} from hA)]
    exact le_max_left _ _

end SparseEdge.Limit
