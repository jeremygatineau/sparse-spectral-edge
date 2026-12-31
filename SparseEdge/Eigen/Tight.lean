module

public import SparseEdge.Eigen.Bounds
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Averages of tail bounds

Pointwise tail bounds, uniform in large n, can be averaged over a finite measure, by dominated convergence
(`uniform_average`). The mass of a disk is bounded by the integral of a test function (`exists_cutoff`). -/

open MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Eigen

/-- Pointwise tail bounds, uniform in large n, can be averaged over a finite measure. -/
lemma uniform_average {W : Type*} [MeasurableSpace W] (ν : Measure W) [IsFiniteMeasure ν] {φ : ℕ → ℕ → W → ℝ}
    (m : ∀ n j, Measurable (φ n j)) (φ0 : ∀ n j w, 0 ≤ φ n j w) (φ1 : ∀ n j w, φ n j w ≤ 1)
    (anti : ∀ n w, Antitone fun j => φ n j w) (h : ∀ w, ∀ ε > 0, ∃ j, ∀ᶠ n in atTop, φ n j w ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∀ᶠ n in atTop, ∫ w, φ n j w ∂ν ≤ ε := by
  by_contra! c
  have (j : ℕ) : ∃ n, j ≤ n ∧ ε < ∫ w, φ n j w ∂ν := by
    obtain ⟨n, a, b⟩ := (frequently_atTop.1 (c j)) j
    exact ⟨n, a, b⟩
  choose n hn hε' using this
  have lim : Tendsto (fun j => ∫ w, φ (n j) j w ∂ν) atTop (𝓝 (∫ _, 0 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => (m _ _).aestronglyMeasurable)
      (integrable_const _) (fun j => .of_forall fun w => ?_) (.of_forall fun w => ?_)
    · rw [Real.norm_of_nonneg (φ0 _ _ _)]; exact φ1 _ _ _
    · refine tendsto_order.2 ⟨fun a ha => .of_forall fun j => ha.trans_le (φ0 _ _ _), fun a ha => ?_⟩
      obtain ⟨i, hi⟩ := h w (a/2) (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hi
      filter_upwards [eventually_ge_atTop (max i N)] with j hj
      have := anti (n j) w ((le_max_left _ _).trans hj)
      have := hN (n j) (((le_max_right _ _).trans hj).trans (hn j))
      simp only at *
      linarith
  rw [integral_zero] at lim
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact absurd (hε' j) hj.not_gt

/-- The mass of a disk is bounded by the integral of a test function. -/
lemma exists_cutoff (R : ℝ) (hR : 0 ≤ R) : ∃ χ : ℂ → ℝ, Test χ ∧ 0 ≤ χ ∧ (∀ x, χ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ R → χ x = 1) ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → |∫ x, χ x ∂μ| ≤ A →
      μ (closedBall 0 R) ≤ .ofReal A := by
  let χ : ContDiffBump (0:ℂ) := ⟨R+1, R+2, by positivity, by linarith⟩
  have one (x : ℂ) (hx : ‖x‖ ≤ R) : χ x = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hx.trans (by simp [χ])))
  refine ⟨χ, ⟨χ.contDiff, χ.hasCompactSupport⟩, fun x => χ.nonneg, fun x => χ.le_one, one, fun Z μ Λ g A A0 h => ?_⟩
  have := g.locallyFinite
  have i : Integrable χ μ := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  rw [← ENNReal.ofReal_toReal (g.finite R).ne]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_abs_self _).trans h))
  rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (g.finite R).ne)) i
    fun x => indicator_le' (fun x hx => (one x (by simpa using hx)).ge) (fun x _ => χ.nonneg) x

end SparseEdge.Eigen
