module

public import SparseEdge.Eigen.Bounds
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Local bounds from good points on the real line

Let Z = μ - (2π)⁻¹ Δ Λ with Λ, μ ≥ 0 (`Girko`). If Λ ≤ A at the points of a set of REAL numbers of length at least one in
a fixed segment, and Λ is continuous there, then ∫ Λ² ≤ C A² on a disk about zero, where A also bounds the mass of μ in
a large disk (`real_bounds`). This is the deterministic part of the lemma on very small singular values. The logarithm is
integrable on a line, so the segment has a bounded logarithmic potential, and at a point of continuity the inequality
between Λ(w) and its average over an annulus holds without exception. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Eigen
variable {R : ℝ} {Λ : ℂ → ℝ}

/-- At a point of continuity the scaled kernels recover the value. -/
lemma tendsto_ker_of_continuousAt (hΛ : LocallyIntegrable Λ) {w : ℂ} (hw : ContinuousAt Λ w) (t : ℕ → ℝ)
    (t0 : ∀ n, 0 < t n) (lim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Λ x*ker (t n) (x-w)) atTop (𝓝 (kerMass*Λ w)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have c0 := kerMass_pos
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hw (ε/(2*kerMass)) (by positivity)
  filter_upwards [lim.eventually (gt_mem_nhds δ0)] with n hn
  have ik : Integrable fun x => ker (t n) (x-w) := (integrable_ker (t0 n)).comp_sub_right w
  have e : ∫ x, Λ w*ker (t n) (x-w) = kerMass*Λ w := by
    rw [integral_const_mul, integral_sub_right_eq_self (ker (t n)), integral_ker (t0 n), mul_comm]
  rw [Real.dist_eq, ← e, ← integral_sub (integrable_mul_ker hΛ (t0 n) w) (ik.const_mul _), ← Real.norm_eq_abs]
  have b : ‖∫ x, (Λ x*ker (t n) (x-w)-Λ w*ker (t n) (x-w))‖ ≤ ∫ x, ε/(2*kerMass)*ker (t n) (x-w) := by
    refine norm_integral_le_of_norm_le (ik.const_mul _) (.of_forall fun x => ?_)
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (ker_nonneg _ _)]
    rcases le_or_gt (t n) ‖x-w‖ with h | h
    · rw [ker_zero (t0 n) (.inr h), mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (ker_nonneg _ _)
      have := hδ (by rw [dist_eq_norm]; exact h.trans hn : dist x w < δ)
      rw [Real.dist_eq] at this
      exact this.le
  refine b.trans_lt ?_
  rw [integral_const_mul, integral_sub_right_eq_self (ker (t n)), integral_ker (t0 n)]
  have : ε/(2*kerMass)*kerMass = ε/2 := by field_simp
  linarith

/-! ### The potential of a segment -/

lemma poleTop_anti (hR : 0 < R) {x y : ℂ} (h : ‖y‖ ≤ ‖x‖) : poleTop R x ≤ poleTop R y := by
  unfold poleTop
  split_ifs with a b b
  · exact le_rfl
  · rw [a, norm_zero] at h; exact absurd (norm_le_zero_iff.1 h) b
  · exact le_top
  · have := norm_pos_iff.2 b
    exact ENNReal.ofReal_le_ofReal (profile_anti (Real.log_le_log (by positivity) (by gcongr)))

/-- The singularity is integrable along the real line. -/
lemma lintegral_poleTop_real (hR : 0 < R) : ∫⁻ t : ℝ, poleTop R (t:ℂ) < ⊤ := by
  have m : Measurable fun t : ℝ => pole R (t:ℂ) := (measurable_pole R).comp Complex.measurable_ofReal
  have i : LocallyIntegrable fun t : ℝ => pole R (t:ℂ) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 4*√R) (α := 1/2) (by simp) (by norm_num)
      (.of_forall fun t => ?_) m.aestronglyMeasurable
    rw [Real.norm_of_nonneg (pole_nonneg _ _)]
    refine le_of_sq_le_sq ((pole_sq_le hR (t:ℂ)).trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hR.le, ← Real.rpow_natCast (‖t‖^(-(1/2):ℝ)), ← Real.rpow_mul (norm_nonneg _),
      Complex.norm_real]
    norm_num
  have i : Integrable fun t : ℝ => pole R (t:ℂ) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 R) fun t ht => ?_).1
      (i.integrableOn_isCompact (isCompact_closedBall 0 R))
    by_contra c
    exact ht (pole_zero hR (by rw [Complex.norm_real]; exact (not_le.1 (by simpa using c)).le))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) i.lintegral_lt_top
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
  rw [poleTop, ite_eq_right (by exact_mod_cast ht)]

lemma segment_potential (hR : 0 < R) (s : Set ℝ) (x : ℂ) :
    ∫⁻ w, poleTop R (x-w) ∂((volume.restrict s).map ((↑) : ℝ → ℂ)) ≤ ∫⁻ t : ℝ, poleTop R (t:ℂ) := by
  have m : Measurable fun w => poleTop R (x-w) := (measurable_poleTop R).comp (measurable_const.sub measurable_id)
  rw [lintegral_map m Complex.measurable_ofReal]
  calc _ ≤ ∫⁻ t in s, poleTop R ((x.re-t : ℝ) : ℂ) := lintegral_mono fun t => poleTop_anti hR (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        simpa using Complex.abs_re_le_norm (x-t))
    _ ≤ ∫⁻ t : ℝ, poleTop R ((x.re-t : ℝ) : ℂ) := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_sub_left_eq_self (fun t : ℝ => poleTop R (t:ℂ)) x.re

/-! ### The bounds -/

/-- The segment of real numbers with distance at most one from 4(ρ+1). -/
def realSegment (ρ : ℝ) : Set ℝ := Icc (4*(ρ+1)-1) (4*(ρ+1)+1)

/-- Good real points control the integral of Λ. -/
theorem real_mass_bound (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → ∀ V : Set ℝ, MeasurableSet V →
      1 ≤ volume (V ∩ realSegment ρ) → (∀ t ∈ V, Λ t ≤ A ∧ ContinuousAt Λ t) → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 ρ, Λ x ≤ C*A := by
  have R0 : 0 < 10*(ρ+1) := by positivity
  set I := ∫⁻ t : ℝ, poleTop (10*(ρ+1)) (t:ℂ)
  have I1 : I ≠ ⊤ := (lintegral_poleTop_real R0).ne
  refine ⟨(10*(ρ+1))^2*(kerMass+2*π*(1⁻¹*I.toReal)), 2*(10*(ρ+1)),
    by have := kerMass_pos; positivity, by positivity, fun Z μ Λ g A A0 V mV hV hΛ hμ => ?_⟩
  have : IsFiniteMeasure (volume.restrict (realSegment ρ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have me : MeasurableEmbedding ((↑) : ℝ → ℂ) := Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  refine mass_bound_of hρ ((volume.restrict (realSegment ρ)).map ((↑) : ℝ → ℂ)) (ENNReal.toReal_nonneg (a := I))
    one_pos ?_ (fun x => ?_) g A0 (V := (↑) '' V) (me.measurableSet_image.2 mV).nullMeasurableSet ?_ ?_ hμ
  · refine me.ae_map_iff.2 ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
    rw [mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rw [ENNReal.ofReal_toReal I1]; exact segment_potential R0 _ x
  · rw [me.map_apply, preimage_image_eq _ me.injective, Measure.restrict_apply mV, ENNReal.ofReal_one]; exact hV
  · refine .of_forall ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hΛ t ht).1, fun B B0 hB => g.average_le_of R0
      (tendsto_ker_of_continuousAt g.integrable (hΛ t ht).2) B0 hB⟩

/-- **Good real points control Λ in L².** -/
theorem real_bounds (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ σ C R, 0 ≤ C ∧ ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ),
    Girko Z μ Λ → ∀ A, 0 ≤ A → ∀ V : Set ℝ, MeasurableSet V → 1 ≤ volume (V ∩ realSegment σ) →
      (∀ t ∈ V, Λ t ≤ A ∧ ContinuousAt Λ t) → μ (closedBall 0 R) ≤ .ofReal A →
      IntegrableOn (fun x => Λ x^2) (closedBall 0 ρ) ∧ ∫ x in closedBall 0 ρ, Λ x^2 ≤ C*A^2 := by
  obtain ⟨c, r, c0, r0, sq⟩ := square_bound ρ hρ
  obtain ⟨C, R, C0, R0, mass⟩ := real_mass_bound r r0
  refine ⟨r, c*(C+1)^2, max R r, by positivity, fun Z μ Λ g A A0 V mV hV hΛ hμ => ?_⟩
  have m := mass Z μ Λ g A A0 V mV hV hΛ ((measure_mono (closedBall_subset_closedBall (le_max_left _ _))).trans hμ)
  have s := sq Z μ Λ g ((C+1)*A) (by positivity) (((measure_mono
    (closedBall_subset_closedBall (le_max_right _ _))).trans hμ).trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    (m.trans (by nlinarith))
  exact ⟨s.1, s.2.trans_eq (by ring)⟩

end SparseEdge.Eigen
