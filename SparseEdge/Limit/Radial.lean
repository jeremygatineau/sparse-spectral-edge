module

public import SparseEdge.Ginibre.Rigid
public import SparseEdge.Eigen.Jensen

@[expose] public section


/-! # Uniform test size for Jensen's truncated logarithms

The gradients are bounded by 4/|x| on the unit disk and the Laplacians
are differences of two nonnegative kernels of the same mass. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Limit
open Eigen

variable {s : ℝ} {x : ℂ}

lemma radial_test (hs : 0 < s) (h : s ≤ 1) : Test (radial 1 s) ∧ tsupport (radial 1 s) ⊆ closedBall 0 1 := by
  refine ⟨by simpa using (laplacian_radial hs h 0).1, closure_minimal ?_ isClosed_closedBall⟩
  intro y hy
  exact mem_closedBall_zero_iff.2 (le_of_not_gt fun l => hy (radial_zero hs h l.le))

private lemma pole_gradient (hs : 0 < s) (hx : x ≠ 0) :
    ‖fderiv ℝ (pole s) x‖ ≤ 2*‖x‖⁻¹ := by
  have hn : DifferentiableAt ℝ (fun y : ℂ => ‖y‖) x := differentiableAt_id.norm ℝ hx
  have he : pole s =ᶠ[𝓝 x] profile ∘ (fun y : ℂ => Real.log ‖y‖ - Real.log s) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [pole, Real.log_div (norm_ne_zero_iff.2 hy) hs.ne']
  have der := (profile_deriv _).comp_hasFDerivAt x
    ((hn.hasFDerivAt.log (norm_ne_zero_iff.2 hx)).sub_const (Real.log s))
  rw [he.fderiv_eq, der.fderiv, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (slope_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  have b : ‖fderiv ℝ (fun y : ℂ => ‖y‖) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ lipschitzWith_one_norm
  exact mul_le_mul (slope_le _) (mul_le_of_le_one_right (by positivity) b) (by positivity) (by norm_num)

lemma radial_gradient (hs : 0 < s) (_h : s ≤ 1) (hx : x ≠ 0) :
    ‖dbar (radial 1 s) x‖ ≤ 4*‖x‖⁻¹ := by
  have he : radial 1 s =ᶠ[𝓝 x] pole 1 - pole s := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact ite_eq_right hy
  have diff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (pole t) x :=
    (laplacian_profile ht hx).1.differentiableAt (by simp)
  have b : ‖fderiv ℝ (radial 1 s) x‖ ≤ 4*‖x‖⁻¹ := by
    rw [he.fderiv_eq, fderiv_sub (diff _ one_pos) (diff _ hs)]
    exact (norm_sub_le _ _).trans ((add_le_add (pole_gradient one_pos hx) (pole_gradient hs hx)).trans_eq (by ring))
  have a (z : ℂ) (hz : ‖z‖ = 1) : ‖fderiv ℝ (radial 1 s) x z‖ ≤ 4*‖x‖⁻¹ :=
    ((fderiv ℝ (radial 1 s) x).le_opNorm z).trans (by rw [hz, mul_one]; exact b)
  rw [dbar, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  linarith [a 1 norm_one, a Complex.I Complex.norm_I]

lemma radial_size : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → Ginibre.testSize (radial 1 s) ≤ B := by
  let g : ℂ → ℝ := fun x => 4*‖x‖⁻¹
  have loc : LocallyIntegrable g :=
    locallyIntegrable_of_norm_le_rpow (C := 4) (α := 1) (by simp) (by simp)
      (.of_forall fun x => by simp [g, Real.rpow_neg_one]) (by unfold g; fun_prop)
  let D := closedBall (0:ℂ) 1
  have ig : Integrable (D.indicator g) := (integrable_indicator_iff measurableSet_closedBall).2
    (loc.integrableOn_isCompact (isCompact_closedBall _ _))
  refine ⟨|2*(∫ x, D.indicator g x)+(kerMass+kerMass)|, abs_nonneg _, fun s hs h => ?_⟩
  obtain ⟨tf, sub⟩ := radial_test hs h
  have ii := ((integrable_ker one_pos).add (integrable_ker hs))
  refine (integral_mono_ae (Ginibre.testSize_integrable tf) ((ig.const_mul 2).add ii) ?_).trans ?_
  · filter_upwards [show ∀ᵐ x : ℂ, x ≠ 0 from measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)] with x hx
    simp only [Pi.add_apply, (radial_smooth_laplacian hs h x).2]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
    · by_cases dx : x ∈ D
      · rw [indicator_of_mem dx]; exact radial_gradient hs h hx
      · rw [indicator_of_notMem dx, Test.dbar_zero (mt (@sub x) dx), norm_zero]
    · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (ker_nonneg _ _), abs_of_nonneg (ker_nonneg _ _)])
  · rw [integral_add' (ig.const_mul 2) ii, integral_const_mul, integral_add' (integrable_ker one_pos) (integrable_ker hs),
      integral_ker one_pos, integral_ker hs]
    exact le_abs_self _

end SparseEdge.Limit
