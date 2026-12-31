module

public import SparseEdge.Bulk.EdgePositiveScore
public import Mathlib.Analysis.Complex.Harmonic.Poisson

@[expose] public section


open MeasureTheory Real Complex Metric InnerProductSpace
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

def disc (a x : ℂ) := (‖a‖^2 - ‖x‖^2)^2 + 2*(‖a‖^2+‖x‖^2)+1

lemma disc_pos (a x : ℂ) : 0 < disc a x := by unfold disc; positivity

lemma sub_sq (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x * conj y).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 500000 in
lemma angular (a x : ℂ) :
    circleAverage (fun u => (1 + ‖u*x-a‖^2)⁻¹) 0 1 = (√(disc a x))⁻¹ := by
  let d := √(disc a x)
  let B := 1 + ‖x‖^2 + ‖a‖^2
  let s := (B + d)/2
  let q := (a * conj x) / (s : ℂ)
  have hd : 0 < d := Real.sqrt_pos.mpr (disc_pos a x)
  have hs : 0 < s := by unfold s B; positivity
  have h : s*(s-d) = ‖a‖^2*‖x‖^2 := by
    have e : d^2 = disc a x := Real.sq_sqrt (disc_pos a x).le
    unfold disc at e
    unfold s B
    linear_combination -e/4
  have t : s * ‖q‖^2 = s-d := by
    unfold q
    rw [norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs,div_pow,mul_pow,← h]
    field_simp
  have hq : q ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖q‖^2 by nlinarith) hs.le]
  have av : circleAverage (poissonKernel 0 q) 0 1 = 1 := by
    have hc : HarmonicOnNhd (fun _ : ℂ => (1:ℝ)) (closedBall 0 1) := harmonicOnNhd_const _
    have r := hc.circleAverage_poissonKernel_smul hq
    rw [show poissonKernel 0 q • (fun _ => (1:ℝ)) = poissonKernel 0 q by ext; simp] at r
    exact r
  change _ = d⁻¹
  refine Eq.trans ?_ (show circleAverage (d⁻¹ • poissonKernel 0 q) 0 1 = d⁻¹ by rw [circleAverage_smul,av,smul_eq_mul,mul_one])
  apply circleAverage_congr_sphere
  intro u hu
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  have cr : s * (u * conj q).re = (u*x*conj a).re := by
    rw [← Complex.re_ofReal_mul]
    apply congrArg Complex.re
    simp only [q,map_div₀,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  have e : s * ‖u-q‖^2 = 1 + ‖u*x-a‖^2 := by
    rw [sub_sq,sub_sq,hu',norm_mul,hu',one_mul]
    have v : 2*s = B+d := by unfold s; ring
    unfold B at v
    linarith
  have hn : 0 < ‖u-q‖^2 := pos_of_mul_pos_right (by rw [e]; positivity : 0 < s * ‖u-q‖^2) hs.le
  simp only [Pi.smul_apply,smul_eq_mul,poissonKernel_def,sub_zero,hu',one_pow,← e]
  field_simp
  rw [show s * (1 - ‖q‖^2) = d by linarith]

end SparseEdge.Bulk.EdgePositive
