module

public import SparseEdge.Ginibre.Green
public import SparseEdge.Ginibre.Second

@[expose] public section


/-! # The error of the smoothed count

For a test function f with support in the disc of radius ρ, the pencil K'_w = Q - l w and a number θ let

    ξ_κ = μ_κ(f) - π⁻¹ ∫ ∂̄f(w) Y_w² θ/(z+θw/T) dw,

the error `splitError` with the weight `modelShift`. For θ = 1 the weight is 1/z'_w with z'_w = z + w/T. At the matrix
Q/κ this is an error `gap` at the width one: π Re(v ξ_κ) = S for g = v ∂̄f/(z+w/S₀), S₀ = T/θ, and φ = ½ Re(v) Δf
(`error_gap`), and the weights satisfy the assumptions of `Bracket` (`weights`). This is Green's formula for the
logarithm of the determinant and for log(1+z̄w/S₀). -/

open MeasureTheory Matrix Finset Metric
open scoped Real Laplacian Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

/-- The weight ∂̄f/z' with z' = z + w/T, for |z| = 1 in the form z̄ ∂̄f/(1+z̄w/T). -/
def drift (f : ℂ → ℝ) (z : ℂ) (T : ℝ) (w : ℂ) : ℂ := conj z*dbar f w/tilt z T w

/-- The weight θ/(z+θw/T) in the error, equal to 1/z'_w for θ = 1. -/
def modelShift (z : ℂ) (T θ : ℝ) (w : ℂ) : ℂ := θ*invShift z (θ/T : ℝ) w

lemma drift_eq (f : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) (T θ : ℝ) (w : ℂ) :
    dbar f w*modelShift z T θ w = θ*drift f z (T/θ) w := by
  have u : conj z*z = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; simp
  have z0 : conj z ≠ 0 := left_ne_zero_of_mul_eq_one u
  have : tilt z (T/θ) w = conj z*(z+(θ/T : ℝ)*w) := by rw [tilt, mul_add, u]; push_cast; rw [div_div_eq_mul_div]; ring
  rw [drift, this, mul_div_mul_left _ _ z0, modelShift, invShift, div_eq_mul_inv]; ring

lemma tilt_ne {z w : ℂ} {T : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ < T) : tilt z T w ≠ 0 := by
  have t0 : 0 < T := (norm_nonneg w).trans_lt hw
  intro h
  have := tilt_sub hz le_rfl t0 (w := w)
  rw [h, zero_sub, norm_neg, norm_one, le_div_iff₀ t0] at this
  linarith

section
variable {f : ℂ → ℝ} (tf : Test f) {ρ T : ℝ} (hf : tsupport f ⊆ closedBall 0 ρ) {z : ℂ} (hz : ‖z‖ = 1)
include tf hf hz

lemma drift_nice (hT : ρ < T) : Continuous (drift f z T) ∧ HasCompactSupport (drift f z T) := by
  have zero {w} (hw : w ∉ tsupport f) : drift f z T w = 0 := by simp [drift, Test.dbar_zero hw]
  refine ⟨continuous_iff_continuousAt.2 fun w => ?_, HasCompactSupport.of_support_subset_isCompact tf.compact
    fun _ hx => by_contra fun c => hx (zero c)⟩
  by_cases hw : w ∈ tsupport f
  · have t : tilt z T w ≠ 0 := tilt_ne hz ((mem_closedBall_zero_iff.1 (hf hw)).trans_lt hT)
    have c : Continuous (tilt z T) := by unfold tilt; fun_prop
    exact (continuous_const.mul tf.dbar_continuous).continuousAt.div c.continuousAt t
  · have : drift f z T =ᶠ[nhds w] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hw] with y hy using zero hy
    exact continuousAt_const.congr this.symm

/-- The weight is bounded by a function that does not depend on T. -/
lemma drift_le (hρ : 0 ≤ ρ) (hT : 2*ρ < T) (w : ℂ) : ‖drift f z T w‖ ≤ 2*‖dbar f w‖ := by
  by_cases hw : w ∈ tsupport f
  · have t0 : 0 < T := by linarith
    have a := tilt_sub hz (mem_closedBall_zero_iff.1 (hf hw)) t0
    have b : ρ/T ≤ 1/2 := by rw [div_le_iff₀ t0]; linarith
    have c := norm_sub_norm_le (1:ℂ) (1-tilt z T w)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at c
    have d : 1/2 ≤ ‖tilt z T w‖ := by linarith
    rw [drift, norm_div, norm_mul, RCLike.norm_conj, hz, one_mul, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (dbar f w)]
  · simp [drift, Test.dbar_zero hw]

end

section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma AA_scale (Q : Matrix n n ℂ) {κ : ℝ} (hκ : 0 < κ) : AA (κ⁻¹ • Q) = κ • (Q*K κ Q) := by
  rw [AA, KK_scale Q hκ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; field_simp

lemma pencil_scale (Q : Matrix n n ℂ) (l w : ℂ) (κ : ℝ) : pencil (κ⁻¹ • Q) (l/κ) w = κ⁻¹ • pencil Q l w := by
  rw [pencil, pencil, smul_sub]
  congr 1
  ext i j
  simp; ring

variable {f : ℂ → ℝ} (tf : Test f)
include tf

/-- The logarithmic part of the error. -/
lemma log_part (v l : ℂ) (Q : Matrix n n ℂ) : average (fun w => v.re/2*(Δ f) w) (smoothLog 1) l Q
    = (v*∫ w, l*conj (AA (pencil Q l w)).trace*dbar f w).re := by
  have e := log_flux one_pos tf Q l
  have t : (∫ w, l*conj (AA (pencil Q l w)).trace*dbar f w) = ∫ w, l*conj (flux 1 (pencil Q l w))*dbar f w := rfl
  rw [t, e, average, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.re_mul_ofReal]
  refine Eq.trans ?_ (by ring : v.re/2*(∫ w, smoothLog 1 (pencil Q l w)*(Δ f) w) = _)
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by simp only [smul_eq_mul]; ring)

/-- The weights g = v ∂̄f/z' and φ = ½ Re(v) Δf satisfy the assumptions of the integration by parts. -/
theorem weights {ρ T L : ℝ} (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T) {z : ℂ} (hz : ‖z‖ = 1)
    (v : ℂ) : Weights n (fun w => v*drift f z T w) (fun w => v.re/2*(Δ f) w) (L:ℂ) (-(conj z*(L/T : ℝ))) T := by
  obtain ⟨c, s⟩ := drift_nice tf hf hz (T := T) (by linarith)
  have t0 : (T:ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by linarith)
  refine ⟨continuous_const.mul c, s.mul_left, continuous_const.mul tf.laplacian_continuous, tf.laplacian_compact.mul_left,
    ?_, fun Q => ?_⟩
  · have : ∫ w, drift f z T w = 0 := tilt_flux tf hρ hf hT hz
    rw [integral_const_mul, this, mul_zero]
  · set l := -(conj z*(L/T : ℝ))
    have cA : Continuous (AA (n := n)) := smooth_KA.2.nice.1
    have ct : Continuous fun w => conj (AA (pencil Q l w)).trace :=
      Complex.continuous_conj.comp (cA.comp (pencil_points Q l)).matrix_trace
    have i : Integrable fun w => l*conj (AA (pencil Q l w)).trace*dbar f w :=
      ((continuous_const.mul ct).mul tf.dbar_continuous).integrable_of_hasCompactSupport (dbar_compact tf).mul_left
    have p (w : ℂ) : (v*drift f z T w*(L-l*w)*conj (AA (pencil Q l w)).trace).re
        = -T*(v*(l*conj (AA (pencil Q l w)).trace*dbar f w)).re := by
      rw [← Complex.re_ofReal_mul]
      congr 1
      by_cases hw : w ∈ tsupport f
      · have t : tilt z T w ≠ 0 := tilt_ne hz (by have := mem_closedBall_zero_iff.1 (hf hw); linarith)
        have e : (L:ℂ)-l*w = L*tilt z T w := by simp only [l, tilt]; push_cast; field_simp; ring
        rw [e, drift]
        simp only [l]; push_cast; field_simp
      · simp [drift, Test.dbar_zero hw]
    have r : ∫ w, (v*(l*conj (AA (pencil Q l w)).trace*dbar f w)).re =
        (∫ w, v*(l*conj (AA (pencil Q l w)).trace*dbar f w)).re :=
      integral_re (i.const_mul v)
    simp only [p]
    rw [integral_const_mul, r, integral_const_mul, log_part tf]; ring

/-- **The error is an error at the width one.** -/
theorem error_gap {ρ T θ κ : ℝ} (hκ : 0 < κ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : ρ < T/θ) {z : ℂ} (hz : ‖z‖ = 1)
    (v l : ℂ) (Q : Matrix n n ℂ) :
    gap (fun w => v*drift f z (T/θ) w) (fun w => v.re/2*(Δ f) w) (l/κ) (θ/κ^2) (κ⁻¹ • Q)
      = π*(v*splitError κ Q l (modelShift z T θ) f).re := by
  obtain ⟨c, s⟩ := drift_nice tf hf hz hT
  have k0 : (κ:ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have p0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have one : ∫ w, l/κ*conj (AA (pencil (κ⁻¹ • Q) (l/κ) w)).trace*dbar f w
      = ∫ w, l*conj (flux κ (pencil Q l w))*dbar f w := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [pencil_scale, AA_scale _ hκ, trace_smul, flux]
    simp; field_simp; simp
  have cw := (pencilLevel_continuous hκ Q l).pow 2
  have i : Integrable fun w => drift f z (T/θ) w*(pencilLevel κ Q l w^2 : ℝ) :=
    (c.mul (Complex.continuous_ofReal.comp cw)).integrable_of_hasCompactSupport s.mul_right
  have two : θ/κ^2*average (fun w => (v*drift f z (T/θ) w).re) (fun Q => kk Q 1^2) (l/κ) (κ⁻¹ • Q)
      = (v*(θ*∫ w, drift f z (T/θ) w*(pencilLevel κ Q l w^2 : ℝ))).re := by
    rw [mul_left_comm, Complex.re_ofReal_mul, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [← integral_const_mul, average, ← integral_div]
    refine Eq.trans (integral_congr_ae (.of_forall fun w => ?_)) (integral_re (i.const_mul v))
    simp only [pencil_scale, kk_scale _ hκ, smul_eq_mul, ← mul_assoc v]
    change _ = Complex.re _
    rw [Complex.re_mul_ofReal, pencilLevel]; field_simp
  have three : ∫ w, dbar f w*modelShift z T θ w*(pencilLevel κ Q l w^2 : ℝ)
      = θ*∫ w, drift f z (T/θ) w*(pencilLevel κ Q l w^2 : ℝ) := by
    simp only [drift_eq f hz]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w => mul_assoc _ _ _)
  rw [gap, two, log_part tf, one, ← Complex.re_ofReal_mul, ← Complex.sub_re, splitError, mass_flux hκ tf, three]
  congr 1
  field_simp

end
end SparseEdge.Ginibre
