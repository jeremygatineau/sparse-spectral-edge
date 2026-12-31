module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SparseEdge.Eigen.SplitError
public import SparseEdge.Ginibre.Model
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section


/-! # The smoothed zeros through the trace of the resolvent

For a pencil Q_w = Q - l w and a test function f the smoothed zeros are

    π μ_κ(f) = ∫ l ∂̄f(w) conj Tr Q_w(Q_w*Q_w+κ²)⁻¹ dw = ½ ∫ Δf ½ log det(Q_w*Q_w+κ²) dw   (`mass_flux`, `log_flux`),

because the derivative of ½ log det(Q_w*Q_w+κ²) in w is a trace. For the scalar pencil 1+z̄w/T without the width the
same integral vanishes if the zero -zT is outside the support of f (`tilt_flux`). Both facts follow from
`green_parts`, the formula ∫ 2∂G 2∂̄f = -∫ G Δf. -/

open MeasureTheory Matrix Finset Filter Topology Metric
open scoped Real ComplexConjugate Laplacian ContDiff
noncomputable section
namespace SparseEdge.Ginibre
open Resolvent Eigen

variable {f G : ℂ → ℝ}

lemma test_fderiv (tf : Test f) (v : ℂ) : ContDiff ℝ ∞ (fun w => fderiv ℝ f w v) ∧
    HasCompactSupport fun w => fderiv ℝ f w v :=
  ⟨(tf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, tf.compact.fderiv_apply (𝕜 := ℝ) v⟩

lemma dbar_compact (tf : Test f) : HasCompactSupport (dbar f) :=
  HasCompactSupport.of_support_subset_isCompact tf.compact fun _ hx => by_contra fun c => hx (Test.dbar_zero c)

lemma slope_continuous (hG : ContDiff ℝ ∞ G) (v : ℂ) : Continuous fun w => fderiv ℝ G w v :=
  ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

lemma pair_integrable {a b : ℂ → ℝ} (ha : Continuous a) (hb : Continuous b) (cb : HasCompactSupport b) :
    Integrable fun w => a w*b w := (ha.mul hb).integrable_of_hasCompactSupport cb.mul_left

/-- The second derivative of f in two directions. -/
def second (f : ℂ → ℝ) (u v w : ℂ) : ℝ := fderiv ℝ (fun w => fderiv ℝ f w v) w u

lemma second_eq (tf : Test f) (u v w : ℂ) : second f u v w = iteratedFDeriv ℝ 2 f w ![u, v] := by
  have := ((tf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
  rw [second, iteratedFDeriv_two_apply, fderiv_clm_apply this (differentiableAt_const v)]
  simp

lemma second_symm (tf : Test f) (u v w : ℂ) : second f u v w = second f v u w := by
  have h : IsSymmSndFDerivAt ℝ f w := ContDiffAt.isSymmSndFDerivAt (n := ∞) tf.smooth.contDiffAt (by simp)
  rw [second_eq tf, second_eq tf, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact h u v

lemma second_integrable (tf : Test f) (hG : ContDiff ℝ ∞ G) (u v : ℂ) : Integrable fun w => G w*second f u v w :=
  pair_integrable hG.continuous (slope_continuous (test_fderiv tf v).1 u) ((test_fderiv tf v).2.fderiv_apply (𝕜 := ℝ) u)

lemma slope_integrable (tf : Test f) (hG : ContDiff ℝ ∞ G) (u v : ℂ) :
    Integrable fun w => fderiv ℝ G w u*fderiv ℝ f w v :=
  pair_integrable (slope_continuous hG u) (test_fderiv tf v).1.continuous (test_fderiv tf v).2

lemma line_parts (tf : Test f) (hG : ContDiff ℝ ∞ G) (u v : ℂ) :
    ∫ w, fderiv ℝ G w u*fderiv ℝ f w v = -∫ w, G w*second f u v w := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (slope_integrable tf hG u v) (second_integrable tf hG u v)
    (pair_integrable hG.continuous (test_fderiv tf v).1.continuous (test_fderiv tf v).2)
    (fun x _ => hG.differentiable (by simp) x) (fun x _ => (test_fderiv tf v).1.differentiable (by simp) x)
  rw [← neg_eq_iff_eq_neg]; exact this.symm

lemma green_real (tf : Test f) (hG : ContDiff ℝ ∞ G) :
    ∫ w, (fderiv ℝ G w 1*fderiv ℝ f w 1+fderiv ℝ G w Complex.I*fderiv ℝ f w Complex.I) = -∫ w, G w*(Δ f) w := by
  have e (w : ℂ) : G w*(Δ f) w = G w*second f 1 1 w+G w*second f Complex.I Complex.I w := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, second_eq tf, second_eq tf, mul_add]
  simp only [e]
  rw [integral_add (slope_integrable tf hG _ _) (slope_integrable tf hG _ _), line_parts tf hG, line_parts tf hG,
    integral_add (second_integrable tf hG _ _) (second_integrable tf hG _ _), neg_add]

lemma green_curl (tf : Test f) (hG : ContDiff ℝ ∞ G) :
    ∫ w, (fderiv ℝ G w 1*fderiv ℝ f w Complex.I-fderiv ℝ G w Complex.I*fderiv ℝ f w 1) = 0 := by
  rw [integral_sub (slope_integrable tf hG _ _) (slope_integrable tf hG _ _), line_parts tf hG, line_parts tf hG,
    funext (second_symm tf Complex.I 1), sub_self]

lemma integral_pair {A B : ℂ → ℝ} (hA : Integrable A) (hB : Integrable B) :
    ∫ w, ((A w : ℂ)+B w*Complex.I)/2 = ((∫ w, A w : ℝ)+(∫ w, B w : ℝ)*Complex.I)/2 := by
  have a : Integrable fun w => (A w : ℂ) := hA.ofReal
  have b : Integrable fun w => (B w : ℂ)*Complex.I := Integrable.mul_const hB.ofReal _
  have c : ∫ w, (B w : ℂ)*Complex.I = (∫ w, (B w : ℂ))*Complex.I := integral_mul_const _ _
  rw [integral_div, integral_add a b, c, integral_complex_ofReal, integral_complex_ofReal]

/-- **Green's formula with one derivative on each side**, for a real function G. -/
theorem green_parts (tf : Test f) (hG : ContDiff ℝ ∞ G) :
    ∫ w, ((fderiv ℝ G w 1 : ℂ)-Complex.I*(fderiv ℝ G w Complex.I : ℝ))*dbar f w = -(∫ w, G w*(Δ f) w : ℝ)/2 := by
  have e (w : ℂ) : ((fderiv ℝ G w 1 : ℂ)-Complex.I*(fderiv ℝ G w Complex.I : ℝ))*dbar f w
      = (((fderiv ℝ G w 1*fderiv ℝ f w 1+fderiv ℝ G w Complex.I*fderiv ℝ f w Complex.I : ℝ):ℂ)
        +((fderiv ℝ G w 1*fderiv ℝ f w Complex.I-fderiv ℝ G w Complex.I*fderiv ℝ f w 1 : ℝ):ℂ)*Complex.I)/2 := by
    rw [dbar]; push_cast; linear_combination -(fderiv ℝ G w Complex.I*fderiv ℝ f w Complex.I : ℂ)/2*Complex.I_sq
  have a := (slope_integrable tf hG 1 1).add (slope_integrable tf hG Complex.I Complex.I)
  have b := (slope_integrable tf hG 1 Complex.I).sub (slope_integrable tf hG Complex.I 1)
  have := integral_pair a b
  simp only [Pi.add_apply, Pi.sub_apply] at this
  rw [integral_congr_ae (.of_forall e), this, green_curl tf hG, green_real tf hG]
  simp

/-- The trace Tr Q(Q*Q+κ²)⁻¹. -/
def flux {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ) (Q : Matrix n n ℂ) : ℂ := (Q*K κ Q).trace

section
variable {n : Type*} [Fintype n] [DecidableEq n] {κ : ℝ}

/-- The smooth logarithm through a trace. -/
theorem log_flux (hκ : 0 < κ) (tf : Test f) (Q : Matrix n n ℂ) (l : ℂ) :
    ∫ w, l*conj (flux κ (pencil Q l w))*dbar f w = (∫ w, smoothLog κ (pencil Q l w)*(Δ f) w : ℝ)/2 := by
  have sm := smoothLog_smooth Q l hκ
  have d (w v : ℂ) : fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w v = -(l*conj (flux κ (pencil Q l w))*v).re := by
    have a := smoothLog_deriv hκ (pencil_deriv Q l w v 0)
    have line : HasDerivAt (fun t : ℝ => w+t*v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add w
    have b := ((sm.differentiable (by simp)) w).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) line (by simp)
    have := b.unique a
    rw [this, flux, trace_mul_comm]; simp; ring
  have e (w : ℂ) : l*conj (flux κ (pencil Q l w))*dbar f w =
      -((((fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w 1 : ℝ):ℂ)
      -Complex.I*(fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w Complex.I : ℝ))*dbar f w) := by
    rw [d, d, ← neg_mul]
    congr 1
    apply Complex.ext <;> simp
  simp only [e]
  rw [integral_neg, green_parts tf sm]; ring

/-- **The smoothed zeros through a trace.** -/
theorem mass_flux (hκ : 0 < κ) (tf : Test f) (Q : Matrix n n ℂ) (l : ℂ) :
    ((∫ w, f w ∂pencilMass κ Q l : ℝ):ℂ) = (π:ℂ)⁻¹*∫ w, l*conj (flux κ (pencil Q l w))*dbar f w := by
  rw [log_flux hκ tf, integral_pencilMass tf hκ]; push_cast; ring

end

/-- The logarithm of the scalar pencil is harmonic near the support of f. -/
lemma tilt_log (tf : Test f) {ρ T : ℝ} (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T) {z : ℂ}
    (hz : ‖z‖ = 1) : ∫ w, Real.log ‖tilt z T w‖*(Δ f) w = 0 := by
  have t0 : 0 < T := by linarith
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have out : -(z*T) ∉ tsupport f := fun h => by
    have := hf h
    rw [mem_closedBall_zero_iff, norm_neg, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg t0.le] at this
    linarith
  have e (w : ℂ) (hw : w ≠ -(z*T)) : Real.log ‖tilt z T w‖ = Real.log ‖w-(-(z*T))‖-Real.log T := by
    have u : conj z*z = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; simp
    have : tilt z T w = conj z*(w-(-(z*T)))/T := by
      have : (T:ℂ) ≠ 0 := by exact_mod_cast t0.ne'
      unfold tilt; field_simp; linear_combination -(T:ℂ)*u
    rw [this, norm_div, norm_mul, RCLike.norm_conj, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg t0.le,
      Real.log_div (by simpa using sub_ne_zero.2 hw) t0.ne']
  have ae : ∀ᵐ w : ℂ, w ≠ -(z*T) := by simp [ae_iff]
  have i {g : ℂ → ℝ} (h : LocallyIntegrable g) : Integrable fun w => g w*(Δ f) w :=
    h.integrable_smul_right_of_hasCompactSupport tf.laplacian_continuous tf.laplacian_compact
  calc _ = ∫ w, (Real.log ‖w-(-(z*T))‖*(Δ f) w-Real.log T*(Δ f) w) := integral_congr_ae (by
        filter_upwards [ae] with w hw; rw [e w hw, sub_mul])
    _ = 0 := by
      rw [integral_sub (i (log_integrable _)) (i (locallyIntegrable_const _)), integral_const_mul,
        tf.integral_laplacian, tf.integral_log, image_eq_zero_of_notMem_tsupport out]; simp

/-- **The scalar part vanishes.** -/
theorem tilt_flux (tf : Test f) {ρ T : ℝ} (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T) {z : ℂ}
    (hz : ‖z‖ = 1) : ∫ w, conj z*dbar f w/tilt z T w = 0 := by
  have t0 : 0 < T := by linarith
  let χ : ContDiffBump (0:ℂ) := ⟨3/2*ρ, 2*ρ, by positivity, by linarith⟩
  let G : ℂ → ℝ := fun w => χ w*(Complex.log (tilt z T w)).re
  have slit {w : ℂ} (hw : ‖w‖ < T) : tilt z T w ∈ Complex.slitPlane := by
    left
    have : |(conj z*w/T).re| < 1 := by
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      rw [norm_div, norm_mul, RCLike.norm_conj, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg t0.le,
        div_lt_one t0]; exact hw
    have := (abs_lt.1 this).1
    simp only [tilt, Complex.add_re, Complex.one_re]; linarith
  have ts : ContDiff ℝ ∞ (tilt z T) := by unfold tilt; fun_prop
  have sm {w : ℂ} (hw : ‖w‖ < T) : ContDiffAt ℝ ∞ (fun w => (Complex.log (tilt z T w)).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log (n := ∞) (slit hw)).restrict_scalars ℝ).comp w ts.contDiffAt)
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ T with hw | hw
    · exact χ.contDiff.contDiffAt.mul (sm hw)
    · have : G =ᶠ[𝓝 w] fun _ => 0 := by
        have : ∀ᶠ y in 𝓝 w, 2*ρ < ‖y‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
        filter_upwards [this] with y hy
        have : χ y = 0 := χ.zero_of_le_dist (by simpa [χ] using hy.le)
        simp [G, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have near {w : ℂ} (hw : w ∈ tsupport f) : G =ᶠ[𝓝 w] fun w => (Complex.log (tilt z T w)).re := by
    have := hf hw
    rw [mem_closedBall_zero_iff] at this
    have : ∀ᶠ y in 𝓝 w, ‖y‖ < 3/2*ρ := continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hy.le)
    simp [G, this]
  have d {w : ℂ} (hw : w ∈ tsupport f) (v : ℂ) : fderiv ℝ G w v = (conj z*v/T/tilt z T w).re := by
    have hw' : ‖w‖ < T := by have := hf hw; rw [mem_closedBall_zero_iff] at this; linarith
    have line : HasDerivAt (fun t : ℝ => w+t*v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add w
    have a : HasDerivAt (fun t : ℝ => tilt z T (w+t*v)) (conj z*v/T) 0 := by
      simpa [tilt] using ((line.const_mul (conj z)).div_const (T:ℂ)).const_add 1
    have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (a.clog_real (by simpa using slit hw'))
    have c := ((hG.differentiable (by simp)) w).hasFDerivAt
    rw [(near hw).fderiv_eq] at c ⊢
    have := (c.congr_of_eventuallyEq (near hw).symm).comp_hasDerivAt_of_eq (0:ℝ) line (by simp)
    simpa using this.unique b
  have p := green_parts tf hG
  have zero : ∫ w, G w*(Δ f) w = 0 := by
    rw [← tilt_log tf hρ hf hT hz]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases hw : w ∈ tsupport f
    · simp only [(near hw).self_of_nhds, Complex.log_re]
    · simp [Test.laplacian_zero hw]
  have T' : (T:ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  rw [zero, Complex.ofReal_zero, neg_zero, zero_div] at p
  rw [← mul_zero (T:ℂ), ← p, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  by_cases hw : w ∈ tsupport f
  · have e : ((fderiv ℝ G w 1 : ℝ):ℂ)-Complex.I*(fderiv ℝ G w Complex.I : ℝ) = conj z/T/tilt z T w := by
      have m : conj z*Complex.I/T/tilt z T w = Complex.I*(conj z/T/tilt z T w) := by ring
      rw [d hw, d hw, mul_one, m]
      generalize conj z/T/tilt z T w = u
      apply Complex.ext <;> simp
    rw [e]; field_simp
  · simp [Test.dbar_zero hw]

end SparseEdge.Ginibre
