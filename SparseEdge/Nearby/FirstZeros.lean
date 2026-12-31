module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SparseEdge.Nearby.DataInputs
public import SparseEdge.Nearby.FirstSetup

@[expose] public section


/-! # The smoothed zeros and the trace of M₂₁

For a pencil P_w = Q-l w and a test function f the integral of f against the smoothed zeros is

    ∫ f dμ_κ = π⁻¹ ∫ ∂̄f(w) l Tr M₂₁(w) dw

(`mass_dbar`). Indeed l Tr M₂₁ = -(∂_x-i∂_y)Λ for the regularized log-determinant Λ, and one integrates by parts twice. The
imaginary part vanishes since the second derivatives of f commute. `dbar_inverse` says that ∂̄f/z_w has integral zero, since
1/z_w is analytic on the support of f. -/
open MeasureTheory Matrix Finset Metric
open scoped ComplexConjugate Real Laplacian ContDiff
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent Eigen

/-- The trace of M₂₁ in terms of the inverse Gram matrix. -/
lemma cross_trace {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (P : Matrix (Fin n) (Fin n) ℂ) :
    crossTrace κ P = conj (K κ P*P).trace := by
  have p := K_push hκ Pᴴ
  rw [conjTranspose_conjTranspose] at p
  have e : crossTrace κ P = (Pᴴ*K κ Pᴴ).trace := by
    simp only [crossTrace, cell, res_blocks hκ, fromBlocks_apply₂₁, Matrix.trace, Matrix.diag_apply]
  rw [e, ← p, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, K_star, trace_mul_comm]

section line
variable {f g : ℂ → ℝ}

/-- A directional derivative of a test function is a test function. -/
lemma test_line (tf : Test f) (v : ℂ) : Test fun w => fderiv ℝ f w v :=
  ⟨(tf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, tf.compact.fderiv_apply ℝ v⟩

/-- Integration by parts for a test function and a smooth function. -/
lemma line_parts (tf : Test f) (sg : ContDiff ℝ ∞ g) (v : ℂ) :
    ∫ w, f w*fderiv ℝ g w v = -∫ w, fderiv ℝ f w v*g w := by
  have cg := sg.continuous
  have dg : Continuous fun w => fderiv ℝ g w v := (sg.continuous_fderiv (by simp)).clm_apply continuous_const
  have tl := test_line tf v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((tl.smooth.continuous.mul cg).integrable_of_hasCompactSupport tl.compact.mul_right)
    ((tf.smooth.continuous.mul dg).integrable_of_hasCompactSupport tf.compact.mul_right)
    ((tf.smooth.continuous.mul cg).integrable_of_hasCompactSupport tf.compact.mul_right)
    (fun x _ => tf.smooth.differentiable (by simp) x) (fun x _ => sg.differentiable (by simp) x)

/-- The second derivatives. -/
lemma line_second (tf : Test f) (u v w : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w u) w v = fderiv ℝ (fderiv ℝ f) w v u := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (tf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  rw [fderiv_clm_apply d (differentiableAt_const u)]
  simp

lemma line_symm (tf : Test f) (u v w : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w u) w v = fderiv ℝ (fun w => fderiv ℝ f w v) w u := by
  rw [line_second tf, line_second tf]
  exact (tf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)) v u

lemma line_laplacian (tf : Test f) (w : ℂ) : (Δ f) w =
    fderiv ℝ (fun w => fderiv ℝ f w 1) w 1+fderiv ℝ (fun w => fderiv ℝ f w Complex.I) w Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, line_second tf, line_second tf]
  simp [iteratedFDeriv_two_apply]

/-- The product of ∂̄f with the derivative ∂_x-i∂_y of a smooth function. -/
lemma parts_dbar (tf : Test f) (sg : ContDiff ℝ ∞ g) :
    ∫ w, dbar f w*((fderiv ℝ g w 1 : ℝ)-Complex.I*(fderiv ℝ g w Complex.I : ℝ)) =
      ((-(1/2)*∫ w, g w*(Δ f) w : ℝ) : ℂ) := by
  have t1 := test_line tf 1; have ti := test_line tf Complex.I
  have int {h : ℂ → ℝ} (th : Test h) (v : ℂ) : Integrable fun w => h w*fderiv ℝ g w v :=
    (th.smooth.continuous.mul ((sg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      th.compact.mul_right
  have int' {h : ℂ → ℝ} (th : Test h) : Integrable fun w => h w*g w :=
    (th.smooth.continuous.mul sg.continuous).integrable_of_hasCompactSupport th.compact.mul_right
  have re : ∫ w, (fderiv ℝ f w 1*fderiv ℝ g w 1+fderiv ℝ f w Complex.I*fderiv ℝ g w Complex.I) =
      -∫ w, g w*(Δ f) w := by
    rw [integral_add (int t1 1) (int ti _), line_parts t1 sg, line_parts ti sg, ← neg_add,
      ← integral_add (int' (test_line t1 1)) (int' (test_line ti _))]
    congr 2; funext w; rw [line_laplacian tf]; ring
  have im : ∫ w, (fderiv ℝ f w Complex.I*fderiv ℝ g w 1-fderiv ℝ f w 1*fderiv ℝ g w Complex.I) = 0 := by
    rw [integral_sub (int ti 1) (int t1 _), line_parts ti sg, line_parts t1 sg]
    have : (fun w => fderiv ℝ (fun w => fderiv ℝ f w Complex.I) w 1*g w) =
        fun w => fderiv ℝ (fun w => fderiv ℝ f w 1) w Complex.I*g w := by funext w; rw [line_symm tf]
    rw [this, sub_self]
  have pt (w : ℂ) : dbar f w*((fderiv ℝ g w 1 : ℝ)-Complex.I*(fderiv ℝ g w Complex.I : ℝ)) =
      ((1/2*(fderiv ℝ f w 1*fderiv ℝ g w 1+fderiv ℝ f w Complex.I*fderiv ℝ g w Complex.I) : ℝ) : ℂ)
        +((1/2*(fderiv ℝ f w Complex.I*fderiv ℝ g w 1-fderiv ℝ f w 1*fderiv ℝ g w Complex.I) : ℝ) : ℂ)*Complex.I := by
    rw [dbar]; push_cast
    linear_combination -(1/2)*(fderiv ℝ f w Complex.I : ℂ)*(fderiv ℝ g w Complex.I : ℂ)*Complex.I_sq
  have i1 := ((int t1 1).add (int ti Complex.I)).const_mul (1/2)
  have i2 := ((int ti 1).sub (int t1 Complex.I)).const_mul (1/2)
  simp only [Pi.add_apply, Pi.sub_apply] at i1 i2
  have j1 : Integrable fun w => ((1/2*(fderiv ℝ f w 1*fderiv ℝ g w 1+
      fderiv ℝ f w Complex.I*fderiv ℝ g w Complex.I) : ℝ) : ℂ) := i1.ofReal
  have j2 : Integrable fun w => ((1/2*(fderiv ℝ f w Complex.I*fderiv ℝ g w 1-
      fderiv ℝ f w 1*fderiv ℝ g w Complex.I) : ℝ) : ℂ)*Complex.I := i2.ofReal.mul_const _
  rw [integral_congr_ae (.of_forall pt), integral_add j1 j2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_const_mul, integral_const_mul, re, im]
  push_cast; ring

end line

section mass
variable {n : ℕ} {κ : ℝ} {l : ℂ} {f : ℂ → ℝ}

/-- The derivatives of the regularized log-determinant along the pencil. -/
lemma log_line (hκ : 0 < κ) (Q : Matrix (Fin n) (Fin n) ℂ) (w v : ℂ) :
    fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w v = -(l*v*crossTrace κ (pencil Q l w)).re := by
  have s := (smoothLog_smooth Q l hκ).differentiable (by simp) w
  have a := smoothLog_deriv hκ (pencil_deriv Q l w v 0)
  have b : HasDerivAt (fun t : ℝ => w+t*v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add w
  have s' : HasFDerivAt (fun w => smoothLog κ (pencil Q l w)) (fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w)
      (w+(0:ℝ)*v) := by simpa using s.hasFDerivAt
  have c := s'.comp_hasDerivAt (0:ℝ) b
  have := c.unique a
  rw [this, Complex.ofReal_zero, zero_mul, add_zero, cross_trace hκ, ← Complex.conj_re]
  simp only [map_mul, Complex.conj_conj]

/-- **The smoothed zeros and the trace of M₂₁.** -/
theorem mass_dbar (tf : Test f) (hκ : 0 < κ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    ((∫ w, f w ∂pencilMass κ Q l : ℝ) : ℂ) = (π:ℂ)⁻¹*∫ w, dbar f w*(l*crossTrace κ (pencil Q l w)) := by
  have pt (w : ℂ) : dbar f w*(l*crossTrace κ (pencil Q l w)) = -(dbar f w*
      ((fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w 1 : ℝ)
        -Complex.I*(fderiv ℝ (fun w => smoothLog κ (pencil Q l w)) w Complex.I : ℝ))) := by
    rw [log_line hκ Q w 1, log_line hκ Q w Complex.I, mul_one, mul_right_comm l, ← mul_neg]
    congr 1
    generalize l*crossTrace κ (pencil Q l w) = T
    apply Complex.ext <;> simp
  rw [integral_congr_ae (.of_forall pt), integral_neg, parts_dbar tf (smoothLog_smooth Q l hκ), integral_pencilMass tf hκ]
  push_cast
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-! ### The analytic term -/

/-- For a function g which is analytic near the support of f the integral of g ∂̄f vanishes. -/
theorem dbar_analytic (tf : Test f) {g g' : ℂ → ℂ} (hg : ∀ w ∈ tsupport f, HasDerivAt g (g' w) w)
    (cg : ContinuousOn g' (tsupport f)) : ∫ w, dbar f w*g w = 0 := by
  let F : ℂ → ℂ := fun w => (f w : ℂ)
  have cF : IsCompact (tsupport f) := tf.compact
  have sF : tsupport F ⊆ tsupport f := closure_mono fun w hw => by
    simp only [F, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hw ⊢; exact hw
  have dF (w v : ℂ) : fderiv ℝ F w v = (fderiv ℝ f w v : ℝ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp w (tf.smooth.differentiable (by simp) w).hasFDerivAt
    rw [show F = Complex.ofRealCLM ∘ f from rfl, h.fderiv]; rfl
  have dg (w v : ℂ) (h : w ∈ tsupport f) : HasFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ (g' w)).restrictScalars ℝ) w :=
    (hg w h).hasFDerivAt.restrictScalars ℝ
  have eg (w v : ℂ) (h : w ∈ tsupport f) : fderiv ℝ g w v = v*g' w := by rw [(dg w v h).fderiv]; simp
  have g0 : ContinuousOn g (tsupport f) := fun w h => (hg w h).continuousAt.continuousWithinAt
  -- continuous functions on the support which vanish outside of it
  have int {h : ℂ → ℂ} (c : ContinuousOn h (tsupport f)) (z : ∀ w ∉ tsupport f, h w = 0) : Integrable h :=
    (integrableOn_iff_integrable_of_support_subset fun w hw => by by_contra c; exact hw (z w c)).1
      (c.integrableOn_compact cF)
  have F0 (w : ℂ) (h : w ∉ tsupport f) : F w = 0 := by simp [F, image_eq_zero_of_notMem_tsupport h]
  have d0 (v w : ℂ) (h : w ∉ tsupport f) : fderiv ℝ f w v = 0 := by
    have : fderiv ℝ f w = 0 := by
      by_contra c; exact h (support_fderiv_subset ℝ (Function.mem_support.2 c))
    rw [this]; rfl
  have cf : Continuous F := Complex.continuous_ofReal.comp tf.smooth.continuous
  have cd (v : ℂ) : Continuous fun w => ((fderiv ℝ f w v : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (test_line tf v).smooth.continuous
  have part (v : ℂ) : ∫ w, g w*(fderiv ℝ f w v : ℝ) = -(v*∫ w, g' w*F w) := by
    have a : Integrable fun w => fderiv ℝ g w v*F w :=
      int ((((continuousOn_const (c := v)).mul cg).congr fun w h => eg w v h).mul cf.continuousOn) fun w h => by
        rw [F0 w h, mul_zero]
    have b : Integrable fun w => g w*fderiv ℝ F w v := by
      simp only [dF]
      exact int (g0.mul (cd v).continuousOn) fun w h => by rw [d0 v w h, Complex.ofReal_zero, mul_zero]
    have c : Integrable fun w => g w*F w := int (g0.mul cf.continuousOn) fun w h => by rw [F0 w h, mul_zero]
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b c (fun w h => (dg w v (sF h)).differentiableAt)
      (fun w _ => (Complex.ofRealCLM.differentiableAt.comp w (tf.smooth.differentiable (by simp) w)))
    simp only [dF] at this
    rw [this, ← integral_const_mul]
    congr 2; funext w
    by_cases h : w ∈ tsupport f
    · rw [eg w v h, mul_assoc]
    · rw [F0 w h, mul_zero, mul_zero, mul_zero]
  have i (v : ℂ) : Integrable fun w => g w*((fderiv ℝ f w v : ℝ) : ℂ) :=
    int (g0.mul (cd v).continuousOn) fun w h => by rw [d0 v w h, Complex.ofReal_zero, mul_zero]
  have e (w : ℂ) : dbar f w*g w = 1/2*(g w*(fderiv ℝ f w 1 : ℝ))+Complex.I/2*(g w*(fderiv ℝ f w Complex.I : ℝ)) := by
    rw [dbar]; ring
  rw [integral_congr_ae (.of_forall e), integral_add ((i 1).const_mul _) ((i _).const_mul _), integral_const_mul,
    integral_const_mul, part, part]
  linear_combination -(1/2)*(∫ w, g' w*F w)*Complex.I_mul_I

lemma shift_deriv (z : ℂ) (n : ℕ) (w : ℂ) : HasDerivAt (fun w => shiftAt z w n) (1/((√n : ℝ) : ℂ)) w :=
  ((hasDerivAt_id w).div_const _).const_add z

private lemma dbar_quotient (tf : Test f) {q : ℂ → ℂ} {c : ℂ} (h : ∀ w ∈ tsupport f, q w ≠ 0)
    (d : ∀ w, HasDerivAt q c w) : ∫ w, dbar f w*(q w)⁻¹ = 0 := by
  have k : Continuous q := continuous_iff_continuousAt.2 fun w => (d w).continuousAt
  have h2 : ∀ w ∈ tsupport f, q w^2 ≠ 0 := by
    intro w hw
    exact pow_ne_zero 2 (h w hw)
  have i : ContinuousOn (fun w => (q w^2)⁻¹) (tsupport f) := ContinuousOn.inv₀ (k.pow 2).continuousOn h2
  have a : ContinuousOn (fun w => -c*(q w^2)⁻¹) (tsupport f) := continuousOn_const.mul i
  have b (w : ℂ) (hw : w ∈ tsupport f) : HasDerivAt (fun w => (q w)⁻¹) (-c*(q w^2)⁻¹) w := by
    have := (d w).fun_inv (h w hw)
    rwa [div_eq_mul_inv] at this
  exact dbar_analytic tf b a

/-- **The term without Y.** The integral of ∂̄f/z_w is zero. -/
lemma dbar_inverse (tf : Test f) {z : ℂ} {n : ℕ} (h : ∀ w ∈ tsupport f, shiftAt z w n ≠ 0) :
    ∫ w, dbar f w*(shiftAt z w n)⁻¹ = 0 :=
  dbar_quotient tf (q := fun w => shiftAt z w n) h (shift_deriv z n)

end mass
end SparseEdge.Nearby.First
