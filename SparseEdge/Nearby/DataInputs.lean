module

public import SparseEdge.Nearby.DataLaw

@[expose] public section


/-! # The inputs from the first moment of the regularized count

`Inputs` collects what the proof of `nearby_data` uses about the smoothed zeros of the pencil K_w. These are
the estimates for the thinned matrix and the two widths κ = 1 and
κ = T: a weight W that tends to one, the uniform integrability of W Y_w² with Y_w = R_w(κ)/κ, and the formula

  E W μ_κ(f) = (v̄/π) ∫ ∂̄f(w) E W Y_w² dw + o(1).

They are hypotheses here. The one-shift estimate shows that Y_w is close to zero for κ = 1 and to one for
κ = T. The consequence that the smoothed zeros leave every disk is in `DataMass`; it uses ∫ ∂̄f = 0
(`integral_dbar`). -/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate Real ContDiff
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing Resolvent Eigen

/-- The two widths: κ = 1 and κ = T. -/
inductive Width : (ℕ → ℝ) → Prop
  | one : Width fun _ => 1
  | time : Width time

lemma Width.pos {κ : ℕ → ℝ} (h : Width κ) (n : ℕ) : 0 < κ n := by
  cases h; exacts [one_pos, time_pos n]

/-- The normalized count Y_w = R_w(κ)/κ of the scaled thinned matrix. -/
def level (d : ℝ) (v : ℂ) (κ : ℕ → ℝ) (w : ℂ) (n : ℕ) (A : Sample n) : ℝ := reg (κ n) (nearby d v w n A)/κ n

/-- The derivative ∂̄f = (∂_x f + i ∂_y f)/2. -/
def dbar (f : ℂ → ℝ) (w : ℂ) : ℂ := ((fderiv ℝ f w 1 : ℝ)+Complex.I*(fderiv ℝ f w Complex.I : ℝ))/2

/-- **The inputs of the data of the thinned graph** at the direction v on the disk of radius ρ, with the
weight W. They are the estimates for the thinned matrix at the closing
scales. -/
structure Inputs (d : ℝ) (v : ℕ → ℂ) (ρ : ℝ) (W : ∀ n, Sample n → ℝ) : Prop where
  /-- The weight is nonnegative. -/
  nonneg : ∀ n A, 0 ≤ W n A
  /-- The weight is at most one. -/
  le_one : ∀ n A, W n A ≤ 1
  /-- The weight tends to one in probability. For values in [0,1] this is E W → 1. -/
  mass : Tendsto (fun n => ∫ A, W n A ∂tiltedLaw d time n) atTop (𝓝 1)
  /-- The tail bound: W Y_w² is uniformly integrable, uniformly for w in the disk. -/
  tail : ∀ κ, Width κ → ∀ ε > 0, ∃ y : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
    ∫ A, W n A*{A | y < level d (v n) κ w n A}.indicator (fun A => level d (v n) κ w n A^2) A ∂tiltedLaw d time n ≤ ε
  /-- The first moment of the smoothed zeros (formula (6.6)), for nonnegative test functions on the disk. -/
  mean : ∀ κ, Width κ → ∀ f : ℂ → ℝ, Test f → 0 ≤ f → tsupport f ⊆ closedBall 0 ρ → Tendsto (fun n =>
    ((∫ A, W n A*(∫ w, f w ∂pencilMass (κ n) (nearby d (v n) 0 n A) (slopeOf n)) ∂tiltedLaw d time n : ℝ) : ℂ)-
      conj (v n)/π*∫ w, dbar f w*(∫ A, W n A*level d (v n) κ w n A^2 ∂tiltedLaw d time n : ℝ)) atTop (𝓝 0)

/-! ### The derivative of a test function -/

lemma dbar_continuous {f : ℂ → ℝ} (h : Test f) : Continuous (dbar f) := by
  have c := h.smooth.continuous_fderiv (by simp)
  have e (v : ℂ) : Continuous fun w => ((fderiv ℝ f w v : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (c.clm_apply continuous_const)
  exact ((e 1).add (continuous_const.mul (e Complex.I))).div_const 2

lemma dbar_support {f : ℂ → ℝ} {w : ℂ} (h : w ∉ tsupport f) : dbar f w = 0 := by
  have : fderiv ℝ f w = 0 := by
    by_contra c; exact h (support_fderiv_subset ℝ (Function.mem_support.2 c))
  simp [dbar, this]

lemma line_integrable {f : ℂ → ℝ} (h : Test f) (v : ℂ) : Integrable fun w => fderiv ℝ f w v :=
  ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (h.compact.fderiv_apply ℝ v)

/-- A directional derivative of a test function has integral zero. -/
lemma line_integral {f : ℂ → ℝ} (h : Test f) (v : ℂ) : ∫ w, fderiv ℝ f w v = 0 := by
  have z (w : ℂ) : fderiv ℝ (fun _ : ℂ => (1:ℝ)) w v = 0 := by rw [fderiv_const_apply]; rfl
  have a : Integrable fun w => fderiv ℝ (fun _ : ℂ => (1:ℝ)) w v*f w := by
      simp only [z, zero_mul]; exact integrable_zero _ _ _
  have b : Integrable fun w => (1:ℝ)*fderiv ℝ f w v := by simp only [one_mul]; exact line_integrable h v
  have c : Integrable fun w => (1:ℝ)*f w := by
    simp only [one_mul]; exact h.smooth.continuous.integrable_of_hasCompactSupport h.compact
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) a b c (fun x _ => differentiableAt_const _)
    (fun x _ => h.smooth.differentiable (by simp) x)
  simpa only [z, one_mul, zero_mul, integral_zero, neg_zero] using this

/-- The derivative ∂̄f of a test function has integral zero. -/
lemma integral_dbar {f : ℂ → ℝ} (h : Test f) : ∫ w, dbar f w = 0 := by
  have part (g : ℂ → ℝ) (hg : Integrable g) (z : ∫ w, g w = 0) (c : ℂ) :
      Integrable (fun w => c*(g w : ℂ)) ∧ ∫ w, c*(g w : ℂ) = 0 := by
    refine ⟨hg.ofReal.const_mul c, ?_⟩
    rw [integral_const_mul, integral_complex_ofReal, z, Complex.ofReal_zero, mul_zero]
  obtain ⟨i1, z1⟩ := part (fun w => fderiv ℝ f w 1) (line_integrable h 1) (line_integral h 1) (1/2)
  obtain ⟨i2, z2⟩ := part (fun w => fderiv ℝ f w Complex.I) (line_integrable h _) (line_integral h _) (Complex.I/2)
  have e (w : ℂ) : dbar f w = 1/2*((fderiv ℝ f w 1 : ℝ) : ℂ)+Complex.I/2*((fderiv ℝ f w Complex.I : ℝ) : ℂ) := by
    unfold dbar; ring
  rw [integral_congr_ae (.of_forall e), integral_add i1 i2, z1, z2, add_zero]

/-! ### The count at one shift -/

lemma level_nonneg {d : ℝ} {v : ℂ} {κ : ℕ → ℝ} (hκ : Width κ) (w : ℂ) (n : ℕ) (A : Sample n) : 0 ≤ level d v κ w n A :=
  div_nonneg (reg_nonneg (hκ.pos n) _) (hκ.pos n).le

/-- The counts at the widths one and T of a matrix with a small inverse. -/
lemma level_bounds {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℂ} (h : Δ.det ≠ 0) {T : ℝ} (hT : 0 < T) :
    reg 1 Δ ≤ ‖(T:ℂ) • Δ⁻¹‖^2/T^2 ∧ reg T Δ ≤ ‖(T:ℂ) • Δ⁻¹‖^2 ∧
      ‖(T:ℂ) • Δ⁻¹‖^2-‖(T:ℂ) • Δ⁻¹*((T:ℂ) • Δ⁻¹)ᴴ‖^2 ≤ reg T Δ := by
  have p := eigen_pos h
  have e : ‖(T:ℂ) • Δ⁻¹‖^2 = T^2*∑ i, ((isHermitian_conjTranspose_mul_self Δ).eigenvalues i)⁻¹ := by
    rw [norm_smul, mul_pow, inv_norm h, Complex.norm_real, Real.norm_of_nonneg hT.le]
  have e' : ‖(T:ℂ) • Δ⁻¹*((T:ℂ) • Δ⁻¹)ᴴ‖^2 = T^4*∑ i, ((isHermitian_conjTranspose_mul_self Δ).eigenvalues i)⁻¹^2 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, norm_smul, mul_pow, inv_gram h, norm_mul,
      norm_star, Complex.norm_real, Real.norm_of_nonneg hT.le]
    ring
  rw [e, e', reg_eigen one_pos, reg_eigen hT]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (by positivity)]
    refine Finset.sum_le_sum fun i _ => ?_
    have := p i
    rw [one_pow, ← one_div]
    exact one_div_le_one_div_of_le this (by linarith)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := p i
    rw [← div_eq_mul_inv]; gcongr; linarith [sq_nonneg T]
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := p i
    generalize (isHermitian_conjTranspose_mul_self Δ).eigenvalues i = x at this
    rw [le_div_iff₀ (by positivity)]
    have : (T^2*x⁻¹-T^4*x⁻¹^2)*(x+T^2) = T^2-T^6*x⁻¹^2 := by field_simp; ring
    rw [this]; have := sq_nonneg (T^3*x⁻¹); nlinarith

end SparseEdge.Nearby
