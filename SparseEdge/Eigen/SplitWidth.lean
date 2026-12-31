module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SparseEdge.Eigen.Pencil
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The number of zeros as a functional of the counts

Let K_w = Q - l w be a pencil, R_w(κ) = κ² Tr(K_w*K_w+κ²)⁻¹ its regularized count (`reg`), Y_w = R_w(κ)/κ
(`pencilLevel`), Λ_κ(w) the regularized logarithm and N(f) the sum of a test function f over the zeros of det K_w.

* `regLog_sub`: Λ_κ - Λ_ε = ∫_ε^κ R(s) ds/s for a nonsingular matrix.
* `count_split`: N(f) = Re ∫ [∂̄f(w) u(w) Y_w²/π - Δf(w) Λ_κ(w)/(2π)] dw + Re ξ_κ, for every continuous function u. Here
  ξ_κ = μ_κ(f) - π⁻¹ ∫ ∂̄f u Y² dw (`splitError`) is a definition. In the application u(w) = 1/z_w.

So up to ξ_κ and Λ_ε the zeros are one fixed functional of the counts. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen

/-- The derivative ∂̄f = (∂_x f + i ∂_y f)/2. -/
def dbar (f : ℂ → ℝ) (w : ℂ) : ℂ := ((fderiv ℝ f w 1 : ℝ)+Complex.I*(fderiv ℝ f w Complex.I : ℝ))/2

variable {f : ℂ → ℝ}

lemma Test.dbar_continuous (h : Test f) : Continuous (dbar f) := by
  have c := h.smooth.continuous_fderiv (by simp)
  have e (v : ℂ) : Continuous fun w => ((fderiv ℝ f w v : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (c.clm_apply continuous_const)
  exact ((e 1).add (continuous_const.mul (e Complex.I))).div_const 2

lemma Test.dbar_zero {w : ℂ} (h : w ∉ tsupport f) : dbar f w = 0 := by
  have : fderiv ℝ f w = 0 := by
    by_contra c; exact h (support_fderiv_subset ℝ (Function.mem_support.2 c))
  simp [dbar, this]

/-- A bound for both derivatives of a test function, and a disk which contains its support. -/
lemma Test.derivatives (h : Test f) : ∃ S ρ, 0 < S ∧ 0 < ρ ∧ (∀ x, ‖dbar f x‖ ≤ S ∧ |(Δ f) x| ≤ S) ∧
    tsupport f ⊆ closedBall 0 ρ := by
  obtain ⟨S, R, S0, R0, b⟩ := h.bounded
  have c : HasCompactSupport (dbar f) := .of_support_subset_isCompact h.compact fun x hx => by
    by_contra c; exact hx (Test.dbar_zero c)
  obtain ⟨S', b'⟩ := c.exists_bound_of_continuous h.dbar_continuous
  obtain ⟨R', hR⟩ := h.compact.isBounded.subset_closedBall 0
  refine ⟨S+|S'|+1, |R'|+1, by positivity, by positivity, fun x => ⟨?_, ?_⟩,
    hR.trans (closedBall_subset_closedBall (by linarith [le_abs_self R']))⟩
  · linarith [b' x, le_abs_self S']
  · linarith [(b x).2.1, abs_nonneg S']

variable {N : Type*} [Fintype N] [DecidableEq N] {κ ε : ℝ} {l : ℂ}

/-! ### The count -/

lemma reg_continuous (hκ : 0 < κ) : Continuous (reg κ : Matrix N N ℂ → ℝ) := by
  have g : Continuous (Resolvent.gram κ : Matrix N N ℂ → _) := by unfold Resolvent.gram; fun_prop
  have k : Continuous (K κ : Matrix N N ℂ → _) := by
    have e (Q : Matrix N N ℂ) : K κ Q = (Resolvent.gram κ Q).det⁻¹ • (Resolvent.gram κ Q).adjugate := by
      unfold K; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [funext e]
    exact (g.matrix_det.inv₀ fun Q => (gram_unit hκ Q).ne_zero).smul g.matrix_adjugate
  rw [show (reg κ : Matrix N N ℂ → ℝ) = fun Q => κ^2*(K κ Q).trace.re from funext fun Q => reg_trace hκ Q]
  exact continuous_const.mul (Complex.continuous_re.comp k.matrix_trace)

/-- The count is jointly continuous in the width and the matrix. -/
lemma reg_continuousOn : ContinuousOn (fun p : ℝ × Matrix N N ℂ => reg p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have g : Continuous fun p : ℝ × Matrix N N ℂ => Resolvent.gram p.1 p.2 := by unfold Resolvent.gram; fun_prop
  have k : ContinuousOn (fun p : ℝ × Matrix N N ℂ => K p.1 p.2) (Ioi 0 ×ˢ univ) := by
    have e (p : ℝ × Matrix N N ℂ) :
        K p.1 p.2 = (Resolvent.gram p.1 p.2).det⁻¹ • (Resolvent.gram p.1 p.2).adjugate := by
      unfold K; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [funext e]
    exact (g.matrix_det.continuousOn.inv₀ fun p (hp : p ∈ Ioi (0:ℝ) ×ˢ univ) => (gram_unit hp.1 p.2).ne_zero).smul
      g.matrix_adjugate.continuousOn
  have t : Continuous fun A : Matrix N N ℂ => A.trace.re := Complex.continuous_re.comp continuous_id.matrix_trace
  refine ((continuous_fst.pow 2).continuousOn.mul (t.comp_continuousOn k)).congr fun p hp => ?_
  exact reg_trace hp.1 p.2

omit [Fintype N] in
lemma pencil_continuous (Q : Matrix N N ℂ) (l : ℂ) : Continuous (pencil Q l) := by unfold pencil; fun_prop

/-- The normalized count Y_w = R_w(κ)/κ. -/
def pencilLevel (κ : ℝ) (Q : Matrix N N ℂ) (l w : ℂ) : ℝ := reg κ (pencil Q l w)/κ

lemma pencilLevel_continuous (hκ : 0 < κ) (Q : Matrix N N ℂ) (l : ℂ) : Continuous (pencilLevel κ Q l) :=
  ((reg_continuous hκ).comp (pencil_continuous Q l)).div_const κ

lemma pencilLevel_nonneg (hκ : 0 < κ) (Q : Matrix N N ℂ) (l w : ℂ) : 0 ≤ pencilLevel κ Q l w :=
  div_nonneg (reg_nonneg hκ _) hκ.le

lemma eigen_pos_of_det {Q : Matrix N N ℂ} (h : Q.det ≠ 0) (i : N) :
    0 < (isHermitian_conjTranspose_mul_self Q).eigenvalues i := by
  refine (eigenvalues_conjTranspose_mul_self_nonneg Q i).lt_of_ne' fun c => ?_
  have e := (isHermitian_conjTranspose_mul_self Q).det_eq_prod_eigenvalues
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [c]; simp), Matrix.det_mul, Matrix.det_conjTranspose] at e
  simp [h] at e

omit [DecidableEq N] in
private lemma log_sum_deriv {x : N → ℝ} (p : ∀ i, 0 < x i) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (fun s : ℝ => (∑ i, Real.log (1+s^2/x i))/2) ((∑ i, s^2/(x i+s^2))/s) s := by
  have one (i : N) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun s : ℝ => Real.log (1+s^2/x i)) (2*(s^2/(x i+s^2)/s)) s := by
    have := p i
    have q : HasDerivAt (fun s : ℝ => 1+s^2/x i) (2*s/x i) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const (x i)).const_add 1
    refine (q.log (by positivity)).congr_deriv ?_
    field_simp
  refine ((HasDerivAt.fun_sum one).div_const 2).congr_deriv ?_
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero, Finset.sum_div]

omit [DecidableEq N] in
private lemma log_sum_integral {x : N → ℝ} (p : ∀ i, 0 < x i) (hε : 0 < ε) (hκ : ε ≤ κ) :
    ∫ s in ε..κ, (∑ i, s^2/(x i+s^2))/s = (∑ i, Real.log (1+κ^2/x i))/2-(∑ i, Real.log (1+ε^2/x i))/2 := by
  have pos (s : ℝ) (hs : s ∈ uIcc ε κ) : 0 < s := by rw [uIcc_of_le hκ] at hs; exact hε.trans_le hs.1
  have ne (i : N) (s : ℝ) : x i+s^2 ≠ 0 := by have := p i; positivity
  have c1 (i : N) : Continuous fun s : ℝ => s^2/(x i+s^2) :=
    (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2)) (ne i)
  have c : ContinuousOn (fun s : ℝ => (∑ i, s^2/(x i+s^2))/s) (uIcc ε κ) :=
    (continuous_finsetSum _ fun i _ => c1 i).continuousOn.div continuousOn_id fun s hs => (pos s hs).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => (∑ i, Real.log (1+s^2/x i))/2)
    (fun s hs => log_sum_deriv p (pos s hs)) c.intervalIntegrable

/-- **The regularized logarithm as an integral over widths**: Λ_κ - Λ_ε = ∫_ε^κ R(s) ds/s. -/
theorem regLog_sub {Q : Matrix N N ℂ} (h : Q.det ≠ 0) (hε : 0 < ε) (hκ : ε ≤ κ) :
    regLog κ Q-regLog ε Q = ∫ s in ε..κ, reg s Q/s := by
  refine (log_sum_integral (eigen_pos_of_det h) hε hκ).symm.trans (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le hκ] at hs
  exact congrArg (·/s) (reg_eigen (hε.trans_le hs.1) Q).symm

/-! ### The split -/

/-- The error ξ_κ = μ_κ(f) - π⁻¹ ∫ ∂̄f(w) u(w) Y_w² dw. -/
def splitError (κ : ℝ) (Q : Matrix N N ℂ) (l : ℂ) (u : ℂ → ℂ) (f : ℂ → ℝ) : ℂ :=
  ((∫ w, f w ∂pencilMass κ Q l : ℝ) : ℂ)-(π:ℂ)⁻¹*∫ w, dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)

/-- **The split of the number of zeros** into a functional of singular values and the error ξ_κ. The factor u is
measurable, and bounded on the support of f. -/
theorem count_split (tf : Test f) (hκ : 0 < κ) (hl : l ≠ 0) (Q : Matrix N N ℂ) {u : ℂ → ℂ} (mu : Measurable u)
    {C : ℝ} (hC : ∀ w ∈ tsupport f, ‖u w‖ ≤ C) :
    Integrable (fun w => dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)) ∧
    ((pencilZeros Q l).map f).sum = (∫ w, ((dbar f w*u w/π).re*pencilLevel κ Q l w^2-
      (Δ f) w/(2*π)*pencilPot κ Q l w))+(splitError κ Q l u f).re := by
  have cY := (pencilLevel_continuous hκ Q l).pow 2
  have iY : Integrable fun w => dbar f w*((pencilLevel κ Q l w^2 : ℝ) : ℂ) :=
    (tf.dbar_continuous.mul (Complex.continuous_ofReal.comp cY)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact tf.compact fun x hx => by
        by_contra c; exact hx (by simp [Test.dbar_zero c]))
  have i1 : Integrable fun w => dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ) := by
    refine (iY.norm.mul_const |C|).mono' ((tf.dbar_continuous.measurable.mul mu).mul
      (Complex.measurable_ofReal.comp cY.measurable)).aestronglyMeasurable (.of_forall fun w => ?_)
    by_cases hw : w ∈ tsupport f
    · rw [norm_mul, norm_mul, norm_mul, mul_right_comm]
      gcongr
      exact (hC w hw).trans (le_abs_self C)
    · simp [Test.dbar_zero hw]
  refine ⟨i1, ?_⟩
  have g := girko_pencil hκ hl Q
  have i2 : Integrable fun w => pencilPot κ Q l w*(Δ f) w :=
    g.integrable.integrable_smul_right_of_hasCompactSupport tf.laplacian_continuous tf.laplacian_compact
  have e : (fun w => (dbar f w*u w/π).re*pencilLevel κ Q l w^2-(Δ f) w/(2*π)*pencilPot κ Q l w) = fun w =>
      π⁻¹*(dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)).re-(2*π)⁻¹*(pencilPot κ Q l w*(Δ f) w) := by
    funext w
    rw [Complex.re_mul_ofReal, Complex.div_ofReal_re]; field_simp
  have i1' : Integrable fun w => π⁻¹*(dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)).re := i1.re.const_mul _
  rw [e, integral_sub i1' (i2.const_mul _), integral_const_mul, integral_const_mul, g.green f tf, splitError,
    Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have r : (∫ w, dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)).re =
      ∫ w, (dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)).re := (integral_re i1).symm
  rw [r]; ring

end SparseEdge.Eigen
