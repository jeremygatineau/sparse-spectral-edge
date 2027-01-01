module

public import SparseEdge.Annulus.Potential
public import SparseEdge.Eigen.Kernel
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The logarithm of the determinant of a pencil

Let Q_w = Q₀ - l w and κ > 0. The smooth function L(w) = ½ log det(Q_w*Q_w+κ²) and the regularized logarithm
Λ(w) = ½ ∑ log(1+κ²/s_j(Q_w)²) satisfy log|det Q_w| = L(w) - Λ(w) where det Q_w ≠ 0 (`log_norm_det`). With
K = (Q_w*Q_w+κ²)⁻¹ and K' = (Q_wQ_w*+κ²)⁻¹ the Laplacian is Δ L = 2|l|² κ² Tr(K K') ≥ 0 (`laplacian_smoothLog`). -/

open Matrix Finset Filter Topology SparseEdge.Resolvent
open scoped ComplexOrder ComplexConjugate Laplacian Matrix.Norms.Operator
noncomputable section
namespace SparseEdge.Eigen
variable {N : Type*} [Fintype N] [DecidableEq N] {κ : ℝ}

/-- The smooth part ½ log det(Q*Q+κ²) of log|det Q|. -/
def smoothLog (κ : ℝ) (Q : Matrix N N ℂ) : ℝ := Real.log (gram κ Q).det.re/2

/-- The regularized logarithm ½ ∑ log(1+κ²/s_j²), where s_j² are the eigenvalues of Q*Q. -/
def regLog (κ : ℝ) (Q : Matrix N N ℂ) : ℝ :=
  (∑ i, Real.log (1+κ^2/(isHermitian_conjTranspose_mul_self Q).eigenvalues i))/2

/-- The trace Tr(X₁X₂) with X₁ = κ(QQ*+κ²)⁻¹ and X₂ = κ(Q*Q+κ²)⁻¹. -/
def pairTrace (κ : ℝ) (Q : Matrix N N ℂ) : ℝ := κ^2*(K κ Qᴴ*K κ Q).trace.re

/-- The pencil Q₀ - l w. -/
def pencil (Q : Matrix N N ℂ) (l w : ℂ) : Matrix N N ℂ := Q-(l*w) • 1

lemma regLog_nonneg (κ : ℝ) (Q : Matrix N N ℂ) : 0 ≤ regLog κ Q :=
  div_nonneg (sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg κ) (eigenvalues_conjTranspose_mul_self_nonneg Q i)))) zero_le_two

lemma det_pos (hκ : 0 < κ) (Q : Matrix N N ℂ) :
    (gram κ Q).det = ((gram κ Q).det.re : ℂ) ∧ 0 < (gram κ Q).det.re := by
  have e := gram_det κ Q
  have p (i : N) := eigenvalues_conjTranspose_mul_self_nonneg Q i
  rw [e, Complex.ofReal_re]
  exact ⟨rfl, prod_pos fun i _ => by have := p i; positivity⟩

/-- **The logarithm of the determinant.** -/
theorem log_norm_det (hκ : 0 < κ) {Q : Matrix N N ℂ} (h : Q.det ≠ 0) :
    Real.log ‖Q.det‖ = smoothLog κ Q-regLog κ Q := by
  have e : ∏ i, (isHermitian_conjTranspose_mul_self Q).eigenvalues i = ‖Q.det‖^2 := by
    have := (isHermitian_conjTranspose_mul_self Q).det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul'] at this
    apply Complex.ofReal_injective
    push_cast; exact this.symm
  have p (i : N) : 0 < (isHermitian_conjTranspose_mul_self Q).eigenvalues i := by
    refine (eigenvalues_conjTranspose_mul_self_nonneg Q i).lt_of_ne' fun c => ?_
    rw [prod_eq_zero (mem_univ i) c] at e
    exact h (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e.symm))
  have l := congrArg Real.log e
  rw [Real.log_pow, Real.log_prod fun i _ => (p i).ne'] at l
  rw [smoothLog, regLog, gram_det, Complex.ofReal_re, Real.log_prod fun i _ => by have := p i; positivity, ← sub_div,
    ← sum_sub_distrib]
  push_cast at l
  rw [eq_div_iff two_ne_zero, mul_comm, ← l]
  refine sum_congr rfl fun i _ => ?_
  have := p i
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp

/-- The trace of the product of the two positive matrices is nonnegative. -/
lemma pairTrace_nonneg (hκ : 0 < κ) (Q : Matrix N N ℂ) : 0 ≤ pairTrace κ Q := by
  have pos (C : Matrix N N ℂ) : 0 ≤ (K κ Qᴴ*(Cᴴ*C)).trace.re := by
    have t := ((gram_posDef hκ Qᴴ).inv.posSemidef.mul_mul_conjTranspose_same C).trace_nonneg
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact (Complex.nonneg_iff.1 t).1
  have e : K κ Q = (Q*K κ Q)ᴴ*(Q*K κ Q)+((κ^2:ℝ):ℂ) • ((K κ Q)ᴴ*K κ Q) := by
    rw [conjTranspose_mul, K_star, Matrix.mul_assoc, gram_split hκ, mul_sub, mul_one, Matrix.mul_smul, sub_add_cancel]
  refine mul_nonneg (sq_nonneg κ) ?_
  rw [e, mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  exact add_nonneg (pos _) (mul_nonneg (sq_nonneg κ) (pos _))

/-! ### Derivatives along a line -/

section
variable (Q₀ : Matrix N N ℂ) (l w v : ℂ)

lemma pencil_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => pencil Q₀ l (w+t*v)) (-(l*v) • (1 : Matrix N N ℂ)) t := by
  have a : HasDerivAt (fun t : ℝ => l*(w+t*v)) (l*v) t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add w).const_mul l
  exact ((a.smul_const (1 : Matrix N N ℂ)).const_sub Q₀).congr_deriv (neg_smul _ _).symm

lemma gram_deriv {Q : ℝ → Matrix N N ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt Q (-c • 1) t) :
    HasDerivAt (fun t => gram κ (Q t)) (-(conj c • Q t+c • (Q t)ᴴ)) t := by
  have s : HasDerivAt (fun t => (Q t)ᴴ) ((-c • (1 : Matrix N N ℂ))ᴴ) t :=
    (conjTransposeLinearEquiv N N ℝ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  refine ((s.mul h).add_const _).congr_deriv ?_
  simp [conjTranspose_smul]; abel

lemma K_deriv (hκ : 0 < κ) {Q : ℝ → Matrix N N ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt Q (-c • 1) t) :
    HasDerivAt (fun t => K κ (Q t)) (K κ (Q t)*(conj c • Q t+c • (Q t)ᴴ)*K κ (Q t)) t := by
  have g := gram_deriv (κ := κ) h
  obtain ⟨u, hu⟩ := (gram_posDef hκ (Q t)).isUnit
  have e : ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = K κ (Q t) := by rw [coe_units_inv, hu, K]
  simp only [K, nonsing_inv_eq_ringInverse] at e ⊢
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t g hu).congr_deriv ?_
  simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, e]
  noncomm_ring

omit [DecidableEq N] in
lemma entry_deriv {A : ℝ → Matrix N N ℂ} {A' : Matrix N N ℂ} {t : ℝ} (h : HasDerivAt A A' t) (i j : N) :
    HasDerivAt (fun t => A t i j) (A' i j) t :=
  (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The derivative of ½ log det along the pencil. -/
lemma smoothLog_deriv (hκ : 0 < κ) {Q : ℝ → Matrix N N ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt Q (-c • 1) t) :
    HasDerivAt (fun t => smoothLog κ (Q t)) (-(conj c*(K κ (Q t)*Q t).trace).re) t := by
  have d : HasDerivAt (fun t => (gram κ (Q t)).det)
      ((gram κ (Q t)).det*(K κ (Q t)*(-(conj c • Q t+c • (Q t)ᴴ))).trace) t :=
    RegularizedPotential.hasDerivAt_det (entry_deriv (gram_deriv h)) (gram_unit hκ (Q t))
  obtain ⟨e, p⟩ := det_pos hκ (Q t)
  have c1 : (K κ (Q t)*(Q t)ᴴ).trace = conj (K κ (Q t)*Q t).trace := by
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, K_star, trace_mul_comm]
  rw [e, mul_neg, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_neg, trace_add, trace_smul, trace_smul, c1] at d
  generalize (K κ (Q t)*Q t).trace = T at d ⊢
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  refine ((HasDerivAt.log (f := fun t => (gram κ (Q t)).det.re) re p.ne').div_const 2).congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ p.ne']
  simp

lemma trace_pair (hκ : 0 < κ) (Q : Matrix N N ℂ) :
    (K κ Q*Qᴴ*K κ Q*Q).trace = (K κ Q).trace-((κ^2:ℝ):ℂ)*(K κ Qᴴ*K κ Q).trace := by
  have p := K_push hκ Qᴴ
  have g := gram_split hκ Qᴴ
  rw [conjTranspose_conjTranspose] at p g
  rw [p, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, g, mul_sub, mul_one, Matrix.mul_smul,
    trace_sub, trace_smul, smul_eq_mul, trace_mul_comm (K κ Q)]

/-- The derivative of the trace in `smoothLog_deriv`. -/
lemma trace_deriv (hκ : 0 < κ) {Q : ℝ → Matrix N N ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt Q (-c • 1) t) :
    HasDerivAt (fun t => -(conj c*(K κ (Q t)*Q t).trace).re)
      (-(conj c^2*(K κ (Q t)*Q t*K κ (Q t)*Q t).trace).re+Complex.normSq c*pairTrace κ (Q t)) t := by
  have g := (K_deriv hκ h).mul h
  have r : HasDerivAt (fun t => (K κ (Q t)*Q t).trace) _ t :=
    (traceLinearMap N ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t g
  have r' := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (r.const_mul (conj c))).neg
  refine r'.congr_deriv ?_
  change -(conj c*(K κ (Q t)*(conj c • Q t+c • (Q t)ᴴ)*K κ (Q t)*Q t+K κ (Q t)*(-c • 1)).trace).re = _
  rw [mul_add, add_mul, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, mul_one]
  simp only [Matrix.smul_mul, trace_add, trace_smul, trace_pair hκ, smul_eq_mul, pairTrace]
  generalize (K κ (Q t)*Q t*K κ (Q t)*Q t).trace = T
  generalize (K κ (Q t)).trace = A
  generalize (K κ (Q t)ᴴ*K κ (Q t)).trace = B
  have n : conj c*c = (Complex.normSq c : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [show conj c*(conj c*T+c*(A-((κ^2:ℝ):ℂ)*B)+-c*A) = conj c^2*T-((Complex.normSq c*κ^2 : ℝ):ℂ)*B by
    push_cast; rw [← n]; ring, Complex.sub_re, Complex.re_ofReal_mul]
  ring

/-! ### The Laplacian -/

/-- The smooth part is a smooth function on the pencil. -/
lemma smoothLog_smooth (hκ : 0 < κ) : ContDiff ℝ (⊤ : ℕ∞) fun w => smoothLog κ (pencil Q₀ l w) := by
  refine ContDiff.div_const (ContDiff.log ?_ fun w => (det_pos hκ _).2.ne') _
  refine Complex.reCLM.contDiff.comp ?_
  have p (i j : N) : ContDiff ℝ (⊤ : ℕ∞) fun w => pencil Q₀ l w i j := by
    simp only [pencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have e (i j : N) : ContDiff ℝ (⊤ : ℕ∞) fun w => gram κ (pencil Q₀ l w) i j := by
    simp only [Resolvent.gram, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
    exact (ContDiff.sum fun k _ => (Complex.conjCLE.contDiff.comp (p k i)).mul (p k j)).add contDiff_const
  simp only [det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => e _ _).const_smul _

/-- **The Laplacian of the smooth part** is 2|l|² Tr(X₁X₂). -/
theorem laplacian_smoothLog (hκ : 0 < κ) :
    (Δ fun w => smoothLog κ (pencil Q₀ l w)) w = 2*Complex.normSq l*pairTrace κ (pencil Q₀ l w) := by
  have d1 (t : ℝ) : HasDerivAt (fun t : ℝ => pencil Q₀ l (w+t)) (-l • (1 : Matrix N N ℂ)) t := by
    simpa only [mul_one] using pencil_deriv Q₀ l w 1 t
  have d2 := pencil_deriv Q₀ l w Complex.I
  rw [laplacian_of_lines ((smoothLog_smooth Q₀ l hκ).contDiffAt.of_le (by simp))
    (.of_forall fun t => smoothLog_deriv hκ (d1 t)) (trace_deriv hκ (d1 0))
    (.of_forall fun t => smoothLog_deriv hκ (d2 t)) (trace_deriv hκ (d2 0))]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, map_mul, Complex.conj_I, Complex.normSq_I, mul_one]
  rw [show (conj l*-Complex.I)^2 = -(conj l^2) by rw [mul_pow, neg_sq, Complex.I_sq]; ring, neg_mul, Complex.neg_re]
  ring

end

end SparseEdge.Eigen
