module

public import SparseEdge.Ginibre.Average

@[expose] public section


/-! # The error of the smoothed count and its field

Let g and φ be continuous with compact support, g complex and φ real. At the width one the error of the smoothed count
is

    S(Q) = ∫ φ(w) ℓ(Q_w) dw - a ∫ Re g(w) y(Q_w)² dw,       Q_w = Q - l w,  ℓ(Q) = ½ log det(Q*Q+1),      (`gap`)

a bounded function with derivative Re Tr X*W (`smooth_gap`). Let M = ∫ ḡ(w) A(Q_w) dw (`field`). If ∫ g = 0 and

    ∫ Re (g(w)(ζ-lw) conj Tr A(Q_w)) dw = -T ∫ φ(w) ℓ(Q_w) dw       for all Q                             (`Weights`),

then Re Tr Q*M - Re ζ̄ Tr M - Ta div M = T S - R with |R| ≤ (1+Ta) ∫ |g| y (`bracket`). So the integration by parts
for the field S M gives the second moment of S. -/

open MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise} {ϑ : ℝ}

/-- The assumptions on the weights g and φ. -/
structure Weights (n : Type*) [Fintype n] [DecidableEq n] (g : ℂ → ℂ) (φ : ℂ → ℝ) (ζ l : ℂ) (T : ℝ) : Prop where
  cont : Continuous g
  supp : HasCompactSupport g
  cont' : Continuous φ
  supp' : HasCompactSupport φ
  mean : ∫ w, g w = 0
  flux (Q : Matrix n n ℂ) : ∫ w, (g w*(ζ-l*w)*conj (AA (pencil Q l w)).trace).re = -(T*average φ (smoothLog 1) l Q)

/-- The error of the smoothed count at the width one. -/
def gap (g : ℂ → ℂ) (φ : ℂ → ℝ) (l : ℂ) (a : ℝ) (Q : Matrix n n ℂ) : ℝ :=
  average φ (smoothLog 1) l Q-a*average (fun w => (g w).re) (fun Q => kk Q 1^2) l Q

/-- The matrix W in the derivative Re Tr X*W of the error. -/
def slopeW (g : ℂ → ℂ) (φ : ℂ → ℝ) (l : ℂ) (a : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  average φ AA l Q+(4*a) • average (fun w => (g w).re) (fun Q => kk Q 1 • (AA Q*KK Q)) l Q

/-- The field ∫ ḡ(w) A(Q_w) dw. -/
def field (g : ℂ → ℂ) (l : ℂ) : Matrix n n ℂ → Matrix n n ℂ := average (fun w => conj (g w)) AA l

/-- Its derivative. -/
def fieldD (g : ℂ → ℂ) (l : ℂ) (Q X : Matrix n n ℂ) : Matrix n n ℂ := average (fun w => conj (g w)) (fun Q => dA Q X) l Q

/-- The real linear form X ↦ Re Tr PX. -/
def form (P : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  (Complex.reLm ∘ₗ (Matrix.traceLinearMap n ℝ ℂ) ∘ₗ LinearMap.mulLeft ℝ P)

lemma form_apply (P X : Matrix n n ℂ) : form P X = (P*X).trace.re := rfl

/-- A linear form moves under the integral of an average. -/
lemma form_average {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 (Matrix n n ℂ)] [SMulCommClass ℝ 𝕜 (Matrix n n ℂ)]
    {φ : ℂ → 𝕜}
    (cφ : Continuous φ) (sφ : HasCompactSupport φ) (l : ℂ) {F : Matrix n n ℂ → Matrix n n ℂ} (cF : Continuous F)
    (P Q : Matrix n n ℂ) : form P (average φ F l Q) = ∫ w, form P (φ w • F (pencil Q l w)) :=
  ((form P).integral_comp_comm (average_integrable cφ sφ l cF Q)).symm

lemma compact_conj {g : ℂ → ℂ} (h : HasCompactSupport g) : HasCompactSupport fun w => conj (g w) :=
  h.comp_left (g := fun x => conj x) (map_zero _)

lemma compact_re {g : ℂ → ℂ} (h : HasCompactSupport g) : HasCompactSupport fun w => (g w).re :=
  h.comp_left (g := Complex.re) Complex.zero_re

lemma nice_star {f : Matrix n n ℂ → Matrix n n ℂ} (hf : Nice f) (X : Matrix n n ℂ) : Nice fun Q => (Xᴴ*f Q).trace.re :=
  nice_re ((nice_const Xᴴ).mul hf)

/-! ### The integrand -/

/-- The integrand of the integration by parts at one point w, for the field c A with c = ḡ(w). -/
lemma point (hN : Kind N ϑ) (Q : Matrix n n ℂ) (g ζ l w : ℂ) (u : ℝ) :
    (Qᴴ*(conj g • AA (pencil Q l w))).trace.re-(conj ζ*(conj g • AA (pencil Q l w)).trace).re
      -u*dive N (fun X => conj g • dA (pencil Q l w) X)
    = (Fintype.card n*g).re-(g*(ζ-l*w)*conj (AA (pencil Q l w)).trace).re-(g.re*kk (pencil Q l w) 1
        +u*(g.re*kk (pencil Q l w) 1^2)-u*ϑ*(conj g*(AA (pencil Q l w)*(AA (pencil Q l w))ᵀ).trace).re) := by
  set P := pencil Q l w
  have q : Qᴴ = Pᴴ+conj (l*w) • 1 := by simp [P, pencil, conjTranspose_smul]
  have e : (fun X => conj g • dA P X) = fun X => (conj g • KK Pᴴ)*X*KK P+-((conj g • AA P)*Xᴴ*AA P) := by
    funext X; rw [dA]; simp [sub_eq_add_neg, smul_add]
  have d : dive N (fun X => conj g • dA P X) = g.re*kk P 1^2-ϑ*(conj g*(AA P*(AA P)ᵀ).trace).re := by
    rw [e, dive_add, dive_neg, dive_mid, dive_flip hN, trace_smul, trace_K', trace_K, Matrix.smul_mul, trace_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc, ← Complex.ofReal_mul, mul_comm _ (((_ : ℝ)):ℂ), Complex.re_ofReal_mul]
    rw [Complex.conj_re]; ring
  have t : (Qᴴ*(conj g • AA P)).trace = conj g*((Fintype.card n-kk P 1 : ℝ)+conj (l*w)*(AA P).trace) := by
    rw [Matrix.mul_smul, trace_smul, q, Matrix.add_mul, trace_add, trace_QA, Matrix.smul_mul, Matrix.one_mul, trace_smul]
    rfl
  rw [d, t, trace_smul]
  generalize (AA P).trace = τ, (AA P*(AA P)ᵀ).trace = σ, kk P 1 = y
  simp
  ring

namespace Weights
variable {g : ℂ → ℂ} {φ : ℂ → ℝ} {ζ l : ℂ} {T : ℝ} (h : Weights n g φ ζ l T)
include h

lemma field_smooth : Smooth (field (n := n) g l) (fieldD g l) :=
  smooth_average (Complex.continuous_conj.comp h.cont) (compact_conj h.supp) l smooth_KA.2

/-- The logarithmic part of the error is bounded, since it is an average of traces. -/
lemma log_nice (hT : T ≠ 0) : Nice (average φ (smoothLog 1 : Matrix n n ℂ → ℝ) l) := by
  have c : Continuous fun w => g w*(ζ-l*w) := h.cont.mul (by fun_prop)
  have s : HasCompactSupport fun w => g w*(ζ-l*w) := h.supp.mul_right
  have t : Nice fun Q : Matrix n n ℂ => conj (AA Q).trace :=
    (smooth_KA (n := n)).2.nice.clm (LinearMap.toContinuousLinearMap
      (Complex.conjLIE.toLinearEquiv.toLinearMap ∘ₗ Matrix.traceLinearMap n ℝ ℂ))
  have a := (nice_const (-T⁻¹)).mul ((nice_average c s l t).clm Complex.reCLM)
  have e : average φ (smoothLog 1 : Matrix n n ℂ → ℝ) l
      = fun Q => -T⁻¹*Complex.reCLM (average (fun w => g w*(ζ-l*w)) (fun Q => conj (AA Q).trace) l Q) := by
    funext Q
    have i := average_integrable c s l t.1 Q
    have : Complex.reCLM (average (fun w => g w*(ζ-l*w)) (fun Q => conj (AA Q).trace) l Q)
        = ∫ w, (g w*(ζ-l*w)*conj (AA (pencil Q l w)).trace).re := (Complex.reCLM.integral_comp_comm i).symm
    rw [this, h.flux]; field_simp
  rw [e]; exact a

/-- **The error is a smooth function with bounded derivative.** -/
theorem smooth_gap (hT : T ≠ 0) (a : ℝ) : Smooth (gap (n := n) g φ l a) fun Q X => (Xᴴ*slopeW g φ l a Q).trace.re := by
  have cr : Continuous fun w => (g w).re := Complex.continuous_re.comp h.cont
  have sr := compact_re h.supp
  have sq := (smooth_trace (n := n)).post (H := fun x => x^2) (H' := fun x => 2*x)
    (fun x => by simpa using hasDerivAt_pow 2 x)
    (by fun_prop)
  have two := (smooth_average cr sr l sq).clm (-a • ContinuousLinearMap.id ℝ ℝ)
  have sA (X : Matrix n n ℂ) := nice_star (smooth_KA (n := n)).2.nice X
  have one : Smooth (average φ (smoothLog 1 : Matrix n n ℂ → ℝ) l)
      fun Q X => average φ (fun Q => (Xᴴ*AA Q).trace.re) l Q :=
    ⟨h.log_nice hT, fun X => nice_average h.cont' h.supp' l (sA X),
      average_deriv h.cont' h.supp' l log_continuous sA log_deriv⟩
  refine (one.add two).congr (fun Q => ?_) fun Q X => ?_
  · simp [gap]; ring
  · have cA : Continuous (AA (n := n)) := smooth_KA.2.nice.1
    have cB : Continuous fun Q : Matrix n n ℂ => kk Q 1 • (AA Q*KK Q) :=
      nice_y.1.smul (cA.mul smooth_KA.1.nice.1)
    have p1 : average φ (fun Q => (Xᴴ*AA Q).trace.re) l Q = form Xᴴ (average φ AA l Q) := by
      rw [form_average h.cont' h.supp' l cA]; simp [average, form_apply]
    have p2 : average (fun w => (g w).re) (fun Q => 2*kk Q 1*(-2*(Xᴴ*(AA Q*KK Q)).trace.re)) l Q
        = -4*form Xᴴ (average (fun w => (g w).re) (fun Q => kk Q 1 • (AA Q*KK Q)) l Q) := by
      rw [form_average cr sr l cB, average, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp [form_apply]; ring
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [p1, p2, ← form_apply, slopeW, map_add, map_smul, smul_eq_mul]; ring

/-- **The integrand for the field M.** -/
theorem bracket (hN : Kind N ϑ) {u : ℝ} (hu : 0 ≤ u) (Q : Matrix n n ℂ) :
    ∃ R, |R| ≤ (1+u)*average (fun w => ‖g w‖) (fun Q => kk Q 1) l Q ∧
      (Qᴴ*field g l Q).trace.re-(conj ζ*(field g l Q).trace).re-u*dive N (fieldD g l Q)
        = T*average φ (smoothLog 1) l Q-u*average (fun w => (g w).re) (fun Q => kk Q 1^2) l Q-R := by
  have cg := h.cont
  have cc : Continuous fun w => conj (g w) := Complex.continuous_conj.comp cg
  have sc := compact_conj h.supp
  have cr : Continuous fun w => (g w).re := Complex.continuous_re.comp cg
  have sr := compact_re h.supp
  have cA : Continuous (AA (n := n)) := smooth_KA.2.nice.1
  have cAT : Continuous fun Q : Matrix n n ℂ => (AA Q*(AA Q)ᵀ).trace :=
    (cA.mul (continuous_id.matrix_transpose.comp cA)).matrix_trace
  have re {f : ℂ → ℂ} (i : Integrable f) : Integrable fun w => (f w).re := i.re
  -- the left side as one integral
  let L (w : ℂ) : ℝ := (Qᴴ*(conj (g w) • AA (pencil Q l w))).trace.re-(conj ζ*(conj (g w) • AA (pencil Q l w)).trace).re
      -u*dive N (fun X => conj (g w) • dA (pencil Q l w) X)
  have left : (Qᴴ*field g l Q).trace.re-(conj ζ*(field g l Q).trace).re-u*dive N (fieldD g l Q) = ∫ w, L w := by
    have f (P : Matrix n n ℂ) := form_average cc sc l cA P Q
    have fi (P : Matrix n n ℂ) : Integrable fun w => form P (conj (g w) • AA (pencil Q l w)) :=
      (form P).integrable_comp (average_integrable cc sc l cA Q)
    have di (X : Matrix n n ℂ) : Integrable fun w => form Xᴴ (conj (g w) • dA (pencil Q l w) X) :=
      (form Xᴴ).integrable_comp (average_integrable cc sc l (smooth_KA.2.slope X).1 Q)
    have d : dive N (fieldD g l Q) = ∫ w, dive N (fun X => conj (g w) • dA (pencil Q l w) X) := by
      refine Eq.trans ?_ (integral_finsetSum _ fun p _ => di (unitDir N p)).symm
      refine sum_congr rfl fun p _ => ?_
      exact form_average cc sc l (smooth_KA.2.slope (unitDir N p)).1 _ Q
    have dj : Integrable fun w => dive N (fun X => conj (g w) • dA (pencil Q l w) X) :=
      integrable_finsetSum _ fun p _ => di (unitDir N p)
    have z (X : Matrix n n ℂ) : (conj ζ*X.trace).re = form (conj ζ • 1) X := by simp [form_apply]
    change form Qᴴ (field g l Q)-_-_ = _
    have two : Integrable fun w =>
        form Qᴴ (conj (g w) • AA (pencil Q l w))-form (conj ζ • 1) (conj (g w) • AA (pencil Q l w)) :=
      (fi _).sub (fi _)
    rw [z, field, f, f, d, ← integral_const_mul, ← integral_sub (fi _) (fi _), ← integral_sub two (dj.const_mul u)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [L, z]; rfl
  -- the terms on the right side
  have i1 : Integrable fun w => (Fintype.card n*g w).re := re ((cg.integrable_of_hasCompactSupport h.supp).const_mul _)
  have i2 : Integrable fun w => (g w*(ζ-l*w)*conj (AA (pencil Q l w)).trace).re :=
    re (average_integrable (φ := fun w => g w*(ζ-l*w)) (F := fun Q : Matrix n n ℂ => conj (AA Q).trace)
      (cg.mul (by fun_prop)) h.supp.mul_right l (Complex.continuous_conj.comp cA.matrix_trace) Q)
  have i3 : Integrable fun w => (g w).re*kk (pencil Q l w) 1 := average_integrable cr sr l nice_y.1 Q
  have i4 : Integrable fun w => (g w).re*kk (pencil Q l w) 1^2 := average_integrable cr sr l (nice_y.1.pow 2) Q
  have i5 : Integrable fun w => (conj (g w)*(AA (pencil Q l w)*(AA (pencil Q l w))ᵀ).trace).re :=
    re (average_integrable cc sc l cAT Q)
  have m : ∫ w, (Fintype.card n*g w).re = 0 := by
    have : ∫ w, (Fintype.card n*g w).re = (∫ w, Fintype.card n*g w).re :=
      integral_re ((cg.integrable_of_hasCompactSupport h.supp).const_mul _)
    rw [this, integral_const_mul, h.mean]; simp
  refine ⟨(∫ w, (g w).re*kk (pencil Q l w) 1)-u*ϑ*∫ w, (conj (g w)*(AA (pencil Q l w)*(AA (pencil Q l w))ᵀ).trace).re,
    ?_, ?_⟩
  · have b : Integrable fun w => ‖g w‖*kk (pencil Q l w) 1 := average_integrable cg.norm h.supp.norm l nice_y.1 Q
    have q1 (w : ℂ) : ‖(g w).re*kk (pencil Q l w) 1‖ ≤ ‖g w‖*kk (pencil Q l w) 1 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (y_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (y_nonneg _)
    have q2 (w : ℂ) : ‖(conj (g w)*(AA (pencil Q l w)*(AA (pencil Q l w))ᵀ).trace).re‖ ≤ ‖g w‖*kk (pencil Q l w) 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left ((trace_flip_le _ _).trans (by rw [← sq]; exact norm_AA _)) (norm_nonneg _)
    have b1 := norm_integral_le_of_norm_le b (.of_forall q1)
    have b2 := norm_integral_le_of_norm_le b (.of_forall q2)
    obtain ⟨ϑ0, ϑ1⟩ := kind_mem hN
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu ϑ0), add_mul, one_mul]
    refine add_le_add b1 (mul_le_mul (mul_le_of_le_one_right hu ϑ1) b2 (abs_nonneg _) hu)
  · rw [left]
    simp only [L, point hN]
    have i6 : Integrable fun w => (g w).re*kk (pencil Q l w) 1+u*((g w).re*kk (pencil Q l w) 1^2) :=
      i3.add (i4.const_mul u)
    have i7 : Integrable fun w => (g w).re*kk (pencil Q l w) 1+u*((g w).re*kk (pencil Q l w) 1^2)
        -u*ϑ*(conj (g w)*(AA (pencil Q l w)*(AA (pencil Q l w))ᵀ).trace).re := i6.sub (i5.const_mul _)
    have i8 : Integrable fun w => (Fintype.card n*g w).re-(g w*(ζ-l*w)*conj (AA (pencil Q l w)).trace).re := i1.sub i2
    rw [integral_sub i8 i7, integral_sub i1 i2, integral_sub i6 (i5.const_mul _), integral_add i3 (i4.const_mul u),
      m, h.flux,
      integral_const_mul, integral_const_mul]
    simp only [average, smul_eq_mul]
    ring

end Weights
end SparseEdge.Ginibre
