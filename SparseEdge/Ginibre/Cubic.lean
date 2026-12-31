module

public import SparseEdge.Ginibre.Fields
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # The third moment at the width one

Let Q = ζ + √u N as in `Ginibre/Fields` and y = Tr K. Integration by parts for the one field

    V = ζ K' + (1+uy) A + ϑu c K'ᵀA,       c = ζ/ζ̄,

gives a bound for E y³ (`cubic`): the traces of A cancel, and

    u² E y³ ≤ m + (um-|ζ|²) E y + E (3uy + 4u²y² + 3u²y).

The first two terms of V suffice for circular noise. For real noise the derivative of K' contributes ϑu ζ Tr AK'ᵀ,
which the third term removes. Neither a lower bound for ζ nor a bound for the mixed trace Tr K'K is needed. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise} {ϑ : ℝ} (Q : Matrix n n ℂ)

/-! ### The field K' -/

/-- The derivative of K'. -/
def dK' (Q X : Matrix n n ℂ) : Matrix n n ℂ := -(KK Qᴴ*X*(AA Q)ᴴ)-AA Q*Xᴴ*KK Qᴴ

lemma AA_conj : AA Qᴴ = (AA Q)ᴴ := by
  rw [AA_star, AA]; have := K_push one_pos Qᴴ; rw [conjTranspose_conjTranspose] at this; exact this.symm

lemma smooth_K' : Smooth (fun Q : Matrix n n ℂ => KK Qᴴ) dK' := by
  have k := (smooth_KA (n := n)).1
  have e (Q X : Matrix n n ℂ) : dK Qᴴ Xᴴ = dK' Q X := by
    rw [dK, dK', AA_conj, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  refine ⟨k.nice.comp continuous_id.matrix_conjTranspose, fun X => ?_, fun Q X => ?_⟩
  · simpa only [e, id] using (k.slope Xᴴ).comp continuous_id.matrix_conjTranspose
  · have := k.deriv Qᴴ Xᴴ
    rw [e] at this
    simpa [conjTranspose_smul] using this

/-- Multiplication by a fixed matrix and transposition keep fields smooth. -/
lemma smooth_scale (c : ℂ) {V : Matrix n n ℂ → Matrix n n ℂ} {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ}
    (h : Smooth V dV) : Smooth (fun Q => c • V Q) fun Q X => c • dV Q X :=
  h.clm (LinearMap.toContinuousLinearMap ((LinearMap.lsmul ℂ (Matrix n n ℂ) c).restrictScalars ℝ))

lemma smooth_transpose {V : Matrix n n ℂ → Matrix n n ℂ} {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ}
    (h : Smooth V dV) : Smooth (fun Q => (V Q)ᵀ) fun Q X => (dV Q X)ᵀ :=
  h.clm (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv n n ℝ ℂ).toLinearMap)

/-! ### Traces and divergences -/

lemma trace_QK' : (Qᴴ*KK Qᴴ).trace = conj (AA Q).trace := by
  change (AA Qᴴ).trace = _
  rw [AA_conj, trace_conjTranspose]; rfl

lemma trace_QA : (Qᴴ*AA Q).trace = ((Fintype.card n-kk Q 1 : ℝ):ℂ) := by
  rw [QA, trace_sub, trace_K]; simp

lemma dive_first (h : Kind N ϑ) (ζ : ℂ) : dive N (fun X => ζ • dK' Q X)
    = -(kk Q 1*(ζ*conj (AA Q).trace).re)-ϑ*(ζ*(AA Q*(KK Qᴴ)ᵀ).trace).re := by
  have e : (fun X => ζ • dK' Q X) = fun X => -((ζ • KK Qᴴ)*X*(AA Q)ᴴ)+-((ζ • AA Q)*Xᴴ*KK Qᴴ) := by
    funext X; rw [dK']; simp [sub_eq_add_neg, smul_add]
  rw [e, dive_add, dive_neg, dive_neg, dive_flip h, dive_mid, trace_smul, trace_K', Matrix.smul_mul, trace_smul,
    trace_conjTranspose, smul_eq_mul, smul_eq_mul, mul_right_comm, Complex.re_mul_ofReal]
  rw [Complex.star_def]; ring

lemma dive_A (h : Kind N ϑ) : dive N (dA Q) = kk Q 1^2-ϑ*(AA Q*(AA Q)ᵀ).trace.re := by
  have e : dA Q = fun X => KK Qᴴ*X*KK Q+-(AA Q*Xᴴ*AA Q) := by funext X; rw [dA, sub_eq_add_neg]
  rw [e, dive_add, dive_neg, dive_mid, dive_flip h, trace_K', trace_K, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

/-- The divergence of (1+uy) A. -/
lemma dive_second (h : Kind N ϑ) (f u : ℝ) : ∃ d, |d| ≤ 2*kk Q 1 ∧
    dive N (fun X => f • dA Q X+(u*(-2*(Xᴴ*(AA Q*KK Q)).trace.re)) • AA Q)
      = f*(kk Q 1^2-ϑ*(AA Q*(AA Q)ᵀ).trace.re)-u*d := by
  refine ⟨2*dive N (fun X => (Xᴴ*(AA Q*KK Q)).trace.re • AA Q), ?_, ?_⟩
  · rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((dive_pair_le h _ _).trans ?_) zero_le_two
    nlinarith [norm_AA Q, norm_AK Q, sq_nonneg (‖AA Q‖-‖AA Q*KK Q‖)]
  · simp only [mul_smul, dive_add, dive_smul, dive_A Q h]; ring

/-- The derivative of K'ᵀA. -/
def dKA (Q X : Matrix n n ℂ) : Matrix n n ℂ := (dK' Q X)ᵀ*AA Q+(KK Qᴴ)ᵀ*dA Q X

lemma smooth_KKA : Smooth (fun Q : Matrix n n ℂ => (KK Qᴴ)ᵀ*AA Q) dKA := (smooth_transpose smooth_K').mul smooth_KA.2

lemma dive_congr {F G : Matrix n n ℂ → Matrix n n ℂ} (h : ∀ p, F (unitDir N p) = G (unitDir N p)) :
    dive N F = dive N G := by
  simp only [dive, h]

lemma third_algebra (P A K S X Y : Matrix n n ℂ) (c : ℂ) (h : Xᵀ = Y) (h' : Yᵀ = X) :
    c • ((-(P*X*S)-A*Y*P)ᵀ*A+Pᵀ*(P*X*K-A*Y*A)) = (-((c • Sᵀ)*Y*(Pᵀ*A))+-((c • Pᵀ)*X*(Aᵀ*A)))
      +((c • (Pᵀ*P))*X*K+-((c • (Pᵀ*A))*Y*A)) := by
  have e : (-(P*X*S)-A*Y*P)ᵀ = -(Sᵀ*(Y*Pᵀ))-Pᵀ*(X*Aᵀ) := by
    rw [transpose_sub, transpose_neg, transpose_mul, transpose_mul, transpose_mul, transpose_mul, h, h']
  rw [e]
  simp only [Matrix.smul_mul, ← smul_neg, ← smul_add]
  congr 1
  noncomm_ring

/-- The divergence of K'ᵀA for real noise. -/
lemma dive_third (h : Kind N ϑ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    |ϑ*dive N (fun X => c • dKA Q X)| ≤ 3*kk Q 1^2+kk Q 1 := by
  have y0 := y_nonneg Q
  obtain ⟨rfl, -⟩ | ⟨rfl, h2, real⟩ := id h
  · rw [zero_mul, abs_zero]; positivity
  have uT (p : n × n × Fin N.c) : (unitDir N p)ᵀ = (unitDir N p)ᴴ := by
    simp [unitDir, conjTranspose_single, transpose_single, real]
  have uS (p : n × n × Fin N.c) : ((unitDir N p)ᴴ)ᵀ = unitDir N p := by rw [← uT, transpose_transpose]
  have e : dive N (fun X => c • dKA Q X) = dive N fun X => (-((c • ((AA Q)ᴴ)ᵀ)*Xᴴ*((KK Qᴴ)ᵀ*AA Q))
      +-((c • (KK Qᴴ)ᵀ)*X*((AA Q)ᵀ*AA Q)))+((c • ((KK Qᴴ)ᵀ*KK Qᴴ))*X*KK Q+-((c • ((KK Qᴴ)ᵀ*AA Q))*Xᴴ*AA Q)) := by
    refine dive_congr fun p => ?_
    exact third_algebra _ _ _ _ _ _ c (uT p) (uS p)
  have a := norm_AA Q
  have k := norm_KK' Q
  have a0 := norm_nonneg (AA Q)
  have k0 := norm_nonneg (KK Qᴴ)
  have ka : ‖(KK Qᴴ)ᵀ*AA Q‖ ≤ ‖KK Qᴴ‖*‖AA Q‖ := (frobenius_norm_mul _ _).trans_eq (by rw [frobenius_norm_transpose])
  have cs {V : Matrix n n ℂ} : ‖c • V‖ ≤ ‖V‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
  have cube : ‖KK Qᴴ‖*‖AA Q‖*‖AA Q‖ ≤ (kk Q 1^2+kk Q 1)/2 := by
    have : ‖KK Qᴴ‖*‖AA Q‖*‖AA Q‖ ≤ ‖KK Qᴴ‖*kk Q 1 := by rw [mul_assoc, ← sq]; gcongr
    nlinarith [mul_le_mul_of_nonneg_right k y0, sq_nonneg (‖KK Qᴴ‖-1)]
  have t1 : |((c • ((AA Q)ᴴ)ᵀ)*((KK Qᴴ)ᵀ*AA Q)ᵀ).trace.re| ≤ (kk Q 1^2+kk Q 1)/2 := by
    refine (Complex.abs_re_le_norm _).trans ((trace_flip_le _ _).trans ((mul_le_mul cs ka (norm_nonneg _)
      (norm_nonneg _)).trans ?_))
    rw [frobenius_norm_transpose, frobenius_norm_conjTranspose]; linarith
  have t4 : |((c • ((KK Qᴴ)ᵀ*AA Q))*(AA Q)ᵀ).trace.re| ≤ (kk Q 1^2+kk Q 1)/2 := by
    refine (Complex.abs_re_le_norm _).trans ((trace_flip_le _ _).trans ((mul_le_mul_of_nonneg_right (cs.trans ka)
      (norm_nonneg _)).trans cube))
  have t2 : |((c • (KK Qᴴ)ᵀ).trace*((AA Q)ᵀ*AA Q).trace).re| ≤ kk Q 1^2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, trace_smul, trace_transpose, trace_K', norm_smul, Complex.norm_real, Real.norm_of_nonneg y0, sq]
    have : ‖((AA Q)ᵀ*AA Q).trace‖ ≤ kk Q 1 := (trace_mul_le _ _).trans (by rw [frobenius_norm_transpose, ← sq]; exact a)
    exact mul_le_mul (mul_le_of_le_one_left y0 hc) this (norm_nonneg _) y0
  have t3 : |((c • ((KK Qᴴ)ᵀ*KK Qᴴ)).trace*(KK Q).trace).re| ≤ kk Q 1^2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, trace_smul, trace_K, norm_smul, Complex.norm_real, Real.norm_of_nonneg y0, sq]
    have : ‖((KK Qᴴ)ᵀ*KK Qᴴ).trace‖ ≤ kk Q 1 :=
      (trace_mul_le _ _).trans (by rw [frobenius_norm_transpose, ← sq]; exact k)
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hc).trans this) y0
  rw [one_mul, e]
  simp only [dive_add, dive_neg, dive_flip h, dive_mid, one_mul]
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-! ### The inequality -/

lemma trace_QKA : ‖(Qᴴ*((KK Qᴴ)ᵀ*AA Q)).trace‖ ≤ 2*kk Q 1 := by
  have e : AA Q*Qᴴ = 1-KK Qᴴ := by
    have := congrArg conjTranspose (QAs Q)
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, KK_star] at this
  rw [trace_mul_comm, Matrix.mul_assoc, e, Matrix.mul_sub, Matrix.mul_one, trace_sub, trace_transpose, trace_K']
  refine (norm_sub_le _ _).trans ?_
  have a : ‖((KK Qᴴ)ᵀ*KK Qᴴ).trace‖ ≤ kk Q 1 :=
    (trace_mul_le _ _).trans (by rw [frobenius_norm_transpose, ← sq]; exact norm_KK' Q)
  rw [Complex.norm_real, Real.norm_of_nonneg (y_nonneg Q)]; linarith

lemma nice_y : Nice fun Q : Matrix n n ℂ => kk Q 1 := smooth_trace.nice

/-- The field for the third moment. -/
def cubeV (ζ e : ℂ) (u : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ := ζ • KK Qᴴ+(1+u*kk Q 1) • AA Q+e • ((KK Qᴴ)ᵀ*AA Q)

/-- Its derivative. -/
def cubeD (ζ e : ℂ) (u : ℝ) (Q X : Matrix n n ℂ) : Matrix n n ℂ := ζ • dK' Q X
  +((1+u*kk Q 1) • dA Q X+(u*(-2*(Xᴴ*(AA Q*KK Q)).trace.re)) • AA Q)+e • dKA Q X

lemma smooth_cube (ζ e : ℂ) (u : ℝ) : Smooth (cubeV (n := n) ζ e u) (cubeD ζ e u) := by
  have dH (x : ℝ) : HasDerivAt (fun x => 1+u*x) u x := by
    simpa using ((hasDerivAt_id x).const_mul u).const_add 1
  have a := (smooth_trace (n := n)).post dH continuous_const
  exact ((smooth_scale ζ smooth_K').add (a.smul smooth_KA.2)).add (smooth_scale e smooth_KKA)

lemma cube_le (h : Kind N ϑ) (ζ : ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) (cz : conj ζ*c = ζ) {u : ℝ} (hu : 0 ≤ u) :
    (Qᴴ*cubeV ζ ((ϑ*u : ℝ)*c) u Q).trace.re-(conj ζ*(cubeV ζ ((ϑ*u : ℝ)*c) u Q).trace).re
      -u*dive N (cubeD ζ ((ϑ*u : ℝ)*c) u Q) ≤ Fintype.card n+(u*Fintype.card n-‖ζ‖^2)*kk Q 1
        +(3*u*kk Q 1+4*u^2*kk Q 1^2+3*u^2*kk Q 1)-u^2*kk Q 1^3 := by
  have third : dive N (fun X => ((ϑ*u : ℝ)*c) • dKA Q X) = u*(ϑ*dive N fun X => c • dKA Q X) := by
    rw [← dive_smul, ← dive_smul]
    congr 1; funext X; rw [← smul_smul, Complex.coe_smul, mul_comm ϑ u, ← smul_smul]
  obtain ⟨d, d1, d2⟩ := dive_second Q h (1+u*kk Q 1) u
  have t3 := dive_third Q h hc
  have x : |(c*(Qᴴ*((KK Qᴴ)ᵀ*AA Q)).trace).re| ≤ 2*kk Q 1 := (Complex.abs_re_le_norm _).trans ((norm_mul_le c _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (trace_QKA Q)))
  have t : |(AA Q*(AA Q)ᵀ).trace.re| ≤ kk Q 1 :=
    (Complex.abs_re_le_norm _).trans ((trace_flip_le _ _).trans (by rw [← sq]; exact norm_AA Q))
  have D : dive N (cubeD ζ ((ϑ*u : ℝ)*c) u Q) = -(kk Q 1*(ζ*conj (AA Q).trace).re)-ϑ*(ζ*(AA Q*(KK Qᴴ)ᵀ).trace).re
      +((1+u*kk Q 1)*(kk Q 1^2-ϑ*(AA Q*(AA Q)ᵀ).trace.re)-u*d)+u*(ϑ*dive N fun X => c • dKA Q X) := by
    unfold cubeD
    rw [dive_add, dive_add, dive_first Q h, d2, third]
  have L : (Qᴴ*cubeV ζ ((ϑ*u : ℝ)*c) u Q).trace.re = (ζ*conj (AA Q).trace).re+(1+u*kk Q 1)*(Fintype.card n-kk Q 1)
      +ϑ*u*(c*(Qᴴ*((KK Qᴴ)ᵀ*AA Q)).trace).re := by
    simp only [cubeV, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, trace_QK',
      trace_QA, Complex.smul_re, Complex.ofReal_re, mul_assoc ((ϑ*u : ℝ):ℂ) c, Complex.re_ofReal_mul]
  have R : (conj ζ*(cubeV ζ ((ϑ*u : ℝ)*c) u Q).trace).re = ‖ζ‖^2*kk Q 1+(1+u*kk Q 1)*(ζ*conj (AA Q).trace).re
      +ϑ*u*(ζ*(AA Q*(KK Qᴴ)ᵀ).trace).re := by
    have e : conj ζ*(cubeV ζ ((ϑ*u : ℝ)*c) u Q).trace = ((‖ζ‖^2*kk Q 1 : ℝ):ℂ)+((1+u*kk Q 1 : ℝ):ℂ)*(conj ζ*(AA Q).trace)
        +((ϑ*u : ℝ):ℂ)*((conj ζ*c)*(AA Q*(KK Qᴴ)ᵀ).trace) := by
      simp only [cubeV, trace_add, trace_smul, smul_eq_mul, trace_K', trace_mul_comm (KK Qᴴ)ᵀ, Complex.real_smul]
      push_cast
      rw [← Complex.conj_mul']; ring
    have flip : (conj ζ*(AA Q).trace).re = (ζ*conj (AA Q).trace).re := by simp
    rw [e, cz, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, flip]
  have y0 := y_nonneg Q
  obtain ⟨ϑ0, ϑ1⟩ := kind_mem h
  rw [L, R, D]
  generalize (ζ*conj (AA Q).trace).re = a, (ζ*(AA Q*(KK Qᴴ)ᵀ).trace).re = s, (AA Q*(AA Q)ᵀ).trace.re = t',
    (c*(Qᴴ*((KK Qᴴ)ᵀ*AA Q)).trace).re = x', ϑ*dive N (fun X => c • dKA Q X) = d', kk Q 1 = y at *
  have ux : ϑ*u*x' ≤ u*(2*y) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.1 x).2 hu) ϑ0).trans
      (mul_le_of_le_one_left (by positivity) ϑ1)
  have ut : ϑ*(u*(1+u*y)*t') ≤ u*(1+u*y)*y :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.1 t).2 (by positivity)) ϑ0).trans
      (mul_le_of_le_one_left (by positivity) ϑ1)
  have ud := mul_le_mul_of_nonneg_left (abs_le.1 d1).2 (sq_nonneg u)
  have u3 := mul_le_mul_of_nonneg_left (abs_le.1 t3).1 (sq_nonneg u)
  have uy : 0 ≤ u*y^2 := by positivity
  linarith

/-- **The third moment at the width one.** -/
theorem cubic (h : Kind N ϑ) (ζ : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ expect N ζ u fun Q : Matrix n n ℂ => Fintype.card n+(u*Fintype.card n-‖ζ‖^2)*kk Q 1+(3*u*kk Q 1+4*u^2*kk Q 1^2
      +3*u^2*kk Q 1)-u^2*kk Q 1^3 := by
  have hc : ‖ζ/conj ζ‖ ≤ 1 := by rw [norm_div, RCLike.norm_conj]; exact div_self_le_one _
  have cz : conj ζ*(ζ/conj ζ) = ζ := by
    rcases eq_or_ne ζ 0 with rfl | z
    · simp
    · have : conj ζ ≠ 0 := (map_ne_zero _).2 z
      field_simp
  have ny := nice_y (n := n)
  have p2 : Nice fun Q : Matrix n n ℂ => kk Q 1^2 := by simpa only [sq] using ny.mul ny
  have p3 : Nice fun Q : Matrix n n ℂ => kk Q 1^3 := by simpa only [pow_succ _ 2] using p2.mul ny
  have co (r : ℝ) {f : Matrix n n ℂ → ℝ} (hf : Nice f) : Nice fun Q => r*f Q := (nice_const r).mul hf
  have G : Nice fun Q : Matrix n n ℂ => Fintype.card n+(u*Fintype.card n-‖ζ‖^2)*kk Q 1+(3*u*kk Q 1+4*u^2*kk Q 1^2
      +3*u^2*kk Q 1)-u^2*kk Q 1^3 := by
    have := (((nice_const (Fintype.card n : ℝ)).add (co (u*Fintype.card n-‖ζ‖^2) ny)).add
      (((co (3*u) ny).add (co (4*u^2) p2)).add (co (3*u^2) ny))).add (co (u^2) p3).neg
    simpa only [← sub_eq_add_neg] using this
  exact field_bound N ζ hu (smooth_cube ζ ((ϑ*u : ℝ)*(ζ/conj ζ)) u) G fun Q => cube_le Q h ζ hc cz hu

end SparseEdge.Ginibre
