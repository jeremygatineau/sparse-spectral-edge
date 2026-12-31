module

public import SparseEdge.Process.Parts
public import SparseEdge.Resolvent.Frobenius
public import SparseEdge.Tools.Size
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # The loop equation of the Gaussian lists

Let Q = L+√u G of size m, K = (Q*Q+1)⁻¹ and A = QK. Integration by parts for the one field

    V = e^{-λ Tr K} ((1+u Tr K) A + L K + uϑ AK - u(1+ϑ)λ AK²)

gives `loop_equation`: an exact identity E loop(Tr K, Tr K², …) = 0 between the power sums of the eigenvalues of K. The
fields K, AK, AK² are chosen such that all traces Tr AKʲ cancel. The parameters of the list enter only through a = m/u²,
q = (um-L²)/u² and v = 1/u. The width of K is one. Other widths are obtained by scaling Q. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Function
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n] {ϑ : ℝ} {N : Noise} (Q : Matrix n n ℂ)

/-! ### The resolvent -/

/-- K = (Q*Q+1)⁻¹. -/
abbrev KK (Q : Matrix n n ℂ) : Matrix n n ℂ := Resolvent.K 1 Q
/-- A = QK. -/
def AA (Q : Matrix n n ℂ) : Matrix n n ℂ := Q*KK Q
/-- The power sums Tr Kʲ. -/
def kk (Q : Matrix n n ℂ) (j : ℕ) : ℝ := (KK Q^j).trace.re

lemma KK_star : (KK Q)ᴴ = KK Q := Resolvent.K_star 1 Q
lemma AA_star : (AA Q)ᴴ = KK Q*Qᴴ := by rw [AA, conjTranspose_mul, KK_star]
lemma QA : Qᴴ*AA Q = 1-KK Q := by simpa [AA] using Resolvent.gram_split one_pos Q
lemma QAs : Q*(AA Q)ᴴ = 1-KK Qᴴ := by
  have push := Resolvent.K_push one_pos Qᴴ
  have ward := Resolvent.gram_split one_pos Qᴴ
  rw [conjTranspose_conjTranspose] at push ward
  rw [AA_star, push]; simpa using ward

lemma kk_trace (j : ℕ) : (KK Q^j).trace = (kk Q j : ℂ) := by
  rw [kk, Resolvent.K_trace_pow one_pos, Complex.ofReal_re]

lemma star_re (P : Matrix n n ℂ) : Pᴴ.trace.re = P.trace.re := by rw [trace_conjTranspose]; exact Complex.conj_re _

/-- Tr Q*AKʲ is a difference of two power sums. -/
lemma left_trace (j : ℕ) : (Qᴴ*(AA Q*KK Q^j)).trace.re = kk Q j-kk Q (j+1) := by
  rw [← Matrix.mul_assoc, QA, sub_mul, one_mul, ← pow_succ', trace_sub, Complex.sub_re, kk, kk]

/-- So is Tr AKⁱ(AKʲ)*. -/
lemma cross_trace (i j : ℕ) : (AA Q*KK Q^i*(AA Q*KK Q^j)ᴴ).trace.re = kk Q (i+j+1)-kk Q (i+j+2) := by
  have : KK Q^j*(AA Q)ᴴ*(AA Q*KK Q^i) = KK Q^(i+j+1)-KK Q^(i+j+2) := by
    calc _ = KK Q^j*(KK Q*(Qᴴ*AA Q))*KK Q^i := by rw [AA_star]; simp only [Matrix.mul_assoc]
      _ = KK Q^j*KK Q*KK Q^i-KK Q^j*KK Q*KK Q*KK Q^i := by rw [QA]; noncomm_ring
      _ = _ := by simp only [← pow_succ, ← pow_add]; congr 2 <;> omega
  rw [conjTranspose_mul, conjTranspose_pow, KK_star, trace_mul_comm, this, trace_sub, Complex.sub_re, kk, kk]

/-! ### K and A are bounded fields with bounded derivative -/

/-- The derivative of K. -/
def dK (Q X : Matrix n n ℂ) : Matrix n n ℂ := -(KK Q*Xᴴ*AA Q)-(AA Q)ᴴ*X*KK Q
/-- The derivative of A. -/
def dA (Q X : Matrix n n ℂ) : Matrix n n ℂ := KK Qᴴ*X*KK Q-AA Q*Xᴴ*AA Q

lemma line_deriv (Q X : Matrix n n ℂ) : HasDerivAt (fun x : ℝ => Q+x • X) X 0 :=
  (((hasDerivAt_id (0:ℝ)).smul_const X).const_add Q).congr_deriv (one_smul _ _)

lemma KK_inverse : (KK : Matrix n n ℂ → Matrix n n ℂ) = fun Q => Ring.inverse (Resolvent.gram 1 Q) :=
  funext fun _ => nonsing_inv_eq_ringInverse _

lemma KK_continuous : Continuous (KK : Matrix n n ℂ → Matrix n n ℂ) := by
  have g : Continuous (Resolvent.gram 1 : Matrix n n ℂ → Matrix n n ℂ) := by unfold Resolvent.gram; fun_prop
  refine continuous_iff_continuousAt.2 fun Q => ?_
  obtain ⟨x, hx⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (Resolvent.gram_unit one_pos Q)
  rw [KK_inverse]
  exact (hx ▸ NormedRing.inverse_continuousAt x : ContinuousAt Ring.inverse (Resolvent.gram 1 Q)).comp g.continuousAt

lemma KK_deriv (Q X : Matrix n n ℂ) : HasDerivAt (fun s : ℝ => KK (Q+s • X)) (dK Q X) 0 := by
  have g : HasDerivAt (fun s : ℝ => Resolvent.gram 1 (Q+s • X)) (Xᴴ*Q+Qᴴ*X) 0 := by
    have e (s : ℝ) : Resolvent.gram 1 (Q+s • X) = (Qᴴ+s • Xᴴ)*(Q+s • X)+1 := by
      simp [Resolvent.gram, conjTranspose_smul]
    simp only [e]
    exact (((line_deriv Qᴴ Xᴴ).fun_mul (line_deriv Q X)).add_const 1).congr_deriv (by simp)
  obtain ⟨x, hx⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (Resolvent.gram_unit one_pos Q)
  have inv : ((x⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = KK Q := by
    rw [KK, Resolvent.K, ← hx, Matrix.coe_units_inv]
  rw [KK_inverse]
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) x).comp_hasDerivAt_of_eq (0:ℝ) g (by simp [hx])).congr_deriv ?_
  simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, inv]
  rw [dK, AA_star, AA]; noncomm_ring

/-- ‖K‖²+‖A‖² = Tr K, which is at most the size. -/
lemma norm_sum (Q : Matrix n n ℂ) : ‖KK Q‖^2+‖AA Q‖^2 ≤ Fintype.card n := by
  have cross := cross_trace Q 0 0
  have le : kk Q 1 ≤ Fintype.card n := by
    have := Resolvent.reg_trace one_pos Q
    rw [kk, pow_one]; linarith [Resolvent.reg_le_card one_pos Q]
  rw [trace_mul_comm] at cross
  simp only [pow_zero, mul_one, zero_add] at cross
  rw [Resolvent.trace_frobenius, Resolvent.trace_frobenius, cross, KK_star, ← pow_two]
  change kk Q 2+_ ≤ _; linarith

lemma smooth_KA : Smooth (KK (n := n)) dK ∧ Smooth (AA (n := n)) dA := by
  have k : Nice (KK (n := n)) := ⟨KK_continuous, √(Fintype.card n), fun Q =>
    Real.le_sqrt_of_sq_le (by linarith [norm_sum Q, sq_nonneg ‖AA Q‖])⟩
  have a : Nice (AA (n := n)) := ⟨continuous_id.mul KK_continuous, √(Fintype.card n), fun Q =>
    Real.le_sqrt_of_sq_le (by linarith [norm_sum Q, sq_nonneg ‖KK Q‖])⟩
  have a' : Nice fun Q : Matrix n n ℂ => (AA Q)ᴴ :=
    ⟨a.1.matrix_conjTranspose, a.2.imp fun _ h Q => by rw [frobenius_norm_conjTranspose]; exact h Q⟩
  have k' : Nice fun Q : Matrix n n ℂ => KK Qᴴ := k.comp continuous_id.matrix_conjTranspose
  refine ⟨⟨k, fun X => ?_, KK_deriv⟩, a, fun X => ?_, fun Q X => ?_⟩
  · simp only [dK, sub_eq_add_neg]
    exact ((k.mul (nice_const Xᴴ)).mul a).neg.add ((a'.mul (nice_const X)).mul k).neg
  · simp only [dA, sub_eq_add_neg]
    exact ((k'.mul (nice_const X)).mul k).add ((a.mul (nice_const Xᴴ)).mul a).neg
  · refine ((line_deriv Q X).fun_mul (KK_deriv Q X)).congr_deriv ?_
    have right : KK Qᴴ = 1-Q*(AA Q)ᴴ := by rw [QAs, sub_sub_cancel]
    rw [zero_smul, add_zero, dA, dK, right, AA]; noncomm_ring

/-- The derivative of Tr K. -/
lemma smooth_trace : Smooth (fun Q : Matrix n n ℂ => kk Q 1) fun Q X => -2*(Xᴴ*(AA Q*KK Q)).trace.re := by
  let tr : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ Matrix.traceLinearMap n ℝ ℂ)
  have e (Q X : Matrix n n ℂ) : tr (dK Q X) = -2*(Xᴴ*(AA Q*KK Q)).trace.re := by
    have a : (KK Q*Xᴴ*AA Q).trace.re = (Xᴴ*(AA Q*KK Q)).trace.re := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have b : ((AA Q)ᴴ*X*KK Q).trace.re = (KK Q*Xᴴ*AA Q).trace.re := by
      rw [← star_re (KK Q*Xᴴ*AA Q)]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, KK_star, Matrix.mul_assoc]
    change (dK Q X).trace.re = _
    rw [dK, trace_sub, trace_neg, Complex.sub_re, Complex.neg_re, b, a]; ring
  exact (smooth_KA.1.clm tr).congr (fun Q => by rw [kk, pow_one]; rfl) e

/-! ### Divergences -/

lemma Fits.mul {P R : Matrix n n ℂ} (hP : Fits ϑ P) (hR : Fits ϑ R) : Fits ϑ (P*R) := fun t => by
  rw [conjTranspose_mul, transpose_mul, hP t, hR t]

section divergence
variable {Q} (h : Kind N ϑ) (hQ : Fits ϑ Q)
include hQ

lemma fits_KK (j : ℕ) : Fits ϑ (KK Q^j) := fun t => by
  have : (Resolvent.gram 1 Q)ᵀ = Resolvent.gram 1 Q := by
    simp [Resolvent.gram, hQ t]
  rw [conjTranspose_pow, KK_star, transpose_pow, KK, Resolvent.K, transpose_nonsing_inv, this]

lemma fits_AA (j : ℕ) : Fits ϑ (AA Q*KK Q^j) := by
  simpa only [AA, KK, pow_one] using (hQ.mul (fits_KK hQ 1)).mul (fits_KK hQ j)

include h

lemma dive_dK : dive N (dK Q) = -(ϑ*(AA Q*KK Q).trace.re)-(AA Q).trace.re*kk Q 1 := by
  have e : dK Q = fun X => -(KK Q*Xᴴ*AA Q)+-((AA Q)ᴴ*X*KK Q) := by funext X; rw [dK, sub_eq_add_neg]
  have f := fits_AA hQ 0
  have k := kk_trace Q 1
  rw [pow_zero, mul_one] at f
  rw [pow_one] at k
  rw [e, dive_add, dive_neg, dive_neg, dive_star h _ f, dive_mid, k, mul_comm (trace _), Complex.re_ofReal_mul, star_re,
    ← star_re (_*_)]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, KK_star]; ring

lemma dive_dA (j : ℕ) : dive N (fun X => dA Q X*KK Q^j) = kk Q 1*kk Q (j+1)-ϑ*(kk Q (j+1)-kk Q (j+2)) := by
  have e : (fun X => dA Q X*KK Q^j) = fun X => KK Qᴴ*X*KK Q^(j+1)+-(AA Q*Xᴴ*(AA Q*KK Q^j)) := by
    funext X; rw [dA, pow_succ']; noncomm_ring
  have c := cross_trace Q 0 j
  have k := kk_trace Q 1
  rw [pow_zero, mul_one, zero_add] at c
  rw [pow_one, ← Resolvent.trace_K_star one_pos] at k
  rw [e, dive_add, dive_neg, dive_mid, dive_star h _ (fits_AA hQ j), c, kk_trace, k, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

lemma dive_AdK (i j : ℕ) : dive N (fun X => AA Q*KK Q^i*dK Q X*KK Q^j)
    = -(ϑ*(kk Q (i+j+2)-kk Q (i+j+3)))-(kk Q (i+1)-kk Q (i+2))*kk Q (j+1) := by
  have e : (fun X => AA Q*KK Q^i*dK Q X*KK Q^j) = fun X => -(AA Q*KK Q^(i+1)*Xᴴ*(AA Q*KK Q^j))
      +-(AA Q*KK Q^i*(AA Q)ᴴ*X*KK Q^(j+1)) := by
    funext X; rw [dK, pow_succ, pow_succ' _ j]; noncomm_ring
  have c := cross_trace Q (i+1) j
  have c' := cross_trace Q i 0
  rw [pow_zero, mul_one, add_zero] at c'
  rw [e, dive_add, dive_neg, dive_neg, dive_star h _ (fits_AA hQ j), dive_mid, c, kk_trace,
    mul_comm (trace _), Complex.re_ofReal_mul, c', show i+1+j+1 = i+j+2 by omega, show i+1+j+2 = i+j+3 by omega]
  ring

/-- The divergence of a field times a function of Tr K, where f' is the derivative of f. -/
lemma dive_weight (f f' : ℝ) (M : Matrix n n ℂ) (dM : Matrix n n ℂ → Matrix n n ℂ) :
    dive N (fun X => f • dM X+(f'*(-2*(Xᴴ*(AA Q*KK Q)).trace.re)) • M)
      = f*dive N dM-(1+ϑ)*f'*(M*(AA Q*KK Q)ᴴ).trace.re := by
  have w := fits_AA hQ 1
  rw [pow_one] at w
  simp only [mul_smul, dive_add, dive_smul, dive_rank h _ w]
  ring

end divergence

/-! ### The identity -/

/-- The polynomial of the loop equation in the power sums k_j = Tr Kʲ. -/
def loopPoly (ϑ a q v l : ℝ) (k : ℕ → ℝ) : ℝ :=
  let S j := k j-k (j+1)
  a+q*k 1-k 1*(k 1+v)^2+2*ϑ*(k 1+v)*S 1-ϑ*k 1*k 2+(1+3*ϑ)*S 2
    -(1+ϑ)*l*(2*(k 1+v)*S 2+4*ϑ*S 3+S 1*k 2-k 1*k 3)+(1+ϑ)^2*l^2*S 4

/-- The integrand of the loop equation. -/
def loop (ϑ a q v l : ℝ) (k : ℕ → ℝ) : ℝ := Real.exp (-l*k 1)*loopPoly ϑ a q v l k

/-- A bound for the polynomial when 0 ≤ k_j ≤ k_1 for all j and k_j ≤ k_1² for j ≥ 2. -/
lemma loopPoly_bound (h : Kind N ϑ) (a q v : ℝ) {l : ℝ} (hl : 0 < l) {k : ℕ → ℝ} (nn : ∀ j, 0 ≤ k (j+1))
    (le : ∀ j, k (j+1) ≤ k 1) (sq : ∀ j, k (j+2) ≤ k 1*k 1) : |loopPoly ϑ a q v l k| ≤ |a|+|q| * k 1
      +k 1*(k 1+|v|)^2+2*((k 1+|v|)*k 1)+k 1*k 1+4*k 1+l*(4*((k 1+|v|)*k 1)+12*(k 1*k 1))+4*l^2*(k 1*k 1) := by
  have S (i j) : |k (i+1)-k (j+1)| ≤ k 1 := abs_sub_le_of_nonneg_of_le (nn i) (le i) (nn j) (le j)
  have S' (i j) : |k (i+2)-k (j+2)| ≤ k 1*k 1 := abs_sub_le_of_nonneg_of_le (nn _) (sq i) (nn _) (sq j)
  have s1 := S 0 1; have s2 := S 1 2; have s3 := S' 1 2; have s4 := S' 2 3
  have x0 := nn 0; have p2 := nn 1; have p3 := nn 2; have m2 := le 1; have m3 := le 2
  simp only [loopPoly, Nat.reduceAdd, zero_add] at *
  have xv : |k 1+v| ≤ k 1+|v| := (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg x0])
  generalize k 1 = x, k 2 = y2, k 3 = y3, k 4 = y4, k 5 = y5 at *
  have t0 : |q*x| ≤ |q| * x := by rw [abs_mul, abs_of_nonneg x0]
  have t1 : |x*(x+v)^2| ≤ x*(x+|v|)^2 := by rw [abs_mul, abs_pow, abs_of_nonneg x0]; gcongr
  have t2 : |(x+v)*(x-y2)| ≤ (x+|v|)*x := by rw [abs_mul]; gcongr
  have t3 : |(x+v)*(y2-y3)| ≤ (x+|v|)*x := by rw [abs_mul]; gcongr
  have t4 : |(x-y2)*y2| ≤ x*x := by rw [abs_mul, abs_of_nonneg p2]; gcongr
  have t5 : |x*y2| ≤ x*x := by rw [abs_mul, abs_of_nonneg x0, abs_of_nonneg p2]; gcongr
  have t6 : |x*y3| ≤ x*x := by rw [abs_mul, abs_of_nonneg x0, abs_of_nonneg p3]; gcongr
  have L {t b : ℝ} (h : |t| ≤ b) : |l*t| ≤ l*b := by rw [abs_mul, abs_of_pos hl]; gcongr
  have u3 := L t3; have u4 := L t4; have u5 := L t6; have u6 := L s3; have u7 := L (L s4)
  have a1 := le_refl |a|
  clear nn le sq S S' L
  rw [abs_le] at *
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith

/-- Only k_1, …, k_5 enter. -/
lemma loop_congr {a q v l : ℝ} {k k' : ℕ → ℝ} (h : ∀ j, k (j+1) = k' (j+1)) : loop ϑ a q v l k = loop ϑ a q v l k' := by
  simp only [loop, loopPoly, Nat.reduceAdd, show k 1 = k' 1 from h 0, show k 2 = k' 2 from h 1,
    show k 3 = k' 3 from h 2, show k 4 = k' 4 from h 3, show k 5 = k' 5 from h 4]

/-- **Loop equation.** -/
theorem loop_equation (h : Kind N ϑ) (L : ℝ) {u : ℝ} (hu : 0 < u) (l : ℝ) :
    ∫ g, loop ϑ (Fintype.card n/u^2) ((u*Fintype.card n-L^2)/u^2) (1/u) l (kk (L • 1+√u • N.mat g))
      ∂(std (n × n × Fin N.c)) = 0 := by
  let F (x : ℝ) : ℝ := Real.exp (-l*x)
  have dF (x) : HasDerivAt F (-l*F x) x := by
    simpa [F, mul_comm] using ((hasDerivAt_id x).const_mul (-l)).exp
  have cF : Continuous F := by fun_prop
  have dH (x) : HasDerivAt (fun x => (1+u*x)*F x) ((u-l*(1+u*x))*F x) x :=
    ((((hasDerivAt_id x).const_mul u).const_add 1).fun_mul (dF x)).congr_deriv (by simp only [id]; ring)
  have weight (c x) : HasDerivAt (fun x => c*F x) (c*(-l*F x)) x := (dF x).const_mul c
  obtain ⟨sK, sA⟩ := smooth_KA (n := n)
  have x := smooth_trace (n := n)
  have V := (((x.post dH (by fun_prop)).smul sA).add ((x.post (weight L) (by fun_prop)).smul sK)).add
    (((x.post (weight (u*ϑ)) (by fun_prop)).smul (sA.mul sK)).add
      ((x.post (weight (-(u*(1+ϑ)*l))) (by fun_prop)).smul ((sA.mul sK).mul sK)))
  have parts := field_parts N (L • (1 : Matrix n n ℂ)) √u V
  have fits (g : n × n × Fin N.c → ℝ) : Fits ϑ (L • (1 : Matrix n n ℂ)+√u • N.mat g) := fun t => by
    obtain ⟨rfl, -⟩ | ⟨-, -, real⟩ := h
    · exact absurd t zero_ne_one
    · ext i j; simp [Noise.mat, Matrix.one_apply, real, eq_comm, apply_ite]
  rw [← mul_zero (√u/u^2), ← parts, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hQ := fits g
  have left (P : Matrix n n ℂ) : √u*((N.mat g)ᴴ*P).trace.re =
      ((L • (1 : Matrix n n ℂ)+√u • N.mat g)ᴴ*P).trace.re-L*P.trace.re := by simp [conjTranspose_smul, add_mul]
  dsimp only
  generalize L • (1 : Matrix n n ℂ)+√u • N.mat g = Q at *
  have a0 := dive_dA h hQ 0; have a1 := dive_dA h hQ 1; have a2 := dive_dA h hQ 2
  have b1 := dive_AdK h hQ 0 0; have b2 := dive_AdK h hQ 0 1; have b3 := dive_AdK h hQ 1 0
  have l0 := left_trace Q 0; have l1 := left_trace Q 1; have l2 := left_trace Q 2
  have c0 := cross_trace Q 0 1; have c1 := cross_trace Q 1 1; have c2 := cross_trace Q 2 1
  have k1 : (KK Q).trace.re = kk Q 1 := by rw [kk, pow_one]
  have size : kk Q 0 = Fintype.card n := by simp [kk]
  simp only [pow_zero, pow_one, pow_two, mul_one, ← Matrix.mul_assoc, Nat.reduceAdd, zero_add, add_zero, size]
    at a0 a1 a2 b1 b2 b3 l0 l1 l2 c0 c1 c2
  have y0 : (Qᴴ*KK Q).trace.re = (AA Q).trace.re := by
    rw [← star_re, conjTranspose_mul, conjTranspose_conjTranspose, KK_star, trace_mul_comm, AA]
  have y2 : (KK Q*(AA Q*KK Q)ᴴ).trace.re = (AA Q*KK Q*KK Q).trace.re := by
    rw [← star_re, conjTranspose_mul, conjTranspose_conjTranspose, KK_star]
  rw [dive_add, dive_add, dive_weight h hQ, dive_weight h hQ, dive_add, dive_weight h hQ, dive_weight h hQ,
    show ∀ x D : ℝ, √u/u^2*(x-√u*D) = (√u*x-(√u*√u)*D)/u^2 by intros; ring, Real.mul_self_sqrt hu.le, left]
  simp only [add_mul, mul_add, dive_add, dive_dK h hQ, a0, a1, a2, b1, b2, b3, mul_smul_comm, ← Matrix.mul_assoc,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, l0, l1, l2, c0, c1, c2, k1, y0, y2]
  have idem : ϑ^2 = ϑ := by obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h <;> norm_num
  change F (kk Q 1)*_ = _
  simp only [loopPoly, Nat.reduceAdd]
  field_simp
  linear_combination -2*F (kk Q 1)*u^2*(kk Q 2-kk Q 3)*idem

end SparseEdge.MicroLaw.Process
