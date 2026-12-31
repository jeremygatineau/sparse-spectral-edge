module

public import SparseEdge.Ginibre.Bracket

@[expose] public section


/-! # The second moment of the error at the width one

Let S = `gap` be the error of the smoothed count for Q = ζ + √(Ta) N and χ = |g| + |φ|. Integration by parts for the
one field S M gives

    E S² ≤ 2V ((1/T+a)² E J₂ + 2a (E J₁ + 4a E J₂)),       V = ∫ χ,  J_i = ∫ χ(w) y(Q_w)^i dw             (`gap_second`).

The derivative of S has rank one, X ↦ Re Tr X*W, so its divergence is at most |M| |W|, and both norms are averages of
powers of y. -/

open MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise} {ϑ : ℝ}

/-- The weight |g| + |φ|. -/
def weight (g : ℂ → ℂ) (φ : ℂ → ℝ) (w : ℂ) : ℝ := ‖g w‖+|φ w|

lemma weight_nonneg (g : ℂ → ℂ) (φ : ℂ → ℝ) (w : ℂ) : 0 ≤ weight g φ w := by unfold weight; positivity

namespace Weights
variable {g : ℂ → ℂ} {φ : ℂ → ℝ} {ζ l : ℂ} {T : ℝ} (h : Weights n g φ ζ l T)
include h

lemma weight_cont : Continuous (weight g φ) := h.cont.norm.add h.cont'.abs
lemma weight_supp : HasCompactSupport (weight g φ) := h.supp.norm.add h.supp'.norm

/-- The norm of an average is at most the average of a bound. -/
lemma norm_average {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 (Matrix n n ℂ)] {c : ℂ → 𝕜} (hc : ∀ w, ‖c w‖ ≤ weight g φ w)
    {F : Matrix n n ℂ → Matrix n n ℂ} {G : Matrix n n ℂ → ℝ} (cG : Continuous G) (le : ∀ Q, ‖F Q‖ ≤ G Q)
    (Q : Matrix n n ℂ) :
    ‖average c F l Q‖ ≤ average (weight g φ) G l Q := by
  refine norm_integral_le_of_norm_le (average_integrable h.weight_cont h.weight_supp l cG Q) (.of_forall fun w => ?_)
  rw [norm_smul]
  exact mul_le_mul (hc w) (le _) (norm_nonneg _) (weight_nonneg _ _ _)

lemma norm_field (Q : Matrix n n ℂ) : ‖field g l Q‖ ≤ average (weight g φ) (fun Q => √(kk Q 1)) l Q :=
  h.norm_average (fun w => by rw [RCLike.norm_conj]; exact le_add_of_nonneg_right (abs_nonneg _)) nice_y.1.sqrt
    (fun Q => Real.le_sqrt_of_sq_le (norm_AA Q)) Q

lemma norm_slopeW {a : ℝ} (ha : 0 ≤ a) (Q : Matrix n n ℂ) : ‖slopeW g φ l a Q‖ ≤
    average (weight g φ) (fun Q => √(kk Q 1)) l Q+4*a*average (weight g φ) (fun Q => kk Q 1*√(kk Q 1)) l Q := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h.norm_average (fun w => le_add_of_nonneg_left (norm_nonneg _)) nice_y.1.sqrt
      (fun Q => Real.le_sqrt_of_sq_le (norm_AA Q)) Q
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (h.norm_average (fun w => ?_) (nice_y.1.mul nice_y.1.sqrt) (fun Q => ?_) Q)
      (by positivity)
    · exact (Complex.abs_re_le_norm _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [norm_smul, Real.norm_of_nonneg (y_nonneg Q)]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_AK Q)) (y_nonneg Q)

/-- The product of the two norms. -/
lemma norm_prod {a : ℝ} (ha : 0 ≤ a) (Q : Matrix n n ℂ) : ‖field g l Q‖*‖slopeW g φ l a Q‖ ≤ 2*(∫ w, weight g φ w)
    *(average (weight g φ) (fun Q => kk Q 1) l Q+4*a*average (weight g φ) (fun Q => kk Q 1^2) l Q) := by
  have p := weight_nonneg g φ
  have cy := (nice_y (n := n)).1
  have c2 : Continuous fun Q : Matrix n n ℂ => kk Q 1^2 := cy.pow 2
  have c3 : Continuous fun Q : Matrix n n ℂ => kk Q 1*√(kk Q 1) := cy.mul cy.sqrt
  have one := average_pair h.weight_cont h.weight_supp l p cy.sqrt cy.sqrt cy (fun P R => by
    have := two_mul_le_add_sq √(kk P 1) √(kk R 1)
    rw [Real.sq_sqrt (y_nonneg P), Real.sq_sqrt (y_nonneg R)] at this
    nlinarith [y_nonneg P, y_nonneg R]) Q
  have two := average_pair h.weight_cont h.weight_supp l p cy.sqrt c3 c2 (fun P R => by
    have a := Real.sq_sqrt (y_nonneg P)
    have b := Real.sq_sqrt (y_nonneg R)
    generalize √(kk P 1) = s, √(kk R 1) = t at *
    rw [← a, ← b]
    nlinarith [sq_nonneg (s*t-t^2), sq_nonneg (s^2-t^2), sq_nonneg (s*t), sq_nonneg (s^2)]) Q
  have m0 : 0 ≤ average (weight g φ) (fun Q => √(kk Q 1)) l Q :=
    average_nonneg h.weight_cont h.weight_supp l p (fun _ => Real.sqrt_nonneg _) Q
  refine (mul_le_mul (h.norm_field Q) (h.norm_slopeW ha Q) (norm_nonneg _) m0).trans ?_
  have := mul_le_mul_of_nonneg_left two (show 0 ≤ 4*a by positivity)
  linarith

/-- The pointwise bound for the integrand of the field -S M. -/
lemma gap_le (hN : Kind N ϑ) (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (Q : Matrix n n ℂ) :
    (Qᴴ*-(gap g φ l a Q • field g l Q)).trace.re-(conj ζ*(-(gap g φ l a Q • field g l Q)).trace).re-T*a*dive N
        (fun X => -(gap g φ l a Q • fieldD g l Q X+(Xᴴ*slopeW g φ l a Q).trace.re • field g l Q))
      ≤ -(T/2)*gap g φ l a Q^2+((1+T*a)^2/(2*T)*(2*(∫ w, weight g φ w)*average (weight g φ) (fun Q => kk Q 1^2) l Q)
        +T*a*(2*(∫ w, weight g φ w)*(average (weight g φ) (fun Q => kk Q 1) l Q
          +4*a*average (weight g φ) (fun Q => kk Q 1^2) l Q))) := by
  obtain ⟨R, hR, e⟩ := h.bracket hN (u := T*a) (by positivity) Q
  have p := weight_nonneg g φ
  have cy := (nice_y (n := n)).1
  have c2 : Continuous fun Q : Matrix n n ℂ => kk Q 1^2 := cy.pow 2
  have d := (abs_le.1 ((dive_pair_le hN (field g l Q) (slopeW g φ l a Q)).trans (h.norm_prod ha Q))).2
  have j := average_pair h.weight_cont h.weight_supp l p cy cy c2 (fun P R => by nlinarith [sq_nonneg (kk P 1-kk R 1)]) Q
  have j0 := average_nonneg h.weight_cont h.weight_supp l p (F := fun Q : Matrix n n ℂ => kk Q 1) (y_nonneg) Q
  have mono : average (fun w => ‖g w‖) (fun Q => kk Q 1) l Q ≤ average (weight g φ) (fun Q => kk Q 1) l Q :=
    integral_mono (average_integrable h.cont.norm h.supp.norm l cy Q)
      (average_integrable h.weight_cont h.weight_supp l cy Q)
      fun w => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (y_nonneg _)
  have hR' := hR.trans (mul_le_mul_of_nonneg_left mono (by positivity))
  have left : (Qᴴ*-(gap g φ l a Q • field g l Q)).trace.re-(conj ζ*(-(gap g φ l a Q • field g l Q)).trace).re-T*a*dive N
        (fun X => -(gap g φ l a Q • fieldD g l Q X+(Xᴴ*slopeW g φ l a Q).trace.re • field g l Q))
      = -(gap g φ l a Q*(T*gap g φ l a Q-R))+T*a*dive N (fun X => (Xᴴ*slopeW g φ l a Q).trace.re • field g l Q) := by
    have e' : (Qᴴ*field g l Q).trace.re-(conj ζ*(field g l Q).trace).re-T*a*dive N (fieldD g l Q)
        = T*gap g φ l a Q-R := by
      rw [e, gap]; ring
    rw [← e']
    simp only [dive_neg, dive_add, dive_smul]
    simp
    ring
  rw [left]
  generalize average (weight g φ) (fun Q => kk Q 1) l Q = J₁, average (weight g φ) (fun Q => kk Q 1^2) l Q = J₂,
    gap g φ l a Q = s, (∫ w, weight g φ w) = V at *
  have d' := mul_le_mul_of_nonneg_left d (show 0 ≤ T*a by positivity)
  have key : s*R ≤ T/2*s^2+(1+T*a)^2/(2*T)*(J₁*J₁) := by
    have r2 : R^2 ≤ ((1+T*a)*J₁)^2 := sq_le_sq' (abs_le.1 hR').1 (abs_le.1 hR').2
    have : s*R ≤ T/2*s^2+R^2/(2*T) := by
      rw [← sub_nonneg]
      have : T/2*s^2+R^2/(2*T)-s*R = (T*s-R)^2/(2*T) := by field_simp; ring
      rw [this]; positivity
    refine this.trans (add_le_add_right ?_ _)
    calc R^2/(2*T) ≤ ((1+T*a)*J₁)^2/(2*T) := by gcongr
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left j (show 0 ≤ (1+T*a)^2/(2*T) by positivity)
  linarith

/-- **The second moment of the error at the width one.** -/
theorem gap_second (hN : Kind N ϑ) (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    expect N ζ (T*a) (fun Q : Matrix n n ℂ => gap g φ l a Q^2) ≤ 2*(∫ w, weight g φ w)*(
      (1/T+a)^2*expect N ζ (T*a) (average (weight g φ) (fun Q : Matrix n n ℂ => kk Q 1^2) l)
      +2*a*(expect N ζ (T*a) (average (weight g φ) (fun Q : Matrix n n ℂ => kk Q 1) l)
        +4*a*expect N ζ (T*a) (average (weight g φ) (fun Q : Matrix n n ℂ => kk Q 1^2) l))) := by
  have sm := (((h.smooth_gap hT.ne' a).smul h.field_smooth).clm (-ContinuousLinearMap.id ℝ (Matrix n n ℂ)))
  have n1 := nice_average h.weight_cont h.weight_supp l (nice_y (n := n))
  have n2 := nice_average h.weight_cont h.weight_supp l (nice_pow (nice_y (n := n)) 2)
  have co (r : ℝ) {f : Matrix n n ℂ → ℝ} (hf : Nice f) : Nice fun Q => r*f Q := (nice_const r).mul hf
  have ng := nice_pow (h.smooth_gap hT.ne' a).nice 2
  have n3 := n1.add (co (4*a) n2)
  have n4 := co ((1+T*a)^2/(2*T)) (co (2*∫ w, weight g φ w) n2)
  have n5 := co (T*a) (co (2*∫ w, weight g φ w) n3)
  have b := field_bound N ζ (u := T*a) (by positivity) sm ((co (-(T/2)) ng).add (n4.add n5)) (h.gap_le hN hT ha)
  rw [expect_add (co _ ng) (n4.add n5), expect_add n4 n5, expect_mul, expect_mul, expect_mul, expect_mul, expect_mul,
    expect_add n1 (co _ n2), expect_mul] at b
  have solve (X V J₁ J₂ : ℝ) (b : 0 ≤ -(T/2)*X+((1+T*a)^2/(2*T)*(2*V*J₂)+T*a*(2*V*(J₁+4*a*J₂)))) :
      X ≤ 2*V*((1/T+a)^2*J₂+2*a*(J₁+4*a*J₂)) := by
    have e : -(T/2)*X+((1+T*a)^2/(2*T)*(2*V*J₂)+T*a*(2*V*(J₁+4*a*J₂)))
        = T/2*(2*V*((1/T+a)^2*J₂+2*a*(J₁+4*a*J₂))-X) := by field_simp; ring
    rw [e] at b
    linarith [(mul_nonneg_iff_of_pos_left (half_pos hT)).1 b]
  exact solve _ _ _ _ b

end Weights
end SparseEdge.Ginibre
