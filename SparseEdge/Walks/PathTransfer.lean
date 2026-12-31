module

public import Batteries.Tactic.OpenPrivate
public import SparseEdge.Walks.PathMeanSite
public import SparseEdge.Resolvent.DiagonalSquares

@[expose] public section


/-! # Transfer against a square-integrable endpoint weight -/
open MeasureTheory Finset Real
open scoped NNReal
noncomputable section
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Resolvent

variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n}

abbrev Ready (S : Site Γ n) := MeanBounds S.law S.vertex (fun α => S.z α.1) wd
  (fun α => S.o α.1) aux prim S.T S.ν (S.M^4) S.d

/-- On regular lists the retained diagonal changes by O(Mν²/T) in normalized sum. -/
lemma retained_diagonal (H : S.Ready) {w : Sample (n+1)} (g : S.vertex.g w = 1)
    (q : 16*S.vertex.pathH S.T w < 1) (α : Idx Γ) :
    S.ν^4*(∑ i, |S.diag α w ((0 : Fin (n+1)).succAbove i)-S.diag α (cutBits 0 w) i|) ≤
      32*S.M^4*(S.ν^2/S.T) := by
  have hp := S.ηp α
  let Q := S.Q α w
  let a := schurInput (herm (deleted 0 Q)) (S.η α) (incident 0 Q)
  have ac : a 0 = S.vertex.A α w ∧ a 1 = S.vertex.C α w := by
    unfold a Q Site.Q
    rw [Deletion.bitMatrix_delete]
    exact Deletion.inputs _ _ _ _ _
  have hw : 1/2 ≤ ‖schurShift 0 Q (S.η α)‖ := by
    have e : schurShift 0 Q (S.η α) = S.z α.1 - S.vertex.e α w := (Deletion.mixes _ _ _ _ _).1
    rw [e]
    have h : |‖S.z α.1‖^2-1| ≤ 1/4 := (H.unit α).1
    have k : 3/4 ≤ ‖S.z α.1‖ := by nlinarith [(abs_le.mp h).1, norm_nonneg (S.z α.1)]
    linarith [(H.jump_order g q α).1, norm_sub_norm_le (S.z α.1) (S.vertex.e α w)]
  have small (i : Fin 2) : a i ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases i
    · change a 0 ∈ _
      rw [ac.1]
      exact ⟨(H.goodA _ g α).1, (H.goodA _ g α).2.trans (by linarith [H.fine])⟩
    · change a 1 ∈ _
      rw [ac.2]
      exact ⟨(H.goodC _ g α).1, (H.goodC _ g α).2.trans (by linarith [H.fine])⟩
  have b := diagonal_change 0 Q hp fun i j => by
    rw [(paired_parameters 0 Q hp).1]
    exact regular_inverse hw (small 0) (small 1) i j
  have u : S.T*S.ν^3/2*(∑ i, |S.diag α w ((0 : Fin (n+1)).succAbove i)-S.diag α (cutBits 0 w) i|) ≤
      16*(S.M^4*S.ν) := by
    refine le_trans ?_ (b.trans ?_)
    · refine mul_le_mul (S.η_bounds α).2.1 ?_ (by positivity) hp.le
      rw [Fintype.sum_sum_type]
      refine le_trans (sum_le_sum fun i _ => ?_) (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))
      rw [show deleted 0 Q = S.Q α (cutBits 0 w) from Deletion.bitMatrix_delete _ _ _ _]
      exact (congrArg abs (Complex.sub_im _ _)).ge.trans (Complex.abs_im_le_norm _)
    · change 8*(a 0+a 1-2*S.η α) ≤ _
      rw [ac.1, ac.2]; linarith [(H.goodA _ g α).2, (H.goodC _ g α).2]
  have t := S.Tp
  have p := S.νp
  rw [← mul_div_assoc, le_div_iff₀ t]
  linarith only [mul_le_mul_of_nonneg_left u p.le]

/-- The weight may vary with the sample. On irregular lists the loss
is charged against the square root of the exceptional-event budget. -/
lemma transfer_path (H : S.Ready) {F : Pt (Idx Γ) → ℂ} {L : ℝ} (hF : Test S.T F L)
    {a c W R : Sample (n+1) → ℝ}
    (w0 : ∀ w, 0 ≤ W w) (r0 : ∀ w, 0 ≤ R w)
    (w2 : ∫ w, W w^2 ∂S.law ≤ S.M) (r1 : ∫ w, R w ∂S.law ≤ S.M^6*(S.ν/S.T))
    (ha : ∀ w, |a w| ≤ S.M^4*S.ν*W w)
    (hc : ∀ w, S.vertex.g w = 1 → |c w| ≤ S.M^4*S.ν*W w)
    (near : ∀ w, S.vertex.g w = 1 → 16*S.vertex.pathH S.T w < 1 → Box S.T (S.vertex.x w) →
      |a w-c w| ≤ 18*(S.M^12*S.ν*S.vertex.pathFirst S.T S.ν w)*W w + R w) :
    ‖∫ w, F (S.vertex.x w)*(a w : ℂ) ∂S.law-ex S.law S.vertex F c‖ ≤
      L*(2*S.M^6*(S.ν/S.T)) := by
  obtain ⟨p, m, d1, dm, room, s⟩ := S.facts
  have t := S.Tp
  have l := hF.nonneg
  let V := S.vertex
  let D := V.pathFirst S.T S.ν
  have point (w) : ‖F (V.x w)*(a w : ℂ)-F (V.y w)*((V.g w*c w : ℝ) : ℂ)‖ ≤
      L*(30*(S.M^12*S.ν)*(D w*W w)+R w) := by
    have r := r0 w
    have u := w0 w
    have j : 0 < D w := (H.sizes w).1
    by_cases q : 16*V.pathH S.T w < 1
    · rcases H.g01 w with g|g
      · have e : F (V.x w) = 0 := by
          by_contra b
          exact zero_ne_one (g.symm.trans (H.caps q (hF.box _ b)).1)
        rw [e, show V.g w = 0 from g]; simp only [zero_mul, Complex.ofReal_zero, mul_zero, sub_self, norm_zero]
        positivity
      have e : F (V.x w)*(a w : ℂ)-F (V.y w)*((V.g w*c w : ℝ) : ℂ) =
          F (V.x w)*((a w-c w : ℝ) : ℂ)+(F (V.x w)-F (V.y w))*(c w : ℂ) := by
        rw [show V.g w = 1 from g]; push_cast; ring
      have b : ‖F (V.x w)*((a w-c w : ℝ) : ℂ)‖ ≤ L*(18*(S.M^12*S.ν*D w)*W w+R w) := by
        by_cases f : F (V.x w) = 0
        · rw [f, zero_mul, norm_zero]; positivity
        exact Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le (near w g q (hF.box _ f)))
      have d : ‖F (V.x w)-F (V.y w)‖ ≤ L*(12*((S.M^4)^2*D w)) :=
        (hF.lip _ _).trans (mul_le_mul_of_nonneg_left (H.shift_order g q).1 l)
      rw [e]
      exact (norm_add_le _ _).trans ((add_le_add b (Size.norm_mul d ((Complex.norm_real _).trans_le (hc w g)))).trans_eq (by ring))
    · have e : |V.g w*c w| ≤ S.M^4*S.ν*W w := by
        rcases H.g01 w with g|g
        · rw [show V.g w = 0 from g, zero_mul, abs_zero]; positivity
        rw [show V.g w = 1 from g, one_mul]; exact hc w g
      refine (norm_sub_le _ _).trans ((add_le_add
        (Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le (ha w)))
        (Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le e))).trans ?_)
      have h : 1/4 ≤ D w := by
        refine le_trans ?_ (H.sizes w).2.2.2.2.2.1
        exact Real.le_sqrt_of_sq_le (by change ¬16*S.vertex.pathH S.T w < 1 at q; linarith)
      have u' : 2*S.M^4 ≤ 30*S.M^12*D w := by
        have v : S.M^4 ≤ S.M^12 := by gcongr <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ S.M^12 by positivity), show 0 ≤ S.M^4 by positivity]
      linarith only [mul_le_mul_of_nonneg_right u' (show 0 ≤ L*S.ν*W w by positivity), mul_nonneg l r]
  have b : ∫ w, D w*W w ∂S.law ≤ 9*S.M^4*S.ν := by
    have y (w) : D w*W w ≤ S.ν*W w^2 + (2/S.ν)*V.pathSecond S.T S.ν w := by
      have h : D w^2 ≤ 2*V.pathSecond S.T S.ν w := (H.sizes w).2.2.2.2.1
      field_simp
      nlinarith [sq_nonneg (D w-S.ν*W w), sq_nonneg (D w+S.ν*W w)]
    integrate y
    refine (add_le_add (mul_le_mul_of_nonneg_left w2 p.le)
      (mul_le_mul_of_nonneg_left H.H_int.2.2 (by positivity : 0 ≤ 2/S.ν))).trans ?_
    have u : S.ν*S.M ≤ S.M^4*S.ν := by scale
    have v : 2/S.ν*(4*(S.M^4*(S.ν^2/S.T))) ≤ 8*S.M^4*S.ν := by scale
    linarith
  change ‖_-∫ _, _ ∂S.law‖ ≤ _
  rw [← FiniteMean.sub]
  refine (FiniteMean.norm_le point).trans ?_
  rw [integral_const_mul, FiniteMean.add, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) r1).trans ?_) l
  have : 30*(S.M^12*S.ν)*(9*S.M^4*S.ν) ≤ S.M^6*(S.ν/S.T) := by scale
  linarith

end SparseEdge.MicroLaw.Balance.Site
