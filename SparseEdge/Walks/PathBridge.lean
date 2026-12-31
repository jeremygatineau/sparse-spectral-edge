module

public import SparseEdge.Walks.PathEndpoints

@[expose] public section


/-! # Exchange of the endpoint-weighted diagonal

Use the invariant full cutoff for exchange. On returning to the minor,
only second moments are needed, by Young's inequality at the two scales.
-/
open MeasureTheory Finset Real
noncomputable section
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Resolvent Walks Walks.PathPolynomial
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n} {x : ℝ}

private lemma young (a b : ℝ) {t : ℝ} (ht : 0 < t) : |a*b| ≤ t*a^2 + (1/t)*b^2 := by
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [sq_nonneg (t*a+b), sq_nonneg (t*a-b)]

def changeSq (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (w : Sample (n+1)) :=
  ∑ i, (S.J x ℓ w ((0 : Fin (n+1)).succAbove i)-S.J x ℓ (cutBits 0 w) i)^2

def changeCost (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (w : Sample (n+1)) :=
  S.M*S.ν^5*(S.J x ℓ w 0^2 + 1) + S.ν/S.T*S.mag x ℓ w^2 +
    64*S.M^5*S.ν^2 + S.M*S.ν/S.T + S.M*S.ν^5*S.T*S.changeSq x ℓ w

lemma changeCost_nonneg (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (w : Sample (n+1)) : 0 ≤ S.changeCost x ℓ w := by
  have p := S.νp; have t := S.Tp; have := S.M_large.1
  unfold changeCost changeSq; positivity

lemma changeCost_mean (h : S.PathArg x) (ℓ : ℕ) :
    (∫ w, S.changeCost x ℓ w ∂S.law) ≤ S.M^6*(S.ν/S.T) := by
  obtain ⟨p, m, d1, dm, room, s⟩ := S.facts
  have t := S.Tp
  have b : (∫ w, S.changeSq x ℓ w ∂S.law) ≤ S.M/100 :=
    (endpoint_deletion_second S.deg (S.site_prob le_rfl n.succ_pos) h.unit ℓ 0).trans (path_budget h)
  have j : (∫ w, S.J x ℓ w 0^2 ∂S.law) ≤ S.M/10 := J_second h ℓ le_rfl 0
  have v : (∫ w, S.mag x ℓ w^2 ∂S.law) ≤ S.M/10 := mag_second h ℓ le_rfl
  mean_simp [changeCost]
  grw [b, j, v, show S.M/10+1 ≤ S.M by linarith]
  have b1 : S.M*S.ν^5*S.M ≤ S.M^6*(S.ν/S.T)/5 := by scale
  have b2 : S.ν/S.T*(S.M/10) ≤ S.M^6*(S.ν/S.T)/5 := by scale
  have b3 : 64*S.M^5*S.ν^2 ≤ S.M^6*(S.ν/S.T)/5 := by scale
  have b4 : S.M*S.ν/S.T ≤ S.M^6*(S.ν/S.T)/5 := by scale
  have b5 : S.M*S.ν^5*S.T*(S.M/100) ≤ S.M^6*(S.ν/S.T)/5 := by scale
  linarith

lemma capped_diag {w : Sample (n+1)} (s : S.vertex.s w = 1) (α : Idx Γ) (i : Fin (n+1)) :
    S.diag α w i ≤ S.M*S.ν := by
  classical
  have h : ∀ α j, S.diag α w j ≤ S.M*S.ν := by
    by_contra q
    exact zero_ne_one ((ite_eq_right q).symm.trans s)
  exact h _ _

lemma avg_change (H : S.Ready) (x : ℝ) (ℓ : ℕ) (α : Idx Γ) {w : Sample (n+1)}
    (g : S.vertex.g w = 1) (q : 16*S.vertex.pathH S.T w < 1) (f : S.vertex.s w = 1) :
    |S.pathAvg α x ℓ w-S.pathAvg α x ℓ (cutBits 0 w)| ≤ S.changeCost x ℓ w := by
  obtain ⟨p, m, d1, dm, room, s⟩ := S.facts
  have t := S.Tp
  let k := (0 : Fin (n+1)).succAbove
  let b := cutBits 0 w
  let U := S.J x ℓ w
  let V := S.J x ℓ b
  let X := S.diag α w
  let Y := S.diag α b
  let D (i) := X (k i)-Y i
  have X1 i : |X i| ≤ S.M*S.ν := (abs_of_nonneg (S.diag_nonneg α w (.inl i))).trans_le (capped_diag f α i)
  have Y1 i : |Y i| ≤ S.M*S.ν :=
    (abs_of_nonneg (S.diag_nonneg α b (.inl i))).trans_le ((S.good_of_gate g).1.2.1 α (.inl i))
  have one (i) : |U (k i)*X (k i)-V i*Y i| ≤
      S.ν/S.T*U (k i)^2 + 2*S.M*S.T*|D i| + S.M*S.ν/S.T + S.M*S.ν*S.T*(U (k i)-V i)^2 := by
    have e : |D i| ≤ 2*S.M*S.ν := by
      unfold D; linarith [abs_sub (X (k i)) (Y i), X1 (k i), Y1 i]
    have r := young (U (k i)) (D i) (t := S.ν/S.T) (by positivity)
    have r' : 1/(S.ν/S.T)*D i^2 ≤ 2*S.M*S.T*|D i| := by
      rw [← sq_abs, sq]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (abs_nonneg _))
        (by positivity : 0 ≤ 1/(S.ν/S.T))).trans_eq (by field_simp)
    have z : |U (k i)-V i| ≤ 1/S.T + S.T*(U (k i)-V i)^2 := by
      simpa using young 1 (U (k i)-V i) (t := 1/S.T) (by positivity)
    rw [show U (k i)*X (k i)-V i*Y i = U (k i)*D i + (U (k i)-V i)*Y i by unfold D; ring]
    refine (abs_add_le _ _).trans ?_
    have y := Size.mul z (Y1 i)
    rw [add_mul, show 1/S.T*(S.M*S.ν) = S.M*S.ν/S.T by ring] at y
    linarith only [r,r',y]
  have u : S.ν^4*(∑ i, U (k i)^2) ≤ S.mag x ℓ w^2 := by
    rw [mag_sq, Fin.sum_univ_succAbove _ 0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have z : S.ν^4*(∑ i, |D i|) ≤ 32*S.M^4*(S.ν^2/S.T) := retained_diagonal H g q α
  have r : |U 0*X 0| ≤ (U 0^2+1)*(S.M*S.ν) :=
    Size.mul (by nlinarith [sq_abs (U 0), sq_nonneg (|U 0|-1)]) (X1 0)
  have t0 : S.ν^4*n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_size n) (by positivity : 0 ≤ S.ν^4)).trans_eq ((mul_comm _ _).trans S.size_eq)
  rw [pathAvg,pathAvg,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < S.ν^4), Fin.sum_univ_succAbove _ 0,
    add_sub_assoc,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add r
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => one i)))) (by positivity : 0 ≤ S.ν^4)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ ≤ S.M*S.ν^5*(U 0^2 + 1) + S.ν/S.T*S.mag x ℓ w^2 + 64*S.M^5*S.ν^2 + S.M*S.ν/S.T +
    S.M*S.ν^5*S.T*(∑ i, (U (k i)-V i)^2)
  have zz := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*S.M*S.T)
  rw [show 2*S.M*S.T*(32*S.M^4*(S.ν^2/S.T)) = 64*S.M^5*S.ν^2 by field_simp; ring] at zz
  linarith only [zz, mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ S.ν/S.T),
    mul_le_mul_of_nonneg_right t0 (by positivity : 0 ≤ S.M*S.ν/S.T)]

theorem path_bridge (H : S.Ready) (h : S.PathArg x) (ℓ : ℕ) (α : Idx Γ) :
    Small S.law S.vertex S.T
      (fun w => S.pathAvg α x ℓ (cutBits 0 w)-S.vertex.C α w*S.J x ℓ w 0) (4*S.M^6*(S.ν/S.T)) := by
  intro F L hF
  obtain ⟨p, m, d1, dm, room, s⟩ := S.facts
  have t := S.Tp
  let W (w : Sample (n+1)) := S.mag x ℓ w + S.mag x ℓ (cutBits 0 w)
  have z {m : ℕ} (b : Sample m) : 0 ≤ S.mag x ℓ b := by unfold mag; positivity
  have w0 (w) : 0 ≤ W w := add_nonneg (z _) (z _)
  have u : S.M ≤ S.M^4 := by scale
  have w2 : ∫ w, W w ^ 2 ∂S.law ≤ S.M := by
    have pt (w) : W w ^ 2 ≤ 2*S.mag x ℓ w ^ 2 + 2*S.mag x ℓ (cutBits 0 w) ^ 2 := by
      unfold W; nlinarith [sq_nonneg (S.mag x ℓ w-S.mag x ℓ (cutBits 0 w))]
    have b : (∫ w, S.mag x ℓ (cutBits 0 w)^2 ∂S.law) ≤ S.M/10 :=
      (split_minor S.d S.T 0 (fun b => S.mag x ℓ b^2)).trans_le (mag_second h ℓ n.le_succ)
    have a : (∫ w, S.mag x ℓ w^2 ∂S.law) ≤ S.M/10 := mag_second h ℓ le_rfl
    integrate pt
    linarith
  have V := transfer_path H hF (a := fun w => S.vertex.s w*S.pathAvg α x ℓ w)
    (c := fun w => S.pathAvg α x ℓ (cutBits 0 w)) w0 (S.changeCost_nonneg x ℓ) w2 (changeCost_mean h ℓ)
    (fun w => by
      rcases H.s01 w with b|b
      · rw [b,zero_mul,abs_zero]; have := w0 w; positivity
      rw [b,one_mul]
      exact (S.pathAvg_le le_rfl α x ℓ w (capped_diag b α)).trans
        (mul_le_mul (by gcongr) (le_add_of_nonneg_right (z _)) (z _) (by positivity)))
    (fun w g => (S.pathAvg_le n.le_succ α x ℓ _ (fun i => (S.good_of_gate g).1.2.1 α (.inl i))).trans
      (mul_le_mul (by gcongr) (le_add_of_nonneg_left (z _)) (z _) (by positivity)))
    fun w g q b => by
      have := (H.sizes w).1
      have := w0 w
      rw [(H.caps q b).2,one_mul]
      exact (avg_change H x ℓ α g q (H.caps q b).2).trans (le_add_of_nonneg_left (by positivity))
  have j : (∫ w, |S.J x ℓ w 0|^2 ∂S.law) ≤ S.M := by
    simp only [sq_abs]
    exact (J_second h ℓ le_rfl 0).trans (by linarith)
  have U := transfer_path H hF (a := fun w => S.vertex.s w*(S.J x ℓ w 0*S.vertex.X α w))
    (c := fun w => S.vertex.C α w*S.J x ℓ w 0) (W := fun w => |S.J x ℓ w 0|) (R := fun _ => 0)
    (fun w => abs_nonneg _) (fun _ => le_rfl) j (by rw [integral_zero]; positivity)
    (fun w => by
      rcases H.s01 w with b|b
      · rw [b,zero_mul,abs_zero]; positivity
      rw [b,one_mul,mul_comm]
      exact Size.mul ((abs_of_nonneg (H.fullX w b α).1).trans_le (H.fullX w b α).2) le_rfl)
    (fun w g => Size.mul (H.products g α).2.2.2.1 le_rfl)
    fun w g q b => by
      rw [(H.caps q b).2,one_mul,mul_comm (S.J x ℓ w 0),← sub_mul,add_zero, show S.M^12 = (S.M^4)^3 by ring]
      exact Size.mul (H.root_order g q α).1 le_rfl
  have X := complex_test (P := S.law) (m := S.vertex) (S.path_exchange α x ℓ) F
  have E : ∫ w, F (S.vertex.x w)*((S.vertex.s w*(S.J x ℓ w 0*S.vertex.X α w) : ℝ) : ℂ) ∂S.law =
      ∫ w, F (S.vertex.x w)*((S.vertex.s w*S.pathAvg α x ℓ w : ℝ) : ℂ) ∂S.law := by
    rw [← sub_eq_zero, ← X, ← FiniteMean.sub]
    congr 1; funext w; push_cast; ring
  rw [E] at U
  have sub : ex S.law S.vertex F (fun w => S.pathAvg α x ℓ (cutBits 0 w)-S.vertex.C α w*S.J x ℓ w 0) =
      ex S.law S.vertex F (fun w => S.pathAvg α x ℓ (cutBits 0 w))-
        ex S.law S.vertex F (fun w => S.vertex.C α w*S.J x ℓ w 0) := map_sub (ex S.law S.vertex F) _ _
  rw [sub, ← sub_sub_sub_cancel_left]
  exact (norm_sub_le_of_le U V).trans_eq (by ring)

end SparseEdge.MicroLaw.Balance.Site
