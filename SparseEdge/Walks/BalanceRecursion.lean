module

public import SparseEdge.Walks.BalanceMean

@[expose] public section


/-! # The pairing of the form C with the arriving walks

`arr_small` replaces C·arrive(i+1) by the average avg_i/d over the vertices of the minor. Here the average goes back to
the vertex 0. All vertices of the full matrix are alike, also below the cutoff for the degrees. So against every test
of the full matrix, avg_i has the same mean as ending_i(0)·X (`walk_exch`). The average, the entry X and the test may be
replaced by avg_i of the minor, by C and by the test of the minor (`avg_near`, `Bounds.transfer`), and the walks which
end at 0 by those which arrive for the first time (`closed_small`). This gives the recursion (`avg_small`)

    avg_i = C·arrive(i)+O(Q M ν/T)   in the gated mean,

and by induction E[C·arrive(i)] = d⁻ⁱ E[B] up to a small error (`pairing`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-! ### All vertices are alike -/

/-- The cap of the degrees does not see the labels. -/
lemma thin_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m) (c : ℝ) : Thin (relabel σ b) c ↔ Thin b c := by
  have r (y : Fin m → Bool) : listDeg (fun j => y (σ j)) = listDeg y :=
    Equiv.sum_comp σ fun j => if y j then (1:ℝ) else 0
  have e (i) : (listDeg (relabel σ b i) ≤ c ∧ listDeg (fun j => relabel σ b j i) ≤ c) ↔
      listDeg (b (σ i)) ≤ c ∧ listDeg (fun j => b j (σ i)) ≤ c := by
    rw [← r (b (σ i)), ← r fun j => b j (σ i)]; rfl
  exact (forall_congr' e).trans
    (σ.surjective.forall (p := fun i => listDeg (b i) ≤ c ∧ listDeg (fun j => b j i) ≤ c)).symm

open Classical in
/-- The indicator that all degrees of the full matrix are bounded. -/
def thin (w : Sample (n+1)) : ℝ := if Thin w (S.l+1) then 1 else 0
/-- The indicator does not see the labels. -/
lemma thin_symm (σ : Equiv.Perm (Fin (n+1))) (w : Sample (n+1)) : S.thin (relabel σ w) = S.thin w := by
  by_cases h : Thin w (S.l+1)
  · rw [thin, thin, ite_eq_left h, ite_eq_left ((thin_relabel σ w _).2 h)]
  · rw [thin, thin, ite_eq_right h, ite_eq_right fun q => h ((thin_relabel σ w _).1 q)]

/-- **The exchange identity with walks.** -/
lemma walk_exch (α : Idx Γ) (i : ℕ) (F : Pt (Idx Γ) → ℝ) :
    ∫ w, F (S.vertex.x w)*S.vertex.s w*(S.thin w*(ending (S.W w) i 0*S.vertex.X α w)-S.thin w*S.avg α i w)
      ∂S.law = 0 := by
  let f (w : Sample (n+1)) (k : Fin (n+1)) := F (S.vertex.x w)*S.vertex.s w*(S.thin w*(ending (S.W w) i k*S.diag α w k))
  have v (k) : ∫ w, f w k ∂S.law = ∫ w, f w 0 ∂S.law := tilted_vertex S.d (fun _ => S.T) f
    (fun σ w k => by
      simp only [f, S.test_relabel, S.diag_relabel, S.W_relabel, ending_relabel, S.thin_symm]) k 0
  have e (w) : F (S.vertex.x w)*S.vertex.s w*(S.thin w*(ending (S.W w) i 0*S.vertex.X α w)-S.thin w*S.avg α i w) =
      f w 0-(∑ k, f w k)/size n := by
    simp only [f, avg, ← mul_sum]
    change _ = _*(_*(_*S.vertex.X α w))-_
    ring
  simp only [e]
  mean_simp
  rw [sum_congr rfl fun k _ => v k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((n+1 : ℕ) : ℝ) = size n from rfl, mul_div_cancel_left₀ _ (size_pos n).ne', sub_self]

variable {S} {k : ℕ} {Q : ℝ}

/-! ### The average after deletion -/

/-- The average over a full matrix with small diagonals and bounded degrees. -/
lemma avg_full {w : Sample (n+1)} (h : Thin w (S.l+1)) {α : Idx Γ} {c : ℝ} (hw : ∀ k, S.diag α w k ≤ c) (i : ℕ) :
    |S.avg α i w| ≤ S.deg1^i*c := by
  have q0 : 0 ≤ S.deg1 := by linarith [S.deg1_one]
  have s := size_pos n
  rw [avg, abs_div, abs_of_pos s, div_le_iff₀ s]
  calc _ ≤ ∑ _ : Fin (n+1), S.deg1^i*c := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
        exact Size.mul (ending_le q0 (S.sums_of_thin le_rfl h) i l)
          ((abs_of_nonneg (S.diag_nonneg α w (.inl l))).trans_le (hw l))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]; rfl

/-- **The average changes by O(ν/T) if a vertex is deleted.** -/
lemma avg_near {w : Sample (n+1)} (g : S.vertex.g w = 1) {α : Idx Γ} (hw : ∀ k, S.diag α w k ≤ S.M*S.ν) (i : ℕ) :
    |S.avg α i w-S.avg α i (cutBits 0 w)| ≤ ((i:ℝ)+1)*S.deg1^i*(7*(S.ν/S.T)) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have q1 := S.deg1_one
  have q0 : 0 ≤ S.deg1 := by linarith
  have W := S.sums_of_gate g
  have m0 : 0 ≤ S.M*S.ν := by positivity
  let E (l : Fin n) := ending (S.W w) i ((0 : Fin (n+1)).succAbove l)
  let E' (l : Fin n) := ending (S.W (cutBits 0 w)) i l
  let X (l : Fin n) := S.diag α w ((0 : Fin (n+1)).succAbove l)
  let X' (l : Fin n) := S.diag α (cutBits 0 w) l
  have e : S.avg α i w-S.avg α i (cutBits 0 w) =
      (ending (S.W w) i 0*S.diag α w 0+∑ l, ((E l-E' l)*X l+E' l*(X l-X' l)))*S.ν^4 := by
    rw [avg, avg, ← sub_div, Fin.sum_univ_succAbove _ 0, add_sub_assoc, ← sum_sub_distrib, S.size_inv,
      div_div_eq_mul_div, div_one]
    congr 2
    exact sum_congr rfl fun l _ => by simp only [E, E', X, X']; ring
  have a : ∑ l, |E l-E' l| ≤ ((i:ℝ)+1)*S.deg1^i := ending_change q1 W i
  have b := S.diag_deleted w α
  have one (l) : |(E l-E' l)*X l+E' l*(X l-X' l)| ≤ |E l-E' l| *(S.M*S.ν)+S.deg1^i*|X l-X' l| := by
    refine (abs_add_le _ _).trans (add_le_add (Size.mul le_rfl ?_) (Size.mul ?_ le_rfl))
    · exact (abs_of_nonneg (S.diag_nonneg α w (.inl _))).trans_le (hw _)
    · exact ending_le q0 (S.sums_good (S.good_of_gate g).1) i l
  have w1 : (S.M*S.ν+6/(S.T*S.ν^3))*S.ν^4 ≤ 7*(S.ν/S.T) := by
    have : S.M*S.ν*S.ν^4 ≤ S.ν/S.T := by scale
    have : 6/(S.T*S.ν^3)*S.ν^4 = 6*(S.ν/S.T) := by field_simp
    linarith
  have i0 : 0 ≤ (i:ℝ)*(S.deg1^i*(6/(S.T*S.ν^3))) := by positivity
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < S.ν^4)]
  calc _ ≤ (S.deg1^i*|S.diag α w 0|+∑ l, (|E l-E' l| *(S.M*S.ν)+S.deg1^i*|X l-X' l|))*S.ν^4 := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (Size.mul (ending_le q0 W i 0) le_rfl)
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => one l)))
    _ = ((∑ l, |E l-E' l|)*(S.M*S.ν)+S.deg1^i*(|S.diag α w 0|+∑ l, |X l-X' l|))*S.ν^4 := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]; ring
    _ ≤ (((i:ℝ)+1)*S.deg1^i*(S.M*S.ν)+S.deg1^i*(6/(S.T*S.ν^3)))*S.ν^4 := by gcongr
    _ ≤ (((i:ℝ)+1)*S.deg1^i*(S.M*S.ν+6/(S.T*S.ν^3)))*S.ν^4 := by gcongr; linarith
    _ = ((i:ℝ)+1)*S.deg1^i*((S.M*S.ν+6/(S.T*S.ν^3))*S.ν^4) := by ring
    _ ≤ _ := by gcongr

/-! ### The recursion -/

namespace Walk
variable (H : S.Walk k Q) (I : S.Inputs)
include H I

/-- The average, against the entry at the vertex 0. -/
private lemma avg_ending (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.avg α i (cutBits 0 w)-S.vertex.C α w*ending (S.W w) i 0) (Q*(8*(S.ν/S.T))) := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have q1 := S.deg1_one
  have q0 : 0 < S.deg1 := by linarith
  have B := I.bounds
  obtain ⟨Q1, QM, q, q'⟩ := H.bounds
  have M1 : 1 ≤ S.M := by linarith
  have up : S.M*S.ν ≤ S.M^4*S.ν := by gcongr; exact le_self_pow₀ M1 (by decide)
  have n0 : 0 ≤ S.deg1^i*(S.M^4*S.ν) := by positivity
  have capped {w} (h : S.vertex.s w = 1) : ∀ α k, S.diag α w k ≤ S.M*S.ν := by
    by_contra q
    exact zero_ne_one ((ite_eq_right q).symm.trans h)
  have th {w} (g : S.vertex.g w = 1) : S.thin w = 1 := ite_eq_left (S.thin_of_gate g)
  -- a statistic of the full matrix below both cutoffs
  have full {u : Sample (n+1) → ℝ} (hu : ∀ w, S.vertex.s w = 1 → Thin w (S.l+1) → |u w| ≤ S.deg1^i*(S.M^4*S.ν)) (w) :
      |S.vertex.s w*(S.thin w*u w)| ≤ S.deg1^i*(S.M^4*S.ν) := by
    rcases B.s01 w with a|a <;> rw [a]
    · rw [zero_mul, abs_zero]; exact n0
    by_cases b : Thin w (S.l+1)
    · rw [thin, ite_eq_left b, one_mul, one_mul]; exact hu w a b
    · rw [thin, ite_eq_right b, zero_mul, mul_zero, abs_zero]; exact n0
  intro F L hF
  have L0 := hF.nonneg
  have V := B.transfer hF (a := fun w => S.vertex.s w*(S.thin w*S.avg α i w)) (c := fun w => S.avg α i (cutBits 0 w))
    (n := S.deg1^i*(S.M^4*S.ν)) (R := ((i:ℝ)+1)*S.deg1^i*(7*(S.ν/S.T))) n0 (by positivity)
    (fun w _ => full (fun w a b => (avg_full b (capped a α) i).trans (by gcongr)) w)
    (fun w g => (avg_le (S.good_of_gate g).1 α i).trans (by gcongr; scale)) fun w g h b => by
      have u := (B.caps h b).2
      have := (B.sizes w).1
      rw [u, th g, one_mul, one_mul]
      exact (avg_near g (capped u α) i).trans (le_add_of_nonneg_left (by positivity))
  have U := B.transfer hF (a := fun w => S.vertex.s w*(S.thin w*(ending (S.W w) i 0*S.vertex.X α w)))
    (c := fun w => S.vertex.C α w*ending (S.W w) i 0) (n := S.deg1^i*(S.M^4*S.ν)) (R := 0) n0 le_rfl
    (fun w _ => full (fun w a b => Size.mul (ending_le q0.le (S.sums_of_thin le_rfl b) i 0)
      ((abs_of_nonneg (B.fullX w a α).1).trans_le (B.fullX w a α).2)) w)
    (fun w g => (Size.mul (B.products g α).2.2.2.1 (ending_le q0.le (S.sums_of_gate g) i 0)).trans_eq (mul_comm _ _))
    fun w g h b => by
      have f0 := (B.sizes w).1
      rw [(B.caps h b).2, th g, one_mul, one_mul, mul_comm (S.vertex.C α w), ← mul_sub]
      refine (Size.mul (ending_le q0.le (S.sums_of_gate g) i 0) (B.root_order g h α).1).trans ?_
      have : 0 ≤ S.deg1^i*((S.M^4)^3*S.ν*S.vertex.first S.T S.ν w) := by positivity
      linarith
  have X := complex_test (P := S.law) (m := S.vertex) (S.walk_exch α i) F
  have E : ∫ w, F (S.vertex.x w)*((S.vertex.s w*(S.thin w*(ending (S.W w) i 0*S.vertex.X α w)) : ℝ) : ℂ) ∂S.law =
      ∫ w, F (S.vertex.x w)*((S.vertex.s w*(S.thin w*S.avg α i w) : ℝ) : ℂ) ∂S.law := by
    rw [← sub_eq_zero, ← X, ← FiniteMean.sub]
    congr 1; funext w; push_cast; ring
  rw [E] at U
  have sub : ex S.law S.vertex F (fun w => S.avg α i (cutBits 0 w)-S.vertex.C α w*ending (S.W w) i 0) =
      ex S.law S.vertex F (fun w => S.avg α i (cutBits 0 w))-
        ex S.law S.vertex F (fun w => S.vertex.C α w*ending (S.W w) i 0) := map_sub (ex S.law S.vertex F) _ _
  rw [sub, ← sub_sub_sub_cancel_left]
  refine (norm_sub_le_of_le U V).trans ?_
  rw [← mul_add]
  gcongr
  have w1 : 250*((S.M^4)^3*S.ν)*(S.M^4*S.ν) ≤ S.ν/S.T/2 := by scale
  have e : 0 ≤ S.ν/S.T := by positivity
  calc _ = S.deg1^i*(250*((S.M^4)^3*S.ν)*(S.M^4*S.ν)*2)+((i:ℝ)+1)*S.deg1^i*(7*(S.ν/S.T)) := by ring
    _ ≤ Q*(S.ν/S.T/2*2)+Q*(7*(S.ν/S.T)) := by
        gcongr
        · exact q i (by omega)
        · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by omega)) (by positivity)).trans (q' i hi)
    _ = _ := by ring

/-- **The recursion.** -/
theorem avg_small (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.avg α i (cutBits 0 w)-S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) i) (Q*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have B := I.bounds
  have M0 : 0 < S.M := by linarith
  obtain ⟨Q1, QM, q, q'⟩ := H.bounds
  have Q0 : 0 < Q := by linarith
  have A := H.avg_ending I α hi
  have w1 : 8*(S.ν/S.T) ≤ S.M*(S.ν/S.T)/2 := by scale
  cases i with
  | zero =>
    refine A.congr (fun w _ => ?_) (by gcongr; linarith [show 0 ≤ S.M*(S.ν/S.T) by positivity])
    simp [ending, arr, hit]
  | succ i =>
    have R := Small.sum (P := S.law) (m := S.vertex) (T := S.T) (s := antidiagonal i)
      (f := fun a w => S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) a.1*(S.W w^(a.2+1)) 0 0)
      (ε := fun _ => S.M^4*S.ν*Q*(Q*S.ν^2)) fun a ha => by
        have := mem_antidiagonal.1 ha
        refine H.closed_small I (by omega) (by positivity) fun w g => Size.mul (B.products g α).2.2.2.1 ?_
        exact (arrive_le S.deg1_one (S.sums_of_gate g) a.1).trans (q _ (by omega))
    refine (A.add R).congr (fun w _ => ?_) ?_
    · simp only [Pi.add_apply, Finset.sum_apply]
      rw [arrive_eq, Nat.sum_antidiagonal_succ', S.arrive_split]
      simp only [pow_zero, one_apply_eq, mul_one, mul_assoc, ← mul_sum]
      ring
    · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
      have c : ((i+1 : ℕ):ℝ) ≤ Q := by
        have : ((i+1 : ℕ):ℝ) ≤ k := by exact_mod_cast hi
        linarith [H.count]
      have w2 : S.M*(S.M^4*S.ν*(S.M*S.ν^2)) ≤ S.M*(S.ν/S.T)/2 := by scale
      have w3 : ((i+1 : ℕ):ℝ)*(S.M^4*S.ν*Q*(Q*S.ν^2)) ≤ Q*(S.M*(S.M^4*S.ν*(S.M*S.ν^2))) :=
        calc _ ≤ Q*(S.M^4*S.ν*Q*(Q*S.ν^2)) := mul_le_mul_of_nonneg_right c (by positivity)
          _ = Q*(Q*(S.M^4*S.ν*(Q*S.ν^2))) := by ring
          _ ≤ _ := by gcongr
      linarith [mul_le_mul_of_nonneg_left w1 Q0.le, mul_le_mul_of_nonneg_left w2 Q0.le]

/-- **The pairing.** The gated mean of C·arrive(i) is d⁻ⁱ times that of B. -/
theorem pairing (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) i-(1/S.d)^i*S.vertex.B α w)
    (((i:ℝ)*(2*Q+1)+1)*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have dp := S.dp
  induction i with
  | zero =>
    refine (I.bounds.pair_small α α).1.congr (fun w _ => ?_) ?_
    · simp [arr, hit]
    · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; scale
  | succ i ih =>
    have ih := ih (by omega)
    have a := H.arr_small I α (show i ≤ k by omega)
    have b := H.avg_small I α (show i ≤ k by omega)
    have c : |1/(S.d:ℝ)| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ d1 dp.le
    refine (a.add ((b.add ih).smul c)).congr (fun w _ => ?_) (le_of_eq (by push_cast; ring))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Walk
end SparseEdge.MicroLaw.Balance.Site
