module

public import SparseEdge.Walks.PathPairing
public import SparseEdge.Walks.Balance

@[expose] public section


/-! # First visits against a test of a combined statistic

The walk-only proof uses a site whose statistic is the sum of the
walks. Here the full and minor tests refer to the actual combined
statistic. We reuse the first-return estimates, which are independent
of that choice, and carry the integrated budget through the exchange.
-/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
variable {Γ : Type*} [Fintype Γ] {n k : ℕ} {S : Site Γ n} {Q : ℝ}

/-- Used only to invoke the walk bounds that ignore the statistic. -/
def walkOnly (S : Site Γ n) (k : ℕ) : Site Γ n := { S with
  stat := walkSum S.d S.p k (n+1)
  symm := walkSum_relabel _ _ _ _ }

structure WalkRoom (S : Site Γ n) (k : ℕ) (Q : ℝ) : Prop where
  count : (k:ℝ)+1 ≤ Q
  power : ((k:ℝ)+1)*S.deg1^(2*k+2) ≤ Q
  slack : Q^4 ≤ S.M

namespace WalkRoom
variable (H : S.WalkRoom k Q)
include H

lemma witness : (S.walkOnly k).Walk k Q where
  stat := S.walkSum_eq k
  count := H.count
  power := H.power
  slack := H.slack

lemma bounds : 1 ≤ Q ∧ Q ≤ S.M ∧ (∀ j ≤ 2*k+2, S.deg1^j ≤ Q) ∧
    ∀ j ≤ k, ((j:ℝ)+1)*S.deg1^(2*k+2) ≤ Q := H.witness.bounds

lemma Q_le : Q ≤ size n := H.witness.Q_le

lemma arr_crude {b : Sample n} (h : S.Good b) (y : Fin n → Bool) {i : ℕ} (hi : i ≤ k+1) :
    |S.arr b y i| ≤ size n^2 := H.witness.arr_crude h y hi

lemma lea_crude {b : Sample n} (h : S.Good b) (y : Fin n → Bool) {i : ℕ} (hi : i ≤ k+1) :
    |S.lea b y i| ≤ size n^2 := H.witness.lea_crude h y hi

variable (I : S.Ready)
include I

/-- **Returns do not enter the balance.** -/
lemma closed_small {j : ℕ} (hj : j ≤ k) {f : Sample (n+1) → ℝ} {A : ℝ} (A0 : 0 ≤ A)
    (hf : ∀ w, S.vertex.g w = 1 → |f w| ≤ A) :
    Small S.law S.vertex S.T (fun w => f w*(S.W w^(j+1)) 0 0) (A*(Q*S.ν^2)) := fun F L hF => by
  have L0 := hF.nonneg
  have g0 (w) : 0 ≤ S.vertex.g w := by rcases I.g01 w with g|g <;> rw [g]; exact zero_le_one
  refine (I.ex_le hF.val (u := fun w => A*(S.vertex.g w*|(S.W w^(j+1)) 0 0|))
    (fun w => mul_nonneg A0 (mul_nonneg (g0 w) (abs_nonneg _))) fun w g => ?_).trans ?_
  · rw [g, one_mul]; exact Size.mul (hf w g) le_rfl
  · rw [integral_const_mul]
    gcongr
    exact H.witness.closed_mean hj

omit I
variable (B₀ : S.bare.Inputs)
include B₀

/-- **C with the arriving walks**, as a statement about the gated means. -/
theorem arr_small (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) (i+1)-S.avg α i (cutBits 0 w)/S.d)
    ((Q+1)*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have N := S.size_large
  have M0 : 0 < S.M := by linarith
  obtain ⟨Q1, QM, q, -⟩ := H.bounds
  have E0 : 0 ≤ S.M*(S.ν/S.T) := by positivity
  refine S.small_of_bare B₀ (φ := fun b y _ => S.c α b y*S.arr b y (i+1)-S.avg α i b/S.d) (fun b h y x => ?_) α
    (A := Q*(S.M*(S.ν/S.T))) (B := 0) (by positivity) le_rfl (fun b h => ?_) ?_
  · have a : |S.avg α i b/S.d| ≤ size n := by
      rw [abs_div, abs_of_pos S.dp]
      refine (div_le_self (abs_nonneg _) d1).trans ((avg_le h α i).trans ?_)
      calc _ ≤ size n*1 := mul_le_mul ((q i (by omega)).trans H.Q_le) (by scale) (by positivity) (size_pos n).le
        _ = _ := mul_one _
    size [(S.crude h α y x).2.1, H.arr_crude h y (Nat.succ_le_succ hi), a]
    ladder N
  · have := arr_mean h α i
    mean_simp
    rw [zero_mul, add_zero]
    exact this.trans (mul_le_mul_of_nonneg_right (q i (by omega)) E0)
  · linarith [S.rest]

/-- The trace of the minor is not correlated with the arriving walks. -/
theorem arr_trace_small (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.B α w*S.arr (cutBits 0 w) (low 0 w) (i+1)) (S.M*(S.ν/S.T)) := by
  have N := S.size_large
  refine S.small_of_bare B₀ (φ := fun b y _ => S.tr α b*S.arr b y (i+1)) (fun b h y x => ?_) α (A := 0) (B := 0) le_rfl le_rfl
    (fun b h => ?_) (by linarith [S.rest])
  · size [(S.crude h α y x).2.2.1, H.arr_crude h y (Nat.succ_le_succ hi)]
    ladder N
  · have z : ∫ y, S.arr b y (i+1) ∂bitLaw (Fin n) S.p = 0 := Walk.list_mean _
    mean_simp [z]
    simp

/-- The leaving walks are not correlated with anything which depends on the minor and on the incoming list. -/
theorem lea_small (α : Idx Γ) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) : Small S.law S.vertex S.T
    (fun w => S.arr (cutBits 0 w) (low 0 w) i*S.lea (cutBits 0 w) (out 0 w).2 (j+1)*(S.vertex.C α w-S.vertex.B α w))
    (S.M*(S.ν/S.T)) := by
  have N := S.size_large
  refine S.small_of_bare B₀ (φ := fun b y x => S.arr b y i*S.lea b x.2 (j+1)*(S.c α b y-S.tr α b)) (fun b h y x => ?_) α
    (A := 0) (B := 0) le_rfl le_rfl (fun b h => ?_) (by linarith [S.rest])
  · size [(S.crude h α y x).2.2.1, (S.crude h α y x).2.1, H.arr_crude h y (hi.trans k.le_succ),
      H.lea_crude h x.2 (Nat.succ_le_succ hj)]
    ladder N
  · have z : ∫ y, S.lea b y (j+1) ∂bitLaw (Fin n) S.p = 0 := Walk.list_mean _
    mean_simp [S.fresh_snd fun y => S.lea b y (j+1), z]
    simp


omit B₀
include I

/-- The average, against the entry at the vertex 0. -/
private lemma avg_ending (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.avg α i (cutBits 0 w)-S.vertex.C α w*ending (S.W w) i 0) (Q*(8*(S.ν/S.T))) := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have q1 := S.deg1_one
  have q0 : 0 < S.deg1 := by linarith
  have B := I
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
      have : 0 ≤ S.deg1^i*((S.M^4)^3*S.ν*S.vertex.pathFirst S.T S.ν w) := by positivity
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
  have B := I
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


include B₀

/-- **The pairing.** The gated mean of C·arrive(i) is d⁻ⁱ times that of B. -/
theorem pairing (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) i-(1/S.d)^i*S.vertex.B α w)
    (((i:ℝ)*(2*Q+1)+1)*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have dp := S.dp
  induction i with
  | zero =>
    refine (I.pair_small α α).1.congr (fun w _ => ?_) ?_
    · simp [arr, hit]
    · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; scale
  | succ i ih =>
    have ih := ih (by omega)
    have a := H.arr_small B₀ α (show i ≤ k by omega)
    have b := H.avg_small I α (show i ≤ k by omega)
    have c : |1/(S.d:ℝ)| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ d1 dp.le
    refine (a.add ((b.add ih).smul c)).congr (fun w _ => ?_) (le_of_eq (by push_cast; ring))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
/-- Walks which continue after the first visit. -/
lemma onward_small (α : Idx Γ) {i m : ℕ} (h : i+m+1 ≤ k) : Small S.law S.vertex S.T
    (fun w => S.arr (cutBits 0 w) (low 0 w) i*(∑ v, (S.W w^(m+1)) 0 v)*(S.vertex.C α w-S.vertex.B α w))
    (2*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m₀, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have B := I
  have M0 : 0 < S.M := by linarith
  have q1 := S.deg1_one
  have q0 : 0 < S.deg1 := by linarith
  obtain ⟨Q1, QM, q, -⟩ := H.bounds
  have Q0 : 0 < Q := by linarith
  have a := H.lea_small B₀ α (show i ≤ k by omega) (show m ≤ k by omega)
  have R := Small.sum (P := S.law) (m := S.vertex) (T := S.T) (s := antidiagonal m)
    (f := fun a w => S.arr (cutBits 0 w) (low 0 w) i*S.lea (cutBits 0 w) (out 0 w).2 a.1*
      (S.vertex.C α w-S.vertex.B α w)*(S.W w^(a.2+1)) 0 0)
    (ε := fun _ => Q*(S.M^4*S.ν)*(Q*S.ν^2)) fun a ha => by
      have := mem_antidiagonal.1 ha
      refine H.closed_small I (by omega) (by positivity) fun w g => Size.mul ?_ (B.products g α).2.2.2.2
      have W := S.sums_of_gate g
      refine (Size.mul (arrive_le q1 W i) (leave_le q1 W a.1)).trans ?_
      rw [← pow_add]; exact q _ (by omega)
  refine (a.add R).congr (fun w _ => ?_) ?_
  · simp only [Pi.add_apply, Finset.sum_apply]
    rw [leave_eq, Nat.sum_antidiagonal_succ', S.leave_split]
    simp only [pow_zero, one_apply_eq, mul_one, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    have c : ((m+1 : ℕ):ℝ) ≤ Q := by
      have : ((m+1 : ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : m+1 ≤ k)
      linarith [H.count]
    have w2 : S.M*(S.M*(S.M^4*S.ν)*(S.M*S.ν^2)) ≤ S.M*(S.ν/S.T) := by scale
    calc _ ≤ S.M*(S.ν/S.T)+S.M*(S.M*(S.M^4*S.ν)*(S.M*S.ν^2)) := by
          gcongr
          exact c.trans QM
      _ ≤ _ := by linarith

/-- **The pairing of the walks with j+1 steps.** -/
lemma step_paired (α : Idx Γ) {j : ℕ} (h : j < k) : Small S.law S.vertex S.T
    (fun w => (∑ a ∈ antidiagonal (j+1), S.arr (cutBits 0 w) (low 0 w) a.1*∑ v, (S.W w^a.2) 0 v)*
      (S.vertex.C α w-S.vertex.B α w)-(1/S.d)^(j+1)*S.vertex.B α w) (6*Q^2*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have M0 : 0 < S.M := by linarith
  obtain ⟨Q1, QM, -⟩ := H.bounds
  have a := (H.pairing I B₀ α (i := j+1) h).sub (H.arr_trace_small B₀ α h.le)
  have R := Small.sum (P := S.law) (m := S.vertex) (T := S.T) (s := antidiagonal j)
    (f := fun a w => S.arr (cutBits 0 w) (low 0 w) a.1*(∑ v, (S.W w^(a.2+1)) 0 v)*(S.vertex.C α w-S.vertex.B α w))
    (ε := fun _ => 2*(S.M*(S.ν/S.T))) fun a ha => H.onward_small I B₀ α (by have := mem_antidiagonal.1 ha; omega)
  refine (a.add R).congr (fun w _ => ?_) ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have one : ∑ v, (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 v = 1 := by simp [Matrix.one_apply]
    rw [Nat.sum_antidiagonal_succ', add_mul, sum_mul, pow_zero, one]
    ring
  · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    have c : ((j+1 : ℕ):ℝ) ≤ Q-1 := by
      have : ((j+1 : ℕ):ℝ) ≤ k := by exact_mod_cast h
      linarith [H.count]
    have E0 : 0 ≤ S.M*(S.ν/S.T) := by positivity
    generalize S.M*(S.ν/S.T) = E at E0 ⊢
    calc _ = (((j+1 : ℕ):ℝ)*(2*Q+3)+2)*E := by ring
      _ ≤ ((Q-1)*(2*Q+3)+2)*E := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) E0


end WalkRoom
end SparseEdge.MicroLaw.Balance.Site
