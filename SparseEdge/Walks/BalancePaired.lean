module

public import SparseEdge.Walks.BalanceRecursion

@[expose] public section


/-! # The pairing of the walk sum with the traces

The increment of the walk sum is ν² times a sum over the walks of j+1 ≤ k steps through the deleted vertex. A walk
arrives i times, leaves m times, or returns. It is multiplied by C-B, and three cases occur.

* The walk ends at the vertex and does not return. By `pairing` this gives d⁻⁽ʲ⁺¹⁾B, up to the centered term B·arrive.
* The walk goes on after the visit and does not return. The leaving part is centered given the rest (`lea_small`).
* The walk returns. This is rare (`closed_small`).

So the walk sum has the pairing ρ = ∑_{j=1}^k d⁻ʲ, the number `walkVar d k` (`walk_paired`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site.Walk
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n} {k : ℕ} {Q : ℝ} (H : S.Walk k Q) (I : S.Inputs)
include H I

/-- Walks which continue after the first visit. -/
lemma onward_small (α : Idx Γ) {i m : ℕ} (h : i+m+1 ≤ k) : Small S.law S.vertex S.T
    (fun w => S.arr (cutBits 0 w) (low 0 w) i*(∑ v, (S.W w^(m+1)) 0 v)*(S.vertex.C α w-S.vertex.B α w))
    (2*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m₀, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have B := I.bounds
  have M0 : 0 < S.M := by linarith
  have q1 := S.deg1_one
  have q0 : 0 < S.deg1 := by linarith
  obtain ⟨Q1, QM, q, -⟩ := H.bounds
  have Q0 : 0 < Q := by linarith
  have a := H.lea_small I α (show i ≤ k by omega) (show m ≤ k by omega)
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
  have a := (H.pairing I α (i := j+1) h).sub (H.arr_trace_small I α h.le)
  have R := Small.sum (P := S.law) (m := S.vertex) (T := S.T) (s := antidiagonal j)
    (f := fun a w => S.arr (cutBits 0 w) (low 0 w) a.1*(∑ v, (S.W w^(a.2+1)) 0 v)*(S.vertex.C α w-S.vertex.B α w))
    (ε := fun _ => 2*(S.M*(S.ν/S.T))) fun a ha => H.onward_small I α (by have := mem_antidiagonal.1 ha; omega)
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

/-- **The pairing of the walk sum.** -/
theorem walk_paired : Paired S.law S.vertex S.T S.ν (S.M^4) (walkVar S.d k) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have M0 : 0 < S.M := by linarith
  obtain ⟨Q1, QM, -⟩ := H.bounds
  intro α
  have R := (Small.sum (P := S.law) (m := S.vertex) (T := S.T) (s := range k) (ε := fun _ => 6*Q^2*(S.M*(S.ν/S.T)))
    fun j hj => H.step_paired I α (mem_range.1 hj)).smul (c := S.ν^2) (abs_of_pos (by positivity)).le
  refine R.congr (fun w _ => ?_) ?_
  · have e := H.sub w
    change (S.vertex.x w).2-(S.vertex.y w).2 = _ at e
    rw [e]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_sub_distrib, ← sum_mul, walkVar]
    ring
  · rw [sum_const, card_range, nsmul_eq_mul]
    have c : (k:ℝ) ≤ Q := by linarith [H.count]
    have w1 : 6*Q^3 ≤ S.M^3 := by
      have : Q^3 ≤ Q^4 := pow_le_pow_right₀ Q1 (by decide)
      nlinarith [H.slack, pow_le_pow_left₀ (by norm_num) m 2]
    have e : 0 ≤ S.ν^2*(S.M*(S.ν/S.T)) := by positivity
    calc _ ≤ S.ν^2*(Q*(6*Q^2*(S.M*(S.ν/S.T)))) := by gcongr
      _ = 6*Q^3*(S.ν^2*(S.M*(S.ν/S.T))) := by ring
      _ ≤ S.M^3*(S.ν^2*(S.M*(S.ν/S.T))) := by gcongr
      _ = _ := by ring

end SparseEdge.MicroLaw.Balance.Site.Walk
