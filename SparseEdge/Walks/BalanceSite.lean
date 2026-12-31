module

public import SparseEdge.Balance.Close
public import SparseEdge.Walks.BalancePassage

@[expose] public section


/-! # The walk sum as the statistic of the balance

For a `Site` put W = (A-p)/d, for the full matrix and for the minor. The walk sum is ν²∑_{j=1}^k 1ᵀWʲ1. It is the
statistic of the site in the assumption `Walk S k`. The assumption also contains a number Q which is larger than k and
than all powers of the degrees that occur, while Q⁴ is still below the slack M.

Below the cutoff all degrees are bounded, so the absolute row and column sums of W are at most `S.deg1`. By the
decomposition at the first visit (`Passage`) the increment of the walk sum is ν² times

    ∑_{i+m=j} arrive(i)·leaveAll(m),

and it is at most Q²ν² (`Walk.step`). Here arrive(i) depends on the minor and on the incoming list only. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The centered adjacency matrix divided by d. -/
def W {m : ℕ} (b : Sample m) : Matrix (Fin m) (Fin m) ℝ := .of fun i j => centerBit S.d S.p (b i j)/√S.d
/-- A list of the vertex as a row or a column of this matrix. -/
def list (y : Fin n → Bool) (l : Fin n) : ℝ := centerBit S.d S.p (y l)/√S.d
/-- The bound for the absolute sums of rows and columns. -/
def deg1 : ℝ := S.l+1+S.d

/-- Walks which arrive at the vertex for the first time after i steps. They depend on the incoming list. -/
def arr (b : Sample n) (y : Fin n → Bool) : ℕ → ℝ := hit 1 (fun _ => 1) (S.W b) (S.list y)
/-- Walks which leave the vertex and do not return. They depend on the outgoing list. -/
def lea (b : Sample n) (x : Fin n → Bool) : ℕ → ℝ := hit 1 (fun _ => 1) (S.W b)ᵀ (S.list x)

/-- The statistic is the walk sum, and the slack is larger than all powers of the degrees. -/
structure Walk (k : ℕ) (Q : ℝ) : Prop where
  stat : ∀ {m : ℕ} (b : Sample m), S.stat b = S.ν^2*∑ j ∈ range k, Walks.total (S.W b^(j+1))
  count : (k:ℝ)+1 ≤ Q
  power : ((k:ℝ)+1)*S.deg1^(2*k+2) ≤ Q
  slack : Q^4 ≤ S.M

/-! ### Bounds for the degrees -/

/-- The cap of the degrees is positive. -/
lemma deg1_one : 1 ≤ S.deg1 := by
  have h : 2*exp (2*S.d-S.l) ≤ 1 := by
    refine le_trans ?_ S.tail
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [S.size_large]))
  have : 2*S.d-S.l < 0 := by
    by_contra q
    linarith [one_le_exp (not_lt.1 q)]
  unfold deg1
  linarith [S.deg]

/-- The entries are smaller than those of the normalized matrix, and bounded. -/
lemma W_le (b : Bool) : |centerBit S.d S.p b/√S.d| ≤ |centerBit S.d S.p b| ∧ |centerBit S.d S.p b/√S.d| ≤ 1 := by
  have r : 1 ≤ √S.d := one_le_sqrt.2 S.deg.le
  have a : |centerBit S.d S.p b/√S.d| ≤ |centerBit S.d S.p b| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < √S.d)]; exact div_le_self (abs_nonneg _) r
  exact ⟨a, a.trans (bit_le (p := S.p) S.deg b).2⟩

/-- The absolute sum of a list is at most its degree plus d, and at most the size. -/
lemma list_sum {m : ℕ} (hm : m ≤ n+1) (y : Fin m → Bool) :
    ∑ l, |centerBit S.d S.p (y l)/√S.d| ≤ listDeg y+S.d ∧ ∑ l, |centerBit S.d S.p (y l)/√S.d| ≤ m := by
  have h : m*S.p.val ≤ S.d := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ S.p.2.1) S.mean_le.1
    unfold size; exact_mod_cast hm
  obtain ⟨a, b⟩ := wt_le (p := S.p) S.deg h y
  have c : ∑ l, |centerBit S.d S.p (y l)/√S.d| ≤ wt S.d S.p y := sum_le_sum fun l _ => (S.W_le _).1
  exact ⟨c.trans a, c.trans b⟩

/-- The absolute sums of a matrix with bounded degrees. -/
lemma sums_of_thin {m : ℕ} (hm : m ≤ n+1) {b : Sample m} (h : Thin b (S.l+1)) : Sums S.deg1 (S.W b) :=
  ⟨fun i => (S.list_sum hm (b i)).1.trans (by unfold deg1; linarith [(h i).1]),
    fun j => (S.list_sum hm fun i => b i j).1.trans (by unfold deg1; linarith [(h j).2])⟩

/-- A good minor. -/
lemma sums_good {b : Sample n} (h : S.Good b) : Sums S.deg1 (S.W b) :=
  S.sums_of_thin n.le_succ fun i => ⟨(h.2.2 i).1.trans (by linarith), (h.2.2 i).2.trans (by linarith)⟩

/-- The degree of a list which is read together with the vertex 0. -/
lemma listDeg_succ (y : Fin (n+1) → Bool) :
    listDeg y ≤ 1+listDeg fun l => y ((0 : Fin (n+1)).succAbove l) := by
  unfold listDeg
  rw [Fin.sum_univ_succAbove _ 0]
  gcongr
  split <;> norm_num

/-- Below the cutoff the full matrix has bounded degrees. -/
lemma thin_of_gate {w : Sample (n+1)} (g : S.vertex.g w = 1) : Thin w (S.l+1) := by
  obtain ⟨h, y, x⟩ := S.good_of_gate g
  intro i
  refine ⟨(listDeg_succ _).trans ?_, (listDeg_succ _).trans ?_⟩ <;> rw [add_comm (1:ℝ)] <;> gcongr <;>
    refine Fin.succAboveCases 0 ?_ (fun k => ?_) i
  exacts [x, (h.2.2 k).1, y, (h.2.2 k).2]

/-- Below the cutoff the full matrix has bounded sums. -/
lemma sums_of_gate {w : Sample (n+1)} (g : S.vertex.g w = 1) : Sums S.deg1 (S.W w) :=
  S.sums_of_thin le_rfl (S.thin_of_gate g)

/-! ### The parts of the full matrix -/

lemma minor_eq (w : Sample (n+1)) : minor (S.W w) = S.W (cutBits 0 w) := rfl
lemma arrive_split (w : Sample (n+1)) : arrive (S.W w) = S.arr (cutBits 0 w) (low 0 w) := rfl
lemma leave_split (w : Sample (n+1)) : leave (S.W w) = S.lea (cutBits 0 w) (out 0 w).2 := rfl
/-- A relabelling of the sample relabels the matrix. -/
lemma W_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m) : S.W (relabel σ b) = (S.W b).submatrix σ σ := rfl

/-! ### The increment of the statistic -/

variable {S} {k : ℕ} {Q : ℝ}

namespace Walk
variable (H : S.Walk k Q)
include H

/-- The number Q dominates all powers of the degrees which occur. -/
lemma bounds : 1 ≤ Q ∧ Q ≤ S.M ∧ (∀ j ≤ 2*k+2, S.deg1^j ≤ Q) ∧ ∀ j ≤ k, ((j:ℝ)+1)*S.deg1^(2*k+2) ≤ Q := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have Q1 : 1 ≤ Q := by linarith [H.count]
  have q := S.deg1_one
  refine ⟨Q1, (le_self_pow₀ Q1 (by decide)).trans H.slack, fun j hj => ?_, fun j hj => ?_⟩
  · refine le_trans ((pow_le_pow_right₀ q hj).trans ?_) H.power
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · refine le_trans ?_ H.power
    gcongr

/-- The increment as a sum over the first visit. -/
lemma sub (w : Sample (n+1)) : S.stat w-S.stat (cutBits 0 w) =
    S.ν^2*∑ j ∈ range k, ∑ a ∈ antidiagonal (j+1), S.arr (cutBits 0 w) (low 0 w) a.1*∑ v, (S.W w^a.2) 0 v := by
  rw [H.stat, H.stat, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [total_pow, S.minor_eq, S.arrive_split, add_sub_cancel_left]

/-- **The increment below the cutoff.** -/
lemma step (w : Sample (n+1)) (g : S.vertex.g w = 1) : |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2 := by
  obtain ⟨Q1, QM, q, -⟩ := H.bounds
  have s := S.sums_of_gate g
  have d1 := S.deg1_one
  have p := S.νp
  have M1 : 1 ≤ S.M := by linarith [S.M_large.1]
  have one (j) (hj : j ∈ range k) : |∑ a ∈ antidiagonal (j+1), S.arr (cutBits 0 w) (low 0 w) a.1*∑ v, (S.W w^a.2) 0 v| ≤
      Q*Q := by
    have hj := mem_range.1 hj
    calc _ ≤ ∑ a ∈ antidiagonal (j+1), Q := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
          refine (Size.mul (arrive_le d1 s a.1)
            ((abs_sum_le_sum_abs _ _).trans ((s.pow (by linarith) a.2).1 0))).trans ?_
          rw [← pow_add, mem_antidiagonal.1 ha]
          exact q _ (by omega)
      _ = ((j:ℝ)+2)*Q := by rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          gcongr
          have : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
          linarith [H.count]
  rw [H.sub, abs_mul, abs_of_pos (by positivity : 0 < S.ν^2), mul_comm]
  gcongr
  calc _ ≤ ∑ j ∈ range k, Q*Q := (abs_sum_le_sum_abs _ _).trans (sum_le_sum one)
    _ = k*(Q*Q) := by simp
    _ ≤ Q*(Q*Q) := by gcongr; linarith [H.count]
    _ ≤ S.M^4 := by
        calc _ = Q^3*1 := by ring
          _ ≤ S.M^3*S.M := by gcongr
          _ = _ := by ring

end Walk
end SparseEdge.MicroLaw.Balance.Site
