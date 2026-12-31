module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import SparseEdge.Walks.Statistic

@[expose] public section


/-! # Walks sorted by their first visit to a vertex

Let W be a real matrix on n+1 vertices, B its minor without the vertex 0, c and r the column and the row of the vertex
0. A walk of length j either avoids 0, or it arrives at 0 for the first time after i steps and then continues freely.
In terms of powers of matrices (`passage`), for every row vector u with restriction u' to the minor,

    (uWʲ)ᵥ = (u'Bʲ)ᵥ + ∑_{i+m=j} hit(i)·(Wᵐ)₀ᵥ,   hit(0) = u₀,  hit(i+1) = u'Bⁱc.

This one identity gives everything needed about returns: the change of the number of walks under deletion
(`total_pow`), the walks which end at 0 (`arrive_eq`) or start there (`leave_eq`), and the closed walks at 0
(`closed_eq`). All bounds follow from a bound q for the absolute row and column sums (`Sums`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Walks.Passage

variable {n : ℕ}

/-! ### Absolute row and column sums -/

/-- The absolute sums of all rows and columns are at most q. -/
def Sums (q : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop := (∀ i, ∑ j, |W i j| ≤ q) ∧ ∀ j, ∑ i, |W i j| ≤ q

namespace Sums
variable {q q' : ℝ} {W V : Matrix (Fin n) (Fin n) ℝ}

lemma transpose (h : Sums q W) : Sums q Wᵀ := ⟨h.2, h.1⟩

lemma one : Sums 1 (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor <;> intro i <;> simp [Matrix.one_apply, apply_ite abs]

/-- The sum over a row of a product. -/
private lemma row_mul (h : ∀ i, ∑ j, |W i j| ≤ q) (k : ∀ i, ∑ j, |V i j| ≤ q') (i : Fin n) (q0 : 0 ≤ q') :
    ∑ j, |(W*V) i j| ≤ q*q' := by
  calc _ ≤ ∑ j, ∑ l, |W i l| *|V l j| := sum_le_sum fun j _ => by
        rw [Matrix.mul_apply]; refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun l _ => abs_mul _ _)
    _ = ∑ l, |W i l| *∑ j, |V l j| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ l, |W i l| *q' := by gcongr with l; exact k l
    _ ≤ _ := by rw [← sum_mul]; gcongr; exact h i

lemma mul (h : Sums q W) (k : Sums q' V) (q0 : 0 ≤ q) (q1 : 0 ≤ q') : Sums (q*q') (W*V) := by
  refine ⟨fun i => row_mul h.1 k.1 i q1, fun j => ?_⟩
  have := row_mul (W := Vᵀ) (V := Wᵀ) k.2 h.2 j q0
  rw [← transpose_mul] at this
  exact this.trans_eq (mul_comm _ _)

lemma pow (h : Sums q W) (q0 : 0 ≤ q) (m : ℕ) : Sums (q^m) (W^m) := by
  induction m with
  | zero => simpa using one
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h (by positivity) q0

lemma entry (h : Sums q W) (i j : Fin n) : |W i j| ≤ q :=
  (single_le_sum (f := fun j => |W i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (h.1 i)

/-- A bounded row vector. -/
lemma vecMul_le (h : Sums q W) {u : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) (hu : ∀ i, |u i| ≤ a) (l : Fin n) :
    |(u ᵥ* W) l| ≤ a*q := by
  calc _ ≤ ∑ i, |u i| *|W i l| := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ i, a*|W i l| := by gcongr with i; exact hu i
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact h.2 l

/-- The absolute sum of a row vector. -/
lemma vecMul_sum (h : Sums q W) {u : Fin n → ℝ} {a : ℝ} (q0 : 0 ≤ q) (hu : ∑ i, |u i| ≤ a) :
    ∑ l, |(u ᵥ* W) l| ≤ a*q := by
  calc _ ≤ ∑ l, ∑ i, |u i| *|W i l| := sum_le_sum fun l _ =>
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ = ∑ i, |u i| *∑ l, |W i l| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i, |u i| *q := by gcongr with i; exact h.1 i
    _ ≤ _ := by rw [← sum_mul]; gcongr

end Sums

/-! ### The first visit -/

/-- The walks which arrive at the deleted vertex for the first time after i steps, with initial weights u₀ at the vertex
and u at the others. -/
def hit (u₀ : ℝ) (u : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : ℕ → ℝ
  | 0 => u₀
  | i+1 => ∑ l, (u ᵥ* B^i) l*c l

/-- Without the vertex 0. -/
def minor (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  W.submatrix (0 : Fin (n+1)).succAbove (0 : Fin (n+1)).succAbove
/-- The column of the vertex 0. -/
def column (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (l : Fin n) : ℝ := W ((0 : Fin (n+1)).succAbove l) 0
/-- The row of the vertex 0. -/
def row (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (l : Fin n) : ℝ := W 0 ((0 : Fin (n+1)).succAbove l)

variable (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)

/-- **Decomposition by the first visit to 0**, at the vertex 0 and at the others. -/
theorem passage (u : Fin (n+1) → ℝ) (j : ℕ) :
    let h := hit (u 0) (fun l => u ((0 : Fin (n+1)).succAbove l)) (minor W) (column W)
    (u ᵥ* W^j) 0 = ∑ a ∈ antidiagonal j, h a.1*(W^a.2) 0 0 ∧
    ∀ k, (u ᵥ* W^j) ((0 : Fin (n+1)).succAbove k) = ((fun l => u ((0 : Fin (n+1)).succAbove l)) ᵥ* minor W^j) k+
      ∑ a ∈ antidiagonal j, h a.1*(W^a.2) 0 ((0 : Fin (n+1)).succAbove k) := by
  intro h
  induction j with
  | zero => simp [h, hit, Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]
  | succ j ih =>
    obtain ⟨i0, i1⟩ := ih
    -- one more step from the decomposition at j
    have step (v : Fin (n+1)) : (u ᵥ* W^(j+1)) v = ∑ l, ((fun l => u ((0 : Fin (n+1)).succAbove l)) ᵥ* minor W^j) l*
        W ((0 : Fin (n+1)).succAbove l) v+∑ a ∈ antidiagonal j, h a.1*(W^(a.2+1)) 0 v := by
      have e : (u ᵥ* W^(j+1)) v = ∑ w, (u ᵥ* W^j) w*W w v := by rw [pow_succ, ← vecMul_vecMul]; rfl
      rw [e, Fin.sum_univ_succAbove _ 0, i0]
      simp only [i1, add_mul, sum_add_distrib, sum_mul]
      rw [sum_comm (s := univ), add_left_comm, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_succAbove _ 0, mul_add, mul_sum]
      simp only [mul_assoc]
    constructor
    · rw [step, Nat.sum_antidiagonal_succ']
      simp [h, hit, column]
    · intro k
      rw [step, Nat.sum_antidiagonal_succ', pow_succ (minor W), ← vecMul_vecMul]
      simp only [pow_zero, Matrix.one_apply_ne (Fin.succAbove_ne 0 k).symm, mul_zero, zero_add]
      rfl

/-! ### The four applications -/

/-- Walks which arrive at 0 for the first time after i steps. -/
def arrive : ℕ → ℝ := hit 1 (fun _ => 1) (minor W) (column W)
/-- Walks which start at 0 and do not return. -/
def leave : ℕ → ℝ := hit 1 (fun _ => 1) (minor W)ᵀ (row W)
/-- Closed walks at 0 without a return in between, one step longer than the argument. -/
def loop : ℕ → ℝ := hit (W 0 0) (row W) (minor W) (column W)

/-- The number of walks of length j which end at v. -/
def ending (W : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (v : Fin n) : ℝ := ((fun _ => (1:ℝ)) ᵥ* W^j) v

/-- Walks which end at 0. -/
lemma arrive_eq (j : ℕ) : ending W j 0 = ∑ a ∈ antidiagonal j, arrive W a.1*(W^a.2) 0 0 := (passage W _ j).1

/-- Walks which end at another vertex. -/
lemma ending_eq (j : ℕ) (k : Fin n) : ending W j ((0 : Fin (n+1)).succAbove k) = ending (minor W) j k+
    ∑ a ∈ antidiagonal j, arrive W a.1*(W^a.2) 0 ((0 : Fin (n+1)).succAbove k) := (passage W _ j).2 k

lemma total_ending (W : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : total (W^j) = ∑ v, ending W j v := by
  simp only [total, ending, vecMul, dotProduct, one_mul]; exact sum_comm

/-- **The number of walks after deletion.** -/
theorem total_pow (j : ℕ) : total (W^j) = total (minor W^j)+∑ a ∈ antidiagonal j, arrive W a.1*∑ v, (W^a.2) 0 v := by
  rw [total_ending, total_ending, Fin.sum_univ_succAbove _ 0, arrive_eq]
  simp only [ending_eq, sum_add_distrib]
  rw [sum_comm (s := univ), add_left_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succAbove _ 0, mul_add, mul_sum]

/-- Walks which start at 0. -/
theorem leave_eq (j : ℕ) : ∑ v, (W^j) 0 v = ∑ a ∈ antidiagonal j, leave W a.1*(W^a.2) 0 0 := by
  have h := arrive_eq Wᵀ j
  simp only [ending, vecMul, dotProduct, one_mul, ← transpose_pow, transpose_apply] at h
  exact h

/-- Closed walks at 0. -/
theorem closed_eq (j : ℕ) : (W^(j+1)) 0 0 = ∑ a ∈ antidiagonal j, loop W a.1*(W^a.2) 0 0 := by
  rw [← show (W 0 ᵥ* W^j) 0 = ∑ a ∈ antidiagonal j, loop W a.1*(W^a.2) 0 0 from (passage W (W 0) j).1, pow_succ',
    Matrix.mul_apply]
  rfl

/-! ### Relabelling -/

lemma pow_relabel (σ : Equiv.Perm (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (W.submatrix σ σ)^j = (W^j).submatrix σ σ := (map_pow (reindexAlgEquiv ℝ ℝ σ.symm) W j).symm

lemma ending_relabel (σ : Equiv.Perm (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (v : Fin n) :
    ending (W.submatrix σ σ) j v = ending W j (σ v) := by
  simp only [ending, vecMul, dotProduct, one_mul, pow_relabel, submatrix_apply]
  exact Equiv.sum_comp σ fun i => (W^j) i (σ v)

lemma total_relabel (σ : Equiv.Perm (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    total ((W.submatrix σ σ)^j) = total (W^j) := by
  simp only [total_ending, ending_relabel]
  exact Equiv.sum_comp σ _

/-! ### Bounds -/

/-- The number of walks which end at a vertex. -/
lemma ending_le {q : ℝ} {W : Matrix (Fin n) (Fin n) ℝ} (q0 : 0 ≤ q) (h : Sums q W) (j : ℕ) (v : Fin n) :
    |ending W j v| ≤ q^j :=
  ((h.pow q0 j).vecMul_le zero_le_one (fun _ => by simp) v).trans_eq (one_mul _)

section bounds
variable {W} {q : ℝ} (q1 : 1 ≤ q) (h : Sums q W)
include q1 h

omit q1 in
/-- The minor and the lists at 0. -/
lemma sums_parts : Sums q (minor W) ∧ ∑ l, |column W l| ≤ q ∧ ∑ l, |row W l| ≤ q := by
  have r (i) : ∑ l, |W i ((0 : Fin (n+1)).succAbove l)| ≤ q := by
    have := h.1 i
    rw [Fin.sum_univ_succAbove _ 0] at this
    linarith [abs_nonneg (W i 0)]
  have c (j) : ∑ l, |W ((0 : Fin (n+1)).succAbove l) j| ≤ q := by
    have := h.2 j
    rw [Fin.sum_univ_succAbove _ 0] at this
    linarith [abs_nonneg (W 0 j)]
  exact ⟨⟨fun i => r _, fun j => c _⟩, c 0, r 0⟩

omit h in
/-- The first visit is bounded if the list is. -/
lemma hit_le {B : Matrix (Fin n) (Fin n) ℝ} (hB : Sums q B) {c : Fin n → ℝ} (hc : ∑ l, |c l| ≤ q) (i : ℕ) :
    |hit 1 (fun _ => 1) B c i| ≤ q^i := by
  cases i with
  | zero => simp [hit]
  | succ i =>
    calc _ ≤ ∑ l, |((fun _ => (1:ℝ)) ᵥ* B^i) l| *|c l| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ l, 1*q^i*|c l| := by
          gcongr with l; exact (hB.pow (by linarith) i).vecMul_le zero_le_one (fun _ => by simp) l
      _ ≤ _ := by rw [← mul_sum, one_mul, pow_succ]; gcongr

lemma arrive_le (i : ℕ) : |arrive W i| ≤ q^i := hit_le q1 (sums_parts h).1 (sums_parts h).2.1 i
lemma leave_le (i : ℕ) : |leave W i| ≤ q^i := hit_le q1 (sums_parts h).1.transpose (sums_parts h).2.2 i

/-- The numbers of walks which end at the other vertices change by O(1) in total. -/
lemma ending_change (j : ℕ) :
    ∑ k, |ending W j ((0 : Fin (n+1)).succAbove k)-ending (minor W) j k| ≤ (j+1)*q^j := by
  have q0 : 0 ≤ q := by linarith
  calc _ ≤ ∑ k, ∑ a ∈ antidiagonal j, q^a.1*|(W^a.2) 0 ((0 : Fin (n+1)).succAbove k)| := by
        refine sum_le_sum fun k _ => ?_
        rw [ending_eq, add_sub_cancel_left]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [abs_mul]; gcongr; exact arrive_le q1 h _
    _ = ∑ a ∈ antidiagonal j, q^a.1*∑ k, |row (W^a.2) k| := by rw [sum_comm]; simp only [mul_sum]; rfl
    _ ≤ ∑ a ∈ antidiagonal j, q^j := by
        refine sum_le_sum fun a ha => ?_
        rw [← mem_antidiagonal.1 ha, pow_add]
        gcongr
        exact (sums_parts (h.pow q0 a.2)).2.2
    _ = _ := by simp

/-- Closed walks are controlled by the first returns. -/
lemma closed_le (j : ℕ) : |(W^(j+1)) 0 0| ≤ q^j*∑ i ∈ range (j+1), |loop W i| := by
  have q0 : 0 ≤ q := by linarith
  rw [closed_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i m => loop W i*(W^m) 0 0) j, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  gcongr
  exact ((h.pow q0 _).entry 0 0).trans (pow_le_pow_right₀ q1 (Nat.sub_le _ _))

end bounds
end SparseEdge.Walks.Passage
