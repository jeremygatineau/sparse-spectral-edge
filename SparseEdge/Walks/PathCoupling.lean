module

public import SparseEdge.Walks.Moment
public import SparseEdge.Walks.LimitPair

@[expose] public section


/-! # Simple path coefficients and their uniform tail bound -/
open Finset MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues MicroLaw.Drift

variable {n : ℕ} {d : ℝ}

def scale (d : ℝ) (n j : ℕ) : ℝ := √n / ((n:ℝ)*d^(j+1))

def coeff (d : ℝ) (p : unitInterval) (j : ℕ) (A : Sample n) : ℝ :=
  scale d n j * simpleTotal p (j+1) A

def partialSum (d : ℝ) (p : unitInterval) (k : ℕ) (A : Sample n) : ℝ :=
  ∑ j ∈ range k, coeff d p j A

def Z (d : ℝ) (p : unitInterval) (A : Sample n) : ℝ := partialSum d p n A

lemma absent (p : unitInterval) {j : ℕ} (h : n ≤ j+1) (A : Sample n) :
    coeff d p j A = 0 := by
  unfold coeff simpleTotal
  rw [sum_eq_zero, mul_zero]
  intro v hv
  have := Fintype.card_le_of_injective v (mem_filter.mp hv).2
  simp only [Fintype.card_fin] at this
  omega

lemma stabilize (p : unitInterval) {k : ℕ} (hk : n ≤ k) (A : Sample n) :
    partialSum d p k A = Z d p A := by
  symm
  exact sum_subset (range_mono hk) fun j _ hj => absent p (by simp at hj; omega) A

lemma term_bound (hd : 0 < d) (p : unitInterval) (hp : (p:ℝ) ≤ d/n) (j : ℕ) :
    scale d n j ^ 2 * (n.descFactorial (j+2)*(p*(1-p))^(j+1)) ≤ (1/d)^(j+1) := by
  by_cases hn : n = 0
  · simp [hn, scale]; positivity
  have pn := p.2.1
  have po := p.2.2
  have b : (p:ℝ)*(1-p) ≤ d/n := (mul_le_of_le_one_right pn (by linarith)).trans hp
  calc
    _ ≤ scale d n j ^ 2 * ((n:ℝ)^(j+2)*(d/n)^(j+1)) := by
      have : 0 ≤ 1-(p:ℝ) := by linarith
      gcongr
      exact_mod_cast Nat.descFactorial_le_pow n (j+2)
    _ = _ := by
      rw [scale, div_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, pow_succ _ (j+1)]
      field_simp
      ring

theorem tail (hd : 1 < d) (p : unitInterval) (hp : (p:ℝ) ≤ d/n) (k : ℕ) :
    ∫ A, (Z d p A - partialSum d p k A)^2 ∂bernoulliMatrix n p ≤ (1/d)^k/(d-1) := by
  have d0 : 0 < d := by linarith
  let m := max n k
  let c := fun j => if j < k then 0 else scale d n j
  have split (A : Sample n) : Z d p A - partialSum d p k A =
      ∑ j ∈ range m, c j * simpleTotal p (j+1) A := by
    rw [← stabilize p (le_max_left n k), partialSum, partialSum, ← sum_range_add_sum_Ico _ (le_max_right n k),
      add_sub_cancel_left, ← sum_range_add_sum_Ico _ (le_max_right n k),
      sum_eq_zero (s := range k) (f := fun j => c j * simpleTotal p (j+1) A)
        (fun j hj => by simp [c, mem_range.mp hj]), zero_add]
    exact sum_congr rfl fun j hj => by simp [c, not_lt.mpr (mem_Ico.mp hj).1, coeff]
  simp_rw [split]
  rw [simple_second_moment, ← sum_range_add_sum_Ico _ (le_max_right n k),
    sum_eq_zero (s := range k) (fun j hj => by simp [c, mem_range.mp hj]), zero_add]
  calc
    _ ≤ ∑ j ∈ Ico k m, (1/d)^(j+1) := sum_le_sum fun j hj => by
      simp only [c, ite_eq_right (not_lt.mpr (mem_Ico.mp hj).1)]
      exact term_bound d0 p hp j
    _ ≤ _ := by
      have h := walkVar_gap hd m
      rw [walkVar, ← sum_range_add_sum_Ico _ (le_max_right n k), ← walkVar] at h
      have dm : 0 < d-1 := by linarith
      have : 0 ≤ (1/d)^m/(d-1) := by positivity
      linarith [walkVar_gap hd k]

theorem second (hd : 1 < d) (p : unitInterval) (hp : (p:ℝ) ≤ d/n) :
    ∫ A, (Z d p A)^2 ∂bernoulliMatrix n p ≤ 1/(d-1) := by
  simpa [partialSum] using tail hd p hp 0

theorem tilted_second (hd : 1 < d) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ A, (Z d (tilt d s n) A)^2 ∂bernoulliMatrix n (tilt d s n) ≤ 1/(d-1) := by
  have d0 : 0 < d := by linarith
  apply second hd
  by_cases hn : d ≤ n
  · exact tilt_le d0 hn hs
  · simp [tilt, hn]; positivity

end SparseEdge.Walks.PathCoupling
