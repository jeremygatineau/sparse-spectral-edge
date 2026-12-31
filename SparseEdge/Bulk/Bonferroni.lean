module

public import SparseEdge.Bulk.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section


/-! # Bonferroni inequalities for finite point configurations -/

noncomputable section
open Finset
namespace SparseEdge.Bulk
open Assembly

/-- Signed elementary symmetric sum. The multiset powerset counts selections
of distinct occurrences, including those with coincident locations. -/
def fterm (f : ℂ → ℝ) (k : ℕ) (Z : Multiset ℂ) : ℝ :=
  (Z.map (factor f)).esymm k

@[simp] theorem fterm_zero (f : ℂ → ℝ) (Z : Multiset ℂ) : fterm f 0 Z = 1 := by
  simp [fterm]

theorem fterm_cons (f : ℂ → ℝ) (k : ℕ) (z : ℂ) (Z : Multiset ℂ) :
    fterm f (k + 1) (z ::ₘ Z) = fterm f (k + 1) Z + factor f z * fterm f k Z := by
  simp only [fterm, Multiset.map_cons, Multiset.esymm, Multiset.powersetCard_cons,
    Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
    Multiset.prod_cons, Multiset.sum_map_mul_left]

private theorem trunc_cons (f : ℂ → ℝ) (m : ℕ) (z : ℂ) (Z : Multiset ℂ) :
    (∑ k ∈ range (m + 1), fterm f k (z ::ₘ Z)) =
      (∑ k ∈ range (m + 1), fterm f k Z) + factor f z * ∑ k ∈ range m, fterm f k Z := by
  rw [sum_range_succ', sum_range_succ']
  simp only [fterm_zero, fterm_cons, sum_add_distrib, ← mul_sum]
  ring

/-- Truncating after an odd degree gives a lower bound, after an even
degree an upper bound. At length zero the lower bound is just positivity. -/
theorem bonferroni {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (Z : Multiset ℂ) (m : ℕ) :
    (∑ k ∈ range (2 * m), fterm f k Z) ≤ laplace f Z ∧
      laplace f Z ≤ ∑ k ∈ range (2 * m + 1), fterm f k Z := by
  induction Z using Multiset.induction_on generalizing m with
  | empty =>
    have h (k : ℕ) : fterm f (k + 1) 0 = 0 :=
      Multiset.esymm_of_card_lt (by simp)
    have hs (r : ℕ) : (∑ k ∈ range (r + 1), fterm f k 0) = 1 := by
      rw [sum_range_succ']
      simp [h]
    rw [hs]
    cases m with
    | zero => simp [laplace, statistic]
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, hs]
      simp [laplace, statistic]
  | cons z Z ih =>
    have hn : factor f z ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z)))
    have he : laplace f (z ::ₘ Z) = laplace f Z + factor f z * laplace f Z := by
      simp only [laplace, statistic, Multiset.map_cons, Multiset.sum_cons, neg_add,
        Real.exp_add, factor]
      ring
    constructor
    · cases m with
      | zero => simpa [laplace] using (Real.exp_pos (-statistic f (z ::ₘ Z))).le
      | succ m =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, trunc_cons, he]
        exact add_le_add (by simpa [Nat.mul_succ, Nat.add_assoc] using (ih (m + 1)).1)
          (mul_le_mul_of_nonpos_left (ih m).2 hn)
    · rw [trunc_cons, he]
      exact add_le_add (ih m).2 (mul_le_mul_of_nonpos_left (ih m).1 hn)

end SparseEdge.Bulk
