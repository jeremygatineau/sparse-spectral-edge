module

public import SparseEdge.Bulk.Basic

@[expose] public section


/-! # Integrating one point of a projection determinant

Expand the first column, then the first row of each off-diagonal minor.
Reproduction turns the latter expansion into the original determinant
expanded along the omitted row. This works even on coincident tuples. -/

noncomputable section
open MeasureTheory Matrix
namespace SparseEdge.Bulk

/-- Trace and reproduction with respect to Lebesgue area. -/
structure IsProjectionKernel (K : ℂ → ℂ → ℂ) (m : ℂ) : Prop where
  diag_integrable : Integrable (fun x => K x x)
  diag_integral : (∫ x, K x x) = m
  pair_integrable : ∀ z w, Integrable (fun x => K z x * K x w)
  reproduce : ∀ z w, (∫ x, K z x * K x w) = K z w

namespace IsProjectionKernel
variable {K : ℂ → ℂ → ℂ} {m : ℂ} {k : ℕ}

private def mat (K : ℂ → ℂ → ℂ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => K (z i) (z j)

private def off (K : ℂ → ℂ → ℂ) (z : Fin k → ℂ) (i : Fin k) (x : ℂ) : ℂ :=
  (-1) ^ i.val * K (z i) x *
    ((mat K (Fin.cons x z)).submatrix i.succ.succAbove Fin.succ).det

private theorem off_integral (h : IsProjectionKernel K m) (z : Fin k → ℂ) (i : Fin k) :
    Integrable (off K z i) ∧ (∫ x, off K z i x) = (mat K z).det := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let A := mat K z
    let c := fun j : Fin (n+1) => (-1 : ℂ) ^ (i.val + j.val) *
      (A.submatrix i.succAbove j.succAbove).det
    let g := fun (j : Fin (n+1)) (x : ℂ) => c j * (K (z i) x * K x (z j))
    have hg : ∀ j ∈ Finset.univ, Integrable (g j) :=
      fun j _ => (h.pair_integrable _ _).const_mul _
    have e : off K z i = fun x => ∑ j, g j x := by
      funext x
      unfold off
      rw [det_succ_row_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have minor : (((mat K (Fin.cons x z)).submatrix i.succ.succAbove Fin.succ).submatrix
          Fin.succ j.succAbove) = A.submatrix i.succAbove j.succAbove := by
        ext a b
        simp [A, mat, Fin.succ_succAbove_succ]
      rw [minor]
      simp only [g, c, submatrix_apply, mat, of_apply, Fin.succ_succAbove_zero,
        Fin.cons_zero, Fin.cons_succ, pow_add, A]
      ring
    rw [e]
    refine ⟨integrable_finsetSum _ hg, ?_⟩
    rw [integral_finsetSum _ hg, det_succ_row (mat K z) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g, c, A]
    rw [integral_const_mul, h.reproduce]
    simp only [mat, of_apply]
    ring

/-- The one-point integration rule for the complex determinant. -/
theorem det_cons (h : IsProjectionKernel K m) (z : Fin k → ℂ) :
    Integrable (fun x : ℂ => (Matrix.of fun i j =>
      K ((Fin.cons x z : Fin (k+1) → ℂ) i) ((Fin.cons x z : Fin (k+1) → ℂ) j)).det) ∧
    (∫ x : ℂ, (Matrix.of fun i j => K ((Fin.cons x z : Fin (k+1) → ℂ) i) ((Fin.cons x z : Fin (k+1) → ℂ) j)).det) =
      (m - k) * (Matrix.of fun i j => K (z i) (z j)).det := by
  have e : (fun x => (mat K (Fin.cons x z)).det) =
      fun x => K x x * (mat K z).det - ∑ i, off K z i x := by
    funext x
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have minor : (mat K (Fin.cons x z)).submatrix Fin.succ Fin.succ = mat K z := by
      ext i j
      simp [mat]
    simp only [Fin.succAbove_zero, minor, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    simp [mat, off]
  change Integrable (fun x => (mat K (Fin.cons x z)).det) ∧
    (∫ x, (mat K (Fin.cons x z)).det) = (m - k) * (mat K z).det
  rw [e]
  have hg : ∀ i ∈ Finset.univ, Integrable (off K z i) := fun i _ => (h.off_integral z i).1
  have hd := h.diag_integrable.mul_const (mat K z).det
  refine ⟨hd.sub (integrable_finsetSum _ hg), ?_⟩
  rw [integral_sub hd (integrable_finsetSum _ hg), integral_mul_const, h.diag_integral,
    integral_finsetSum _ hg]
  simp [fun i => (h.off_integral z i).2, sub_mul]

/-- Integrating one point of a correlation function with natural trace. -/
theorem corr_cons {r : ℕ} (h : IsProjectionKernel K r) (z : Fin k → ℂ) :
    Integrable (fun x : ℂ => corr K (Fin.cons x z)) ∧
    (∫ x : ℂ, corr K (Fin.cons x z)) = ((r : ℝ) - k) * corr K z := by
  obtain ⟨hi, he⟩ := h.det_cons z
  refine ⟨hi.re, (integral_re hi).trans ?_⟩
  rw [he]
  simp [corr]

end IsProjectionKernel
end SparseEdge.Bulk
