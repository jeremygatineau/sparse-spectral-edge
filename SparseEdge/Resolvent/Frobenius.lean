module

public import Mathlib.Analysis.Matrix.Normed
public import SparseEdge.Resolvent.TwoWidths

@[expose] public section


/-! # The Frobenius norm of a resolvent

The square of the Frobenius norm of the resolvent is a multiple of the regularized count (`res_sq`). So a perturbation
of the matrix which is small in this norm changes the count little (`reg_transfer`). This follows from the resolvent
identity `res_add` and from the bound `1/η` for the resolvent on every column. -/
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Resolvent

/-! ### The norm -/

section norm
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The square of the Frobenius norm. -/
lemma frobenius_sq (A : Matrix ι κ ℂ) : ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The norm as a trace. -/
lemma trace_frobenius (P : Matrix ι κ ℂ) : ‖P‖^2 = (Pᴴ*P).trace.re := by
  rw [frobenius_sq, sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- An entry is at most the norm. -/
lemma entry_le_norm (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [frobenius_sq]
  exact (single_le_sum (f := fun j => ‖A i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, ‖A i j‖^2) (fun _ _ => by positivity) (mem_univ i))

/-- The trace is at most the size times the Frobenius norm. -/
lemma trace_le_norm (A : Matrix ι ι ℂ) : |A.trace.im| ≤ Fintype.card ι*‖A‖ := by
  refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun i _ => entry_le_norm A i i).trans (le_of_eq ?_)
  simp

/-- The Cauchy–Schwarz inequality for the Frobenius norm. -/
lemma pair_le (A B : Matrix ι κ ℂ) :
    ‖∑ i, ∑ j, A i j*B i j‖ ≤ ‖A‖*‖B‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, frobenius_sq, frobenius_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]; exact sum_mul_sq_le_sq_mul_sq _ _ _

end norm

/-! ### The resolvent of a sum -/

variable {n : Type*} {η : ℝ}

/-- The Hermitization as a real linear map. -/
def hermL : Matrix n n ℂ →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun := herm
  map_add' A B := by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [herm]
  map_smul' t A := by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [herm]

/-- The Hermitization of a sum. -/
lemma herm_add (A B : Matrix n n ℂ) : herm (A+B) = herm A+herm B := hermL.map_add A B
/-- The Hermitization of a real multiple. -/
lemma herm_smul (t : ℝ) (A : Matrix n n ℂ) : herm (t • A) = t • herm A := hermL.map_smul t A

variable [Fintype n] [DecidableEq n]

/-- The resolvent identity. -/
lemma res_add (he : 0 < η) (Q X : Matrix n n ℂ) :
    res η (Q+X) = res η Q-res η Q*herm X*res η (Q+X) := by
  have e : shift (herm (Q+X)) η = shift (herm Q) η+herm X := by
    unfold shift; rw [herm_add]; abel
  have a := res_right he (Q+X)
  rw [e, add_mul] at a
  have b := congrArg (fun M => res η Q*M) a
  simp only [mul_add, mul_one, ← mul_assoc, res_left he, one_mul] at b
  exact eq_sub_of_add_eq b

/-- The Frobenius norm of the resolvent. -/
lemma res_norm (he : 0 < η) (Q : Matrix n n ℂ) : ‖res η Q‖ ≤ Fintype.card (n ⊕ n)/η := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [frobenius_sq]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (entry_bound (herm_isHermitian Q) he i j) 2).trans (le_of_eq ?_)
  simp; ring

/-- The Frobenius norm of the Hermitization. -/
lemma herm_norm (A : Matrix n n ℂ) : ‖herm A‖ ≤ 2*‖A‖ := by
  have e : ‖herm A‖^2 = 2*‖A‖^2 := by simp [frobenius_sq, herm, Fintype.sum_sum_type, two_mul]; exact sum_comm
  nlinarith [norm_nonneg A, norm_nonneg (herm A)]

/-- The regularized count under a perturbation, in terms of its Hilbert-Schmidt norm. The resolvent identity compares
the Hilbert-Schmidt norms of the resolvents, which are the counts. -/
lemma reg_transfer (hη : 0 < η) (Q X : Matrix n n ℂ) :
    reg η (Q+X) ≤ 2*reg η Q+4*‖X‖^2/η^2 := by
  have left {H J : Matrix (n ⊕ n) (n ⊕ n) ℂ} (h : H.IsHermitian) : η^2*‖G H η*J‖^2 ≤ ‖J‖^2 := by
    rw [frobenius_sq, frobenius_sq,sum_comm,mul_sum,sum_comm (f := fun i j => ‖J i j‖^2)]
    exact sum_le_sum fun i _ => Green.Micro.ward_contraction h hη J i
  have right {H J : Matrix (n ⊕ n) (n ⊕ n) ℂ} (h : H.IsHermitian) : η^2*‖J*G H η‖^2 ≤ ‖J‖^2 := by
    rw [← frobenius_norm_conjTranspose (J*G H η),← frobenius_norm_conjTranspose J,conjTranspose_mul,
      ← neg_neg (G H η)ᴴ,← G_neg h hη,neg_mul,norm_neg]
    exact left h.neg
  have sq (A : Matrix n n ℂ) : ‖res η A‖^2 = 2*reg η A/η^2 := by
    rw [frobenius_sq,sum_comm,res_sq hη]
  have cost : η^2*(η^2*‖res η Q*herm X*res η (Q+X)‖^2) ≤ 4*‖X‖^2 := by
    refine (mul_le_mul_of_nonneg_left (right (herm_isHermitian (Q+X))) (sq_nonneg η)).trans
      ((left (herm_isHermitian Q)).trans ?_)
    exact (pow_le_pow_left₀ (norm_nonneg _) (herm_norm X) 2).trans_eq (by ring)
  have h := norm_sub_le (res η Q) (res η Q*herm X*res η (Q+X))
  rw [← res_add hη] at h
  have l := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
  rw [sq,sq] at l
  field_simp at l ⊢
  nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg η),cost]

end SparseEdge.Resolvent
