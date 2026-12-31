module

public import SparseEdge.Resolvent.Core

@[expose] public section


/-! # Ward identities for incident columns, and two widths

Let `G H η` be the resolvent of a Hermitian matrix `H` at the imaginary point `iη`, and let the columns of
`J` be vectors attached to `H` (in the application the row and the column of a deleted vertex). By the Ward
identity (`ward_col`) `η ∑ⱼ ‖(G J)ⱼᵢ‖²` is the imaginary part of the diagonal entry `(Jᴴ G J)ᵢᵢ`. So one real
number per column, `schurInput H η J i = η + Im (Jᴴ G J)ᵢᵢ`, controls every quantity below:

* the insertion `1 + Jᴴ G² J`, which is the change of the trace after deleting the vertex
  (`ward_mixed`, `ward_insertion`), and any restriction of the columns `G J` and `G² J` (`ward_subset`);
* the change of the mixed entries `(Jᴴ G J)ᵢₖ` between two widths (`ward_width`).

The resolvent has norm at most `1/η` on every column (`ward_contraction`). All statements are deterministic. -/

noncomputable section
open Matrix Finset
namespace SparseEdge.Green.Micro
open Resolvent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {η u : ℝ}

/-- The diagonal Schur input of one incident column. -/
def schurInput (H : Matrix ι ι ℂ) (η : ℝ) (J : Matrix ι κ ℂ) (i : κ) : ℝ :=
  η + ((Jᴴ * G H η * J) i i).im

/-- The insertion that gives the change of the trace. -/
def insertion [DecidableEq κ] (H : Matrix ι ι ℂ) (η : ℝ) (J : Matrix ι κ ℂ) :=
  1 + Jᴴ * (G H η * G H η) * J

/-- The input is at least the width. -/
theorem le_schurInput (h : H.IsHermitian) (he : 0 < η) (J : Matrix ι κ ℂ) (i : κ) :
    η ≤ schurInput H η J i := by
  rw [schurInput, ← ward_col h he]
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq ι] in
private lemma entry_cs (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (i k : κ) :
    ‖(A * B) i k‖^2 ≤ (∑ j, ‖A i j‖^2) * ∑ j, ‖B j k‖^2 := by
  rw [Matrix.mul_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- The resolvent has norm at most `1/η` on every column. -/
lemma ward_contraction (h : H.IsHermitian) (he : 0 < η) (J : Matrix ι κ ℂ) (i : κ) :
    η ^ 2 * (∑ j, ‖(G H η * J) j i‖^2) ≤ ∑ j, ‖J j i‖^2 := by
  rcases (sum_nonneg fun j _ => sq_nonneg ‖(G H η * J) j i‖).eq_or_lt with hb | hp
  · rw [← hb, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq, ← mul_pow, ward_col h he, Matrix.mul_assoc]
  refine (sq_le_sq.mpr ((Complex.abs_im_le_norm _).trans (le_abs_self _))).trans ?_
  simpa only [conjTranspose_apply, norm_star] using entry_cs Jᴴ (G H η * J) i i

/-- The mixed entries of `Jᴴ G G J`, at two widths, are bounded by the two inputs. -/
theorem ward_mixed (h : H.IsHermitian) (he : 0 < η) (hu : 0 < u)
    (J : Matrix ι κ ℂ) (i k : κ) :
    η*u*‖(Jᴴ * (G H η * G H u) * J) i k‖^2 ≤
      (schurInput H η J i - η) * (schurInput H u J k - u) := by
  rw [schurInput, schurInput, add_sub_cancel_left,add_sub_cancel_left,
    ← ward_row h he, ← ward_col h hu, mul_mul_mul_comm η _ u,
    ← Matrix.mul_assoc Jᴴ, Matrix.mul_assoc (Jᴴ * G H η)]
  exact mul_le_mul_of_nonneg_left (entry_cs _ _ _ _) (mul_pos he hu).le

/-- The diagonal of the insertion costs at most the input. -/
theorem ward_insertion [DecidableEq κ] (h : H.IsHermitian) (he : 0 < η)
    (J : Matrix ι κ ℂ) (i : κ) :
    η * ‖insertion H η J i i‖ ≤ schurInput H η J i := by
  let D := Jᴴ * (G H η * G H η) * J
  have le : η * ‖D i i‖ ≤ schurInput H η J i - η := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr (le_schurInput h he _ _))
    rw [mul_pow,sq, sq (schurInput _ _ _ _ - η)]
    exact ward_mixed h he he J i i
  rw [insertion, Matrix.add_apply, Matrix.one_apply_eq]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) he.le).trans ?_
  rw [norm_one, mul_add,mul_one]
  exact (le_sub_iff_add_le'.mp le)

/-- The columns `G J` and `-iη G² J` restricted to any set of coordinates. -/
theorem ward_subset (h : H.IsHermitian) (he : 0 < η) (J : Matrix ι κ ℂ) (i : κ)
    {α : Type*} [Fintype α] {a : α → ι} (ha : Function.Injective a) :
    η * (∑ j, ‖(G H η * J) (a j) i‖^2) ≤ schurInput H η J i - η ∧
    η * (∑ j, ‖(-(η:ℂ) * Complex.I) * (G H η * G H η * J) (a j) i‖^2) ≤
      schurInput H η J i - η := by
  have sub (f : ι → ℂ) : ∑ j, ‖f (a j)‖^2 ≤ ∑ j, ‖f j‖^2 :=
    sum_le_sum_of_injOn a ha.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  rw [schurInput,add_sub_cancel_left,← ward_col h he]
  constructor
  · exact mul_le_mul_of_nonneg_left (sub fun j => (G H η * J) j i) he.le
  · simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he,mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (sub fun j => (G H η * G H η * J) j i) (sq_nonneg η)).trans
      ((ward_contraction h he (G H η * J) i).trans_eq' (by rw [Matrix.mul_assoc]))) he.le

/-- The change of the mixed entries between two widths. -/
theorem ward_width (h : H.IsHermitian) (he : 0 < η) (heu : η ≤ u)
    (J : Matrix ι κ ℂ) (i k : κ) :
    ‖(Jᴴ * G H η * J) i k - (Jᴴ * G H u * J) i k‖^2 ≤
      (u/η) * schurInput H η J i * schurInput H u J k := by
  have hu := he.trans_le heu
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, G_sub h he hu,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr heu), neg_sub, mul_pow]
  have hi := le_schurInput h he J i
  have hk := le_schurInput h hu J k
  have w := (ward_mixed h he hu J i k).trans
    (mul_le_mul (sub_le_self _ he.le) (sub_le_self _ hu.le) (sub_nonneg.mpr hk) (he.le.trans hi))
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr heu) (sub_le_self _ he.le) 2) (sq_nonneg _)).trans ?_
  rw [mul_assoc (u/η)]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ u/η))

end SparseEdge.Green.Micro
