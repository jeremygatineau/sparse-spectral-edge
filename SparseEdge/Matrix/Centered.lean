module

public import SparseEdge.Matrix.CenteredList
public import SparseEdge.Matrix.Tilt
public import SparseEdge.Resolvent.Vertex

@[expose] public section


/-! # The centered matrix and its regularized trace

The matrix `core d p z` has the entries `(A i j - p)/√d - z 1(i = j)` for a Bernoulli(`p`) sample `A`. Two facts make
it the convenient form of the tilted matrix `tiltedQ`. Deleting a vertex gives the same matrix of the next smaller
size (`core_delete`), and centering is a perturbation of rank one, so it changes the regularized count by at most one
(`rank_core`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped NNReal

namespace SparseEdge.MicroLaw.Signed
open Drift Green Green.Micro SingularValues Resolvent
variable {n : ℕ} {u : ℝ}

/-- The estimates at size `n+1` give the estimates at size `n`. -/
lemma ev_succ {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n+1)) : ∀ᶠ n in atTop, p n := by
  rwa [← map_add_atTop_eq_nat 1,eventually_map]

/-- The variance of an entry, times the number of vertices. -/
def alpha (n : ℕ) (d : ℝ≥0) (p : unitInterval) : ℝ := size n*bitVar d p

/-- Deletion of a vertex changes the diagonal of the resolvent by at most `3/u` in the sum norm. -/
lemma diag_change (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hu : 0 < u) :
    |imagDiag u Q k|+∑ i, |imagDiag u Q (k.succAbove i)-imagDiag u (deleted k Q) i| ≤ 3/u := by
  have a : |imagDiag u Q k| ≤ 1/u := (Complex.abs_im_le_norm _).trans (entry_bound (herm_isHermitian Q) hu _ _)
  have b : ∑ i, |imagDiag u Q (k.succAbove i)-imagDiag u (deleted k Q) i| ≤ 2/u :=
    (sum_le_sum fun i _ => (Complex.abs_im_le_norm (res u Q (.inl (k.succAbove i)) (.inl (k.succAbove i))-
      res u (deleted k Q) (.inl i) (.inl i))).trans' (by simp [imagDiag])).trans
      (vertex_change k Q hu univ (u := Sum.inl) (v := Sum.inl) Sum.inl_injective Sum.inl_injective)
  exact (add_le_add a b).trans_eq (by ring)

/-! ### Centering -/

/-- The centered Bernoulli matrix at the shift `z`. -/
def core (d : ℝ) (p : unitInterval) (z : ℂ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((((if A i j then 1 else 0 : ℝ)-p.val)/√d : ℝ) : ℂ)-if i = j then z else 0

/-- Deletion of a vertex gives the centered matrix of the smaller sample. -/
lemma core_delete (d : ℝ) (p : unitInterval) (z : ℂ) (k : Fin (n+1)) (A : Sample (n+1)) :
    deleted k (core d p z A) = core d p z (cutBits k A) := by
  ext i j : 1
  simp [core,cutBits,Fin.succAbove_right_injective.eq_iff]
  rfl

/-- Centering changes the count by at most one. -/
lemma rank_core (d s : ℝ) (z : ℂ) (A : Sample (n+1)) (hu : 0 < u) :
    |reg u (core d (tilt d s (n+1)) z A)-reg u (tiltedQ d s z A)| ≤ 1 := by
  have eq : core d (tilt d s (n+1)) z A = shiftRows (tiltedQ d s z A) fun _ => -((√d:ℂ)/(n+1:ℕ)) := by
    have e : (√d:ℂ)/(↑(n+1:ℕ):ℂ) = (((d/(n+1:ℕ)/√d:ℝ)):ℂ) := by
      rw [div_right_comm,Real.div_sqrt,Complex.ofReal_div,Complex.ofReal_natCast]
    ext i j : 1
    simp only [shiftRows,tiltedQ,core,shifted,of_apply,Matrix.add_apply,e,sub_div,Complex.ofReal_sub]
    ring
  exact eq ▸ reg_shiftRows hu (tiltedQ d s z A) _

end SparseEdge.MicroLaw.Signed
