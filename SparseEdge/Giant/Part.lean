module

public import SparseEdge.Giant.Operator

@[expose] public section


/-! # The matrix of a component

The graph on a set H of vertices has a matrix of size |H|. Its shifted matrix is the block M[H,H] of the shifted matrix M of
the whole graph, written with the inclusion of the coordinates in H (`part_shifted`). -/
open Finset Matrix Module
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ}

/-- The graph on the set H, with the vertices numbered in their order. -/
def part (A : Sample n) (H : Finset (Fin n)) : Sample #H := fun i j => A (H.orderEmbOfFin rfl i) (H.orderEmbOfFin rfl j)

variable (H : Finset (Fin n))

/-- The inclusion of the coordinates in H. -/
def incl : Matrix (Fin n) (Fin #H) ℂ := of fun i j => if i = H.orderEmbOfFin rfl j then 1 else 0

lemma incl_sum (f : Fin n → ℂ) (j : Fin #H) : ∑ i, incl H i j*f i = f (H.orderEmbOfFin rfl j) := by simp [incl]

lemma incl_conj (M : Matrix (Fin n) (Fin n) ℂ) (i j) :
    ((incl H)ᴴ*M*incl H) i j = M (H.orderEmbOfFin rfl i) (H.orderEmbOfFin rfl j) := by
  have : ∀ i k, (incl H)ᴴ i k = incl H k i := fun i k => by
    simp only [conjTranspose_apply, incl, of_apply]; split_ifs <;> simp
  simp only [Matrix.mul_apply, this, incl_sum]
  simp only [mul_comm _ (incl H _ _), incl_sum]

lemma incl_isometry : (incl H)ᴴ*incl H = 1 := by
  ext i j
  have := incl_conj H 1 i j
  rw [Matrix.mul_one] at this
  simp only [this, Matrix.one_apply, (H.orderEmbOfFin rfl).injective.eq_iff]

lemma incl_ind : incl H*(incl H)ᴴ = ind H := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, incl, of_apply, ind, diagonal_apply]
  by_cases hi : i ∈ H
  · obtain ⟨k, hk⟩ : ∃ k, H.orderEmbOfFin rfl k = i := by
      have : i ∈ Set.range (H.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      exact this
    subst hk
    rw [sum_eq_single k (fun l _ hl => by simp [(H.orderEmbOfFin rfl).injective.eq_iff, hl.symm]) (by simp)]
    by_cases c : H.orderEmbOfFin rfl k = j
    · subst c; simp
    · simp [c, Ne.symm c]
  · rw [sum_eq_zero fun k _ => ?_]
    · simp [hi]
    · have : i ≠ H.orderEmbOfFin rfl k := by rintro rfl; exact hi (H.orderEmbOfFin_mem rfl k)
      simp [this]

lemma part_shifted (d : ℝ) (z : ℂ) (A : Sample n) : (incl H)ᴴ*shifted d z A*incl H = shifted d z (part A H) := by
  ext i j; rw [incl_conj]; simp only [shifted, part, of_apply, (H.orderEmbOfFin rfl).injective.eq_iff]; rfl

end SparseEdge.Giant
