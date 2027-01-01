module

public import SparseEdge.Giant.Form
public import SparseEdge.Giant.Blocks
public import SparseEdge.Giant.Digraph
public import SparseEdge.Rows.DirectionRate

@[expose] public section


/-! # Blocks of the shifted matrix as operators

Elementary facts on the coordinate projections `ind J`, the inverse `outer O` of the block M[O,O] and the matrix of the
reversed graph. The last two lemmas compare constants and slowly growing functions with powers of n. -/
open Finset Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Green.Micro
variable {n : ℕ} {d : ℝ} {O J : Finset (Fin n)} {A : Sample n} {ζ : ℂ} {K S : Matrix (Fin n) (Fin n) ℂ}

lemma frob_nonneg (Q : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frob Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma ind_norm (J : Finset (Fin n)) (u : EuclideanSpace ℂ (Fin n)) : ‖lift (ind J) u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_lift, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  have : ∑ j, ind J i j*u j = if i ∈ J then u i else 0 := by simp [ind, diagonal_apply]
  rw [this]; split_ifs <;> simp

/-- The product sees only the entries from J to O. -/
lemma sandwich {Z Z' : Matrix (Fin n) (Fin n) ℂ} (hK : K*ind J = K) (hS : ind O*S = S)
    (h : ∀ i ∈ J, ∀ j ∈ O, Z i j = Z' i j) : K*Z*S = K*Z'*S := by
  have e : ind J*Z*ind O = ind J*Z'*ind O := by
    ext i j; simp only [mul_ind_apply, ind_mul_apply]
    split_ifs with a b
    · exact h i b j a
    · rfl
    · rfl
  calc K*Z*S = K*(ind J*Z*ind O)*S := by conv_lhs => rw [← hK, ← hS]
                                         simp only [Matrix.mul_assoc]
    _ = _ := by rw [e]; conv_rhs => rw [← hK, ← hS]
                simp only [Matrix.mul_assoc]

/-- The outer block. -/
abbrev outer (O : Finset (Fin n)) (d : ℝ) (ζ : ℂ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ := block O (shifted d ζ A)

lemma shifted_closed (h : ∀ i ∈ O, ∀ j ∉ O, A i j = false) : ∀ i ∈ O, ∀ j ∉ O, shifted d ζ A i j = 0 := fun i hi j hj => by
  have : i ≠ j := by rintro rfl; exact hj hi
  simp [shifted, h i hi j hj, this]

/-- The reversal of the edges is the adjoint. -/
lemma shifted_adj (d : ℝ) (ζ : ℂ) (A : Sample n) : shifted d (conj ζ) (flip A) = (shifted d ζ A)ᴴ := by
  ext i j
  have r (x : ℝ) : star (x:ℂ) = x := Complex.conj_ofReal x
  rw [conjTranspose_apply, shifted, shifted, of_apply, of_apply, star_sub, r]
  by_cases h : i = j
  · subst h; simp only [ite_true]; rfl
  · simp only [h, Ne.symm h, ite_false, star_zero]; rfl

lemma power_big {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^ε :=
  ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

lemma subpower_le {c : ℕ → ℝ} (hc : Subpower c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, c n ≤ (n:ℝ)^ε := by
  filter_upwards [(hc ε hε).eventually_le_const one_pos, eventually_gt_atTop 0] with n h hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  rwa [div_le_one (by positivity)] at h

end SparseEdge.Giant
