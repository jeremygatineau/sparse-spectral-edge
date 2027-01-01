module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import SparseEdge.Matrix.Model
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Counting singular values by dimensions of subspaces

`Small T a k` says that ‖Tv‖ ≤ a‖v‖ on a subspace of dimension at least k, that is, T has at least k singular values
≤ a. For a square matrix `small_iff` identifies this with the number of singular values ≤ a. To compare two matrices it is
enough to map such a subspace injectively. Neither singular vectors nor the min-max principle are needed. -/
open Matrix Module Finset
open scoped InnerProductSpace
noncomputable section
namespace SparseEdge.Giant

section abstract
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {T : E →ₗ[ℂ] F} {t s a : ℝ} {k : ℕ}

/-- At least k singular values of T are at most a. -/
def Small (T : E →ₗ[ℂ] F) (a : ℝ) (k : ℕ) : Prop := ∃ V : Submodule ℂ E, k ≤ finrank ℂ V ∧ ∀ v ∈ V, ‖T v‖ ≤ a*‖v‖

end abstract

/-! ### Square matrices -/
section matrix
open SingularValues
variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a : ℝ} {k : ℕ}

/-- The number of singular values at most a. -/
def count (Q : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) : ℕ := #{j | singularValues Q j ≤ a}

lemma count_mono (Q : Matrix (Fin n) (Fin n) ℂ) {a b : ℝ} (h : a ≤ b) : count Q a ≤ count Q b :=
  card_le_card fun j hj => by simp only [mem_filter_univ] at hj ⊢; exact hj.trans h

/-- The square of ‖Qv‖ in the basis of right singular vectors. -/
lemma norm_sq_eq (v : EuclideanSpace ℂ (Fin n)) : ‖toEuclideanLin Q v‖^2 =
    ∑ j, singularValues Q j^2*‖⟪(isHermitian_conjTranspose_mul_self Q).eigenvectorBasis j, v⟫_ℂ‖^2 := by
  set H := isHermitian_conjTranspose_mul_self Q
  set b := H.eigenvectorBasis
  have e (j) : toEuclideanLin (Qᴴ*Q) (b j) = (H.eigenvalues j : ℂ) • b j := by
    have := H.mulVec_eigenvectorBasis j
    exact WithLp.ofLp_injective _ (by simpa using this)
  have g : ‖toEuclideanLin Q v‖^2 = RCLike.re ⟪v, toEuclideanLin (Qᴴ*Q) v⟫_ℂ := by
    have m : toEuclideanLin (Qᴴ*Q) v = toEuclideanLin Qᴴ (toEuclideanLin Q v) :=
      WithLp.ofLp_injective _ (by simp [mulVec_mulVec])
    rw [m, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have h : toEuclideanLin (Qᴴ*Q) v = ∑ j, ((H.eigenvalues j : ℂ)*⟪b j, v⟫_ℂ) • b j := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, e, smul_smul, mul_comm, b.repr_apply_apply]
  rw [g, h, inner_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, mul_assoc, ← inner_conj_symm v (b j), Complex.mul_conj', singularValues_sq]
  change (((gramEigenvalues Q j : ℝ) : ℂ)*_).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The number of small singular values is the dimension of a subspace.** -/
theorem small_iff (ha : 0 ≤ a) : Small (toEuclideanLin Q) a k ↔ k ≤ count Q a := by
  set b := (isHermitian_conjTranspose_mul_self Q).eigenvectorBasis
  let W (S : Finset (Fin n)) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range fun j : S => b j)
  have dim (S) : finrank ℂ (W S) = #S := by
    exact (finrank_span_eq_card (b.orthonormal.linearIndependent.comp ((↑) : S → Fin n) Subtype.val_injective)).trans
      (Fintype.card_coe S)
  have coef {S : Finset (Fin n)} {v} (hv : v ∈ W S) {j} (hj : j ∉ S) : ⟪b j, v⟫_ℂ = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact b.orthonormal.2 fun h => hj (h ▸ i.2)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have par (v : EuclideanSpace ℂ (Fin n)) : ‖v‖^2 = ∑ j, ‖⟪b j, v⟫_ℂ‖^2 := (b.sum_sq_norm_inner_right v).symm
  constructor
  · rintro ⟨V, hk, hV⟩
    let S : Finset (Fin n) := {j | ¬singularValues Q j ≤ a}
    have disj : Disjoint V (W S) := by
      rw [Submodule.disjoint_def]
      intro v hv hw
      by_contra v0
      have h := pow_le_pow_left₀ (norm_nonneg _) (hV v hv) 2
      rw [mul_pow, norm_sq_eq, par, mul_sum] at h
      obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, ⟪b j, v⟫_ℂ ≠ 0 := by
        by_contra! c
        refine v0 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_))
        rw [par]; exact sum_eq_zero fun j hj => by simp [c j hj]
      refine h.not_gt (sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩)
      · by_cases hi : i ∈ S
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (not_le.1 (mem_filter.1 hi).2).le 2) (by positivity)
        · rw [coef hw hi]; simp
      · have hj' : j ∈ S := by by_contra c; exact hj (coef hw c)
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.1 (mem_filter.1 hj').2) ha two_ne_zero)
          (by positivity)
    have := Submodule.finrank_add_finrank_le_of_disjoint disj
    rw [dim, finrank_euclideanSpace_fin] at this
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun j => singularValues Q j ≤ a
    rw [card_univ, Fintype.card_fin] at c
    change _+#{j | ¬singularValues Q j ≤ a} ≤ n at this
    unfold count; omega
  · intro hk
    refine ⟨W {j | singularValues Q j ≤ a}, by rwa [dim], fun v hv => le_of_sq_le_sq ?_ (by positivity)⟩
    rw [mul_pow, norm_sq_eq, par, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ ({j | singularValues Q j ≤ a} : Finset (Fin n))
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (mem_filter.1 hj).2 2) (by positivity)
    · rw [coef hv hj]; simp

end matrix
end SparseEdge.Giant
