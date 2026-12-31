module

public import SparseEdge.Noise.Entry

@[expose] public section


/-! # Sums of the entry sizes over a matrix

By Ward's identity the sizes of the resolvent entries have bounded sums over all positions. `sum_T` is the sum
for the slopes and `sum_X` the sum for the second-order sizes. `two_width` compares an off-diagonal entry with
the one at a larger width. The bounds of single entries are known only there. -/
open Matrix Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {η u : ℝ} (Q : Matrix n n ℂ)

/-- The sum of the squared off-diagonal entries. -/
lemma sum_T (he : 0 < η) : ∑ k : n × n, sizeT η Q k.1 k.2^2 ≤ 2*reg η Q/η^2 := by
  rw [← res_sq he Q, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, sum_add_distrib, sizeT]
  have : 0 ≤ ∑ x : n, ∑ y : n, ‖res η Q (.inl y) (.inl x)‖^2 := by positivity
  have : 0 ≤ ∑ x : n, ∑ y : n, ‖res η Q (.inl y) (.inr x)‖^2 := by positivity
  have : 0 ≤ ∑ x : n, ∑ y : n, ‖res η Q (.inr y) (.inr x)‖^2 := by positivity
  linarith

/-- The two halves of the diagonal add up to the count. -/
lemma block_trace (he : 0 < η) : ∑ i, (res η Q (.inl i) (.inl i)).im+∑ i, (res η Q (.inr i) (.inr i)).im
    = 2*reg η Q/η := by
  unfold reg
  rw [trace, Fintype.sum_sum_type, Complex.add_im, Complex.im_sum, Complex.im_sum]
  simp only [diag_apply]; field_simp

/-- The sum of the squared second-order sizes. -/
lemma sum_X (he : 0 < η) : ∑ k : n × n, sizeX η Q k.1 k.2^2 ≤ (2*reg η Q/η)^2 := by
  have a := fun i => (diag_pos Q he (.inl i)).le
  have b := fun i => (diag_pos Q he (.inr i)).le
  simp only [sizeX_sq Q _ _ he]
  rw [Fintype.sum_prod_type, ← block_trace Q he]
  simp only [← mul_sum]
  rw [← sum_mul]
  have := sum_nonneg fun i (_ : i ∈ univ) => a i
  have := sum_nonneg fun i (_ : i ∈ univ) => b i
  nlinarith

/-- **Two widths.** The difference of the resolvents is a multiple of their product. -/
lemma two_width (he : 0 < η) (hu : η ≤ u) (i j : n) : sizeT η Q i j^2 ≤
    2*sizeT u Q i j^2+2*(u/η*((res η Q (.inr j) (.inr j)).im*(res u Q (.inl i) (.inl i)).im)) := by
  have u0 : 0 < u := he.trans_le hu
  have e : res η Q-res u Q = (((η-u : ℝ) : ℂ)*Complex.I) • (res η Q*res u Q) := G_sub (herm_isHermitian Q) he u0
  have ee := congrFun (congrFun e (.inr j)) (.inl i)
  rw [Matrix.sub_apply, Matrix.smul_apply] at ee
  have p : ‖res η Q (.inr j) (.inl i)-res u Q (.inr j) (.inl i)‖^2 ≤
      u/η*((res η Q (.inr j) (.inr j)).im*(res u Q (.inl i) (.inl i)).im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_entry Q he u0 (.inr j) (.inl i)) (div_pos u0 he).le)
    rw [ee, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs, ← mul_assoc, show u/η*(η*u) = u^2 by field_simp]
    gcongr ?_*_
    nlinarith
  have t := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub' (res η Q (.inr j) (.inl i))
    (res u Q (.inr j) (.inl i))) 2
  unfold sizeT
  nlinarith [sq_nonneg (‖res u Q (.inr j) (.inl i)‖-‖res η Q (.inr j) (.inl i)-res u Q (.inr j) (.inl i)‖)]

end SparseEdge.MicroLaw.Replace
