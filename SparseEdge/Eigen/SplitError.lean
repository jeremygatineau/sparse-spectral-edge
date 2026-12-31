module

public import SparseEdge.Eigen.SplitMerge
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Measurability of the zeros and of the error ξ_κ

For a measurable random matrix Q the sum of a test function over the zeros of det(Q - l w) is measurable
(`measurable_zeros`), and so is the error ξ_κ (`measurable_splitError`), which is also bounded for each n
(`splitError_bounded`). So the means in `SplitInput.rigid` are means of integrable functions. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] [DecidableEq N] {Q : Ω → Matrix N N ℂ} {κ : ℝ} {l : ℂ}
  {f : ℂ → ℝ}

lemma pencilMass_integral (hκ : 0 < κ) (A : Matrix N N ℂ) (l : ℂ) (f : ℂ → ℝ) :
    ∫ w, f w ∂pencilMass κ A l = ∫ w, pencilDensity κ l (pencil A l w)*f w := by
  rw [pencilMass, integral_withDensity_eq_integral_toReal_smul
    (pencil_density_continuous hκ _).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext w
  rw [ENNReal.toReal_ofReal (density_nonneg hκ _), smul_eq_mul]

lemma measurable_mass_integral (mQ : Measurable Q) (hκ : 0 < κ) (l : ℂ) (tf : Test f) :
    Measurable fun ω => ∫ w, f w ∂pencilMass κ (Q ω) l := by
  simp only [pencilMass_integral hκ]
  have m : Measurable fun p : Ω × ℂ => pencilDensity κ l (pencil (Q p.1) l p.2) :=
    (density_continuous hκ).measurable.comp (measurable_pencil mQ l)
  exact (m.mul (tf.smooth.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- The sum of a test function over the zeros is measurable. -/
lemma measurable_zeros (mQ : Measurable Q) (hl : l ≠ 0) (tf : Test f) :
    Measurable fun ω => ((pencilZeros (Q ω) l).map f).sum := by
  simp only [fun ω => (girko_pencil one_pos hl (Q ω)).green f tf]
  have m := (measurable_pencilPot mQ one_pos l).mul (tf.laplacian_continuous.measurable.comp measurable_snd)
  exact (measurable_mass_integral mQ one_pos l tf).sub
    ((m.stronglyMeasurable.integral_prod_right'.measurable).const_mul _)

lemma measurable_splitError (mQ : Measurable Q) (hκ : 0 < κ) (l : ℂ) {u : ℂ → ℂ} (mu : Measurable u) (tf : Test f) :
    Measurable fun ω => splitError κ (Q ω) l u f := by
  have m : Measurable fun p : Ω × ℂ => dbar f p.2*u p.2*((pencilLevel κ (Q p.1) l p.2^2 : ℝ) : ℂ) :=
    ((tf.dbar_continuous.measurable.comp measurable_snd).mul (mu.comp measurable_snd)).mul
      (Complex.measurable_ofReal.comp ((measurable_level mQ l).pow_const 2))
  exact (Complex.measurable_ofReal.comp (measurable_mass_integral mQ hκ l tf)).sub
    ((m.stronglyMeasurable.integral_prod_right'.measurable).const_mul _)

/-- The density is bounded, for each size of the matrix. -/
lemma density_le (hκ : 0 < κ) (l : ℂ) : ∃ C, ∀ A : Matrix N N ℂ, pencilDensity κ l A ≤ C := by
  have b (A : Matrix N N ℂ) (i j : N) : ‖K κ A i j‖ ≤ 1/κ/κ := by
    have := entry_bound (herm_isHermitian A) hκ (.inr i) (.inr j)
    change ‖res κ A (.inr i) (.inr j)‖ ≤ 1/κ at this
    rw [res_blocks hκ, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hκ.le] at this
    rwa [le_div_iff₀' hκ]
  refine ⟨Complex.normSq l/π*(κ^2*∑ _ : N, ∑ _ : N, 1/κ/κ*(1/κ/κ)), fun A => ?_⟩
  unfold pencilDensity pairTrace
  have n := Complex.normSq_nonneg l
  gcongr
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (b _ _ _) (b _ _ _) (norm_nonneg _) (by positivity)

/-- The error is bounded, for each size of the matrix. -/
lemma splitError_bounded (hκ : 0 < κ) (l : ℂ) {u : ℂ → ℂ} {C : ℝ} (hC : ∀ w ∈ tsupport f, ‖u w‖ ≤ C) (tf : Test f) :
    ∃ B, ∀ A : Matrix N N ℂ, ‖splitError κ A l u f‖ ≤ B := by
  obtain ⟨D, hD⟩ := density_le (N := N) hκ l
  have i1 : Integrable f := tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact
  have i2 : Integrable (dbar f) := tf.dbar_continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact tf.compact fun x hx => by by_contra c; exact hx (Test.dbar_zero c))
  refine ⟨(∫ w, D*‖f w‖)+‖(π:ℂ)⁻¹‖*∫ w, ‖dbar f w‖*(max C 0*(Fintype.card N/κ)^2), fun A => ?_⟩
  unfold splitError
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, pencilMass_integral hκ]
    refine norm_integral_le_of_norm_le (i1.norm.const_mul D) (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (density_nonneg hκ _)]
    gcongr
    exact hD _
  · rw [norm_mul]
    gcongr
    refine norm_integral_le_of_norm_le (i2.norm.mul_const _) (.of_forall fun w => ?_)
    by_cases hw : w ∈ tsupport f
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
      have := pencilLevel_nonneg hκ A l w
      gcongr
      · exact (hC w hw).trans (le_max_left _ _)
      · exact pencilLevel_le hκ A l w
    · simp [Test.dbar_zero hw]

end SparseEdge.Eigen
