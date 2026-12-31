module

public import SparseEdge.Entrance.Mixture
public import SparseEdge.Gauss.Frame
public import SparseEdge.Matrix.Tilt

@[expose] public section


/-! # Tests of the sparse law, and the smooth means as means over lists

`sparseTest` is the mean of a function of the score times functions of the counts at finitely many shifts, under the
sparse law. The replacement compares it with the tilted law, where each function of the counts is averaged over a
Gaussian matrix. By `joint_frame_error` these averages can be replaced by the means over the lists of singular
values of `Gauss/Frame`, at all shifts together. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Drift
open SingularValues Resolvent

variable {Γ : Type*} [Fintype Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- The test of the counts at all shifts and of the score under the sparse law, at the scale `a n`. -/
def sparseTest (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ)
    (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (g : ℝ → ℝ) (n : ℕ) :=
  ∫ w, g (score d (d/n) w) * ∏ r, F r (fun j =>
    reg (η r j) (((a n : ℂ)⁻¹) • shifted d (z r n) w))
    ∂bernoulliMatrix n (edgeProb d.toNNReal n)

/-- For a real shift the tilted matrices are real. -/
lemma tilted_real {z : ℂ} (hz : z.im = 0) (d t : ℝ) {n : ℕ} (w : Sample n) :
    realEntries (tiltedQ d t z w) := by
  intro i j
  by_cases h : i = j <;> simp [tiltedQ, shifted, h, hz]

/-- **Smooth means as means over lists**, for a product over the shifts. The error is the mean of `matrixBend`. -/
lemma joint_frame_error {n : ℕ} (P : Measure (Sample n)) [IsProbabilityMeasure P]
    (Q : Γ → Sample n → Matrix (Fin n) (Fin n) ℂ) (Z : Γ → Noise)
    (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ w, realEntries (Q r w))
    {a T B : ℝ} (ha : 0 < a) (ht : 0 < T) (hb : 1 ≤ B)
    (he : ∀ r j, 0 < η r j) (hf : ∀ r, Continuous (F r)) (bd : ∀ r x, ‖F r x‖ ≤ B)
    {g : Sample n → ℝ} (hg : ∀ w, |g w| ≤ B) :
    |(∫ w, g w * ∏ r, smoothMean (Z r) (η r) (F r) (Q r w) a T ∂P) -
      (∫ w, g w * ∏ r, mean (Z r) (η r) (F r) (inverseList (Q r w) a T) T ∂P)| ≤
      B * (B ^ Fintype.card Γ * (24*B * (∫ w, ∑ r, min 1 (matrixBend (Q r w) a T) ∂P))) := by
  have b : 0 ≤ B := by linarith
  rw [← integral_sub .of_finite .of_finite, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun w => ?_)
  dsimp only
  rw [← mul_sub, abs_mul]
  refine mul_le_mul (hg w) ?_ (abs_nonneg _) b
  refine (prod_diff Finset.univ hb (fun r => ?_) (fun r => mean_bound (bd r) _ _)).trans ?_
  · exact (norm_integral_le_of_norm_le_const (.of_forall fun x => bd r _)).trans_eq (by simp)
  · rw [Finset.card_univ, Finset.mul_sum _ _ (24*B)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (pow_nonneg b _)
    rcases kind r with h | ⟨h, q⟩ <;> rw [h]
    · exact circular_mean_error _ (he r) (hf r) ha ht (bd r)
    · exact real_mean_error _ (q w) (he r) (hf r) ha ht (bd r)

end SparseEdge.MicroLaw.Drift
