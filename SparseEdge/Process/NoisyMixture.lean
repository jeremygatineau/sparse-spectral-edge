module

public import SparseEdge.Entrance.Sparse
public import SparseEdge.Noise.Frame
public import SparseEdge.Noise.Tests

@[expose] public section


/-! # From noisy matrices to lists

`gaussian_limit` is stated for the Gaussian expectation of a list. For the matrix model the same expectation
appears as the mean of a test over the Gaussian noise added to the tilted matrix.
`smooth_sub_list` compares these means in the presence of a bounded statistic, as needed for walks. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open SingularValues Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)]
  [∀ r, DecidableEq (J r)] {η : ∀ r, J r → ℝ}

/-- **Smooth means and list means agree in the limit**, in the presence of a bounded function of any statistic `s`. -/
theorem weighted_sub_list {d : ℝ} (hd : 1 < d) {T a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ n, 0 < T n)
    (hT : Tendsto T atTop atTop) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) {O : ℝ} (ho : ∀ r i, |o r i| ≤ O) (e D : ℕ → ℝ)
    (inp : ∀ᶠ n in atTop, Sparse d T a z o e D n)
    {ε : ℝ} (hε : 0 < ε) (rate : Tendsto (fun n => T n^ε*(e n+D n/T n)) atTop (𝓝 0))
    (he : ∀ r j, 0 < η r j) {F : ∀ r, (J r → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) (Z : Γ → Noise)
    (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ n, (z r n).im = 0) {g : ∀ n, Sample n → ℝ} {G : ℝ}
    (hG' : ∀ n x, |g n x| ≤ G) :
    Tendsto (fun n => (∫ w, g n w*∏ r, smoothMean (Z r) (η r) (F r) (tiltedQ d (T n) (z r n) w) (a n) (T n)
        ∂tiltedLaw d T n) -
      ∫ w, g n w*∏ r, mean (Z r) (η r) (F r) (inverseList (tiltedQ d (T n) (z r n) w) (a n) (T n)) (T n)
        ∂tiltedLaw d T n) atTop (𝓝 0) := by
  choose A hA using fun r => (flat_compact (hF r) (hs r)).2 0
  have hA' : ∀ r x, ‖F r x‖ ≤ A r := fun r x => by simpa using hA r x
  have A0 : ∀ r, 0 ≤ A r := fun r => (norm_nonneg _).trans (hA' r 0)
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG' 0 default)
  have sA : 0 ≤ ∑ r, A r := sum_nonneg fun r _ => A0 r
  let B := 1+G+∑ r, A r
  have hb : 1 ≤ B := by unfold B; linarith
  have hgb : G ≤ B := by unfold B; linarith
  have bd : ∀ r x, ‖F r x‖ ≤ B := fun r x => (hA' r x).trans
    ((single_le_sum (f := A) (fun r _ => A0 r) (mem_univ r)).trans (by unfold B; linarith))
  have small := small_of_rate ht hT inp hε.le rate
  have single (r) : Tendsto (fun n => ∫ w, min 1 (matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n))
      ∂tiltedLaw d T n) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      bend_rate hd hT ho inp ha ht (ε := 0) (by simpa only [Real.rpow_zero, one_mul] using small) r
  have bend : Tendsto (fun n => ∫ w, ∑ r, min 1 (matrixBend
      (tiltedQ d (T n) (z r n) w) (a n) (T n)) ∂tiltedLaw d T n) atTop (𝓝 0) := by
    simp_rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simpa using tendsto_finsetSum Finset.univ (fun r _ => single r)
  have err := (bend.const_mul (24*B) |>.const_mul (B ^ Fintype.card Γ) |>.const_mul B)
  simp only [mul_zero] at err
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact joint_frame_error (tiltedLaw d T n) (fun r => tiltedQ d (T n) (z r n)) Z
      (fun r => (kind r).imp_right fun h => ⟨h.1, tilted_real (h.2 n) d (T n)⟩)
      (ha n) (ht n) hb he (fun r => (hF r).continuous) bd
      (fun w => (hG' n w).trans hgb)) err

theorem smooth_sub_list {d : ℝ} (hd : 1 < d) {T a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ n, 0 < T n)
    (hT : Tendsto T atTop atTop) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) {O : ℝ} (ho : ∀ r i, |o r i| ≤ O) (e D : ℕ → ℝ)
    (inp : ∀ᶠ n in atTop, Sparse d T a z o e D n)
    {ε : ℝ} (hε : 0 < ε) (rate : Tendsto (fun n => T n^ε*(e n+D n/T n)) atTop (𝓝 0))
    (he : ∀ r j, 0 < η r j) {F : ∀ r, (J r → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) (Z : Γ → Noise)
    (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ n, (z r n).im = 0) {g : ℝ → ℝ} {G : ℝ}
    (hG' : ∀ x, |g x| ≤ G) (s : ∀ n, Sample n → ℝ) :
    Tendsto (fun n => (∫ w, g (s n w)*∏ r, smoothMean (Z r) (η r) (F r) (tiltedQ d (T n) (z r n) w) (a n) (T n)
        ∂tiltedLaw d T n) -
      ∫ w, g (s n w)*∏ r, mean (Z r) (η r) (F r) (inverseList (tiltedQ d (T n) (z r n) w) (a n) (T n)) (T n)
        ∂tiltedLaw d T n) atTop (𝓝 0) :=
  weighted_sub_list (J := J) (η := η) (F := F) (g := fun n w => g (s n w))
    hd ha ht hT z o ho e D inp hε rate he hF hs Z kind fun n w => hG' _

end SparseEdge.MicroLaw.Replace
