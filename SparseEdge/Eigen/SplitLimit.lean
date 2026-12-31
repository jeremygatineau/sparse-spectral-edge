module

public import SparseEdge.Eigen.SplitApprox
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The zeros of two families of pencils have the same limits

`zeros_same_functional`: let two sequences of finite families of random pencils satisfy `SplitInput` and let their counts
at finitely many shifts and widths have the same limits, jointly with H_n and H'_n (`SameCounts`). Then the sums of test
functions over the zeros have the same limits, jointly with H_n and H'_n. Up to an error which is small for large κ the
zeros are the truncated functional of the counts (`SplitInput.close`), the same functional for both sequences, and its
values have the same limits (`truncated_merge`). The laws of the two sequences need not converge, and no bound of the
smallest singular value at nonreal shifts is assumed. -/

open MeasureTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen
variable {ι : Type*} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {N N' : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)] [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]
  {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ}
  {l l' : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, ι → Ω n → ℝ} {W' : ∀ n, ι → Ω' n → ℝ}
  {z : ι → ℂ} {a₀ a₁ : ℕ → ι → ℂ} {t t' : ℕ → ℂ}

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ∀ n, Ω n → E} {X' : ∀ n, Ω' n → E}

/-- The means of a Lipschitz test of the zeros and of the truncated functionals are close. -/
lemma SplitInput.mean_close_aux (h : SplitInput P Q l H W z t a₀) (mX : ∀ n, Measurable (X n)) {m : ℕ} (r : Fin m → ι) {f : Fin m → ℂ → ℝ}
    (tf : ∀ i, Test (f i)) {ρ : ℝ} (hρ : ∀ i, tsupport (f i) ⊆ closedBall 0 ρ) (ρ0 : 0 ≤ ρ)
    (F : E × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ κ in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      |∫ ω, F (X n ω, fun i => ((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum) ∂P n-
        ∫ ω, F (X n ω, fun i => truncated (f i) (z (r i)) ρ κ ε k (Q n (r i) ω) (l n (r i))) ∂P n| ≤ η := by
  set θ := η/(2*(L+1))
  have θ0 : 0 < θ := by positivity
  set p := η/(4*(‖F‖+1)*(m+1))
  have p0 : 0 < p := by positivity
  filter_upwards [eventually_all.2 fun i => h.close (r i) (tf i) (hρ i) ρ0 θ0 p0] with κ hκ
  filter_upwards [eventually_all.2 hκ] with ε hε
  filter_upwards [eventually_all.2 hε] with k hk
  filter_upwards [eventually_all.2 hk, h.slope] with n hn hl
  have mF := F.continuous.measurable
  have mt (i) : Measurable fun ω => truncated (f i) (z (r i)) ρ κ ε k (Q n (r i) ω) (l n (r i)) :=
    measurable_truncated (h.measurable_pencil n (r i)) (tf i) _
  refine (Eigen.mean_close (P := P n) (B := ‖F‖) (δ := L*θ)
    (mF.comp ((mX n).prodMk (Measurable.of_eval fun i =>
      measurable_zeros (h.measurable_pencil n (r i)) (hl (r i)) (tf i))))
    (mF.comp ((mX n).prodMk (Measurable.of_eval mt))) (by positivity) (fun ω => F.norm_coe_le_norm _)
    (fun ω => F.norm_coe_le_norm _) (s := ⋃ i, {ω | θ < |((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum-
        truncated (f i) (z (r i)) ρ κ ε k (Q n (r i) ω) (l n (r i))|}) fun ω hω => ?_).trans ?_
  · rw [mem_iUnion, not_exists] at hω
    have := hF.dist_le_mul (X n ω, fun i => ((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum)
      (X n ω, fun i => truncated (f i) (z (r i)) ρ κ ε k (Q n (r i) ω) (l n (r i)))
    rw [Real.dist_eq] at this
    refine this.trans ?_
    gcongr
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (dist_pi_le_iff θ0.le).2 fun i => not_lt.1 (hω i)
  · have a : L*θ ≤ η/2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [L.2]
    have b := (measureReal_iUnion_fintype_le (μ := P n) _).trans (Finset.sum_le_sum fun i _ => hn i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    have c : 2*‖F‖*(m*p) ≤ η/2 := by
      have e : 2*(‖F‖+1)*((m+1)*p) = η/2 := by simp only [p]; field_simp; norm_num
      rw [← e]; gcongr <;> linarith
    have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*‖F‖)
    linarith

variable [Fintype ι]

/-- **One functional.** Two sequences of finite families of random pencils which satisfy the assumptions `SplitInput` and
have asymptotically the same counts have the same limits of the sums over their zeros, jointly with H_n and H'_n. The
tests are bounded Lipschitz functions, which determine weak limits. -/
theorem zeros_same_aux (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (h : SplitInput P Q l H W z t a₀) (h' : SplitInput P' Q' l' H' W' z t' a₁)
    (same : CompareCounts P P' Q Q' l l' X X') {m : ℕ} (r : Fin m → ι) (f : Fin m → ℂ → ℝ) (tf : ∀ i, Test (f i))
    (F : E × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (X n ω, fun i => ((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum) ∂P n-
      ∫ ω, F (X' n ω, fun i => ((pencilZeros (Q' n (r i) ω) (l' n (r i))).map (f i)).sum) ∂P' n) atTop (𝓝 0) := by
  choose S ρ' S0 ρ'0 hS hρ' using fun i => (tf i).derivatives
  set ρ := 1+∑ i, ρ' i
  have ρ0 : 0 < ρ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (ρ'0 i).le)
  have hρ (i) : tsupport (f i) ⊆ closedBall 0 ρ := (hρ' i).trans (closedBall_subset_closedBall (by
    have := Finset.single_le_sum (fun j _ => (ρ'0 j).le) (Finset.mem_univ i)
    simp only [ρ]; linarith))
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨κ, a, b, κ0⟩ := ((h.mean_close_aux mX r tf hρ ρ0.le F hF (by positivity : 0 < η/4)).and
    ((h'.mean_close_aux mX' r tf hρ ρ0.le F hF (by positivity : 0 < η/4)).and (eventually_gt_atTop 0))).exists
  obtain ⟨ε, a, b, ε0, hε⟩ := (a.and (b.and ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds κ0))))).exists
  obtain ⟨k, a, b, k0⟩ := (a.and (b.and (eventually_ge_atTop 0))).exists
  have main := truncated_merge_aux mX mX' same h h' r tf ρ0 ε0 hε k0 F hF
  filter_upwards [a, b, Metric.tendsto_nhds.1 main (η/4) (by positivity)] with n a b c
  rw [Real.dist_eq, sub_zero] at c ⊢
  rw [abs_lt] at c ⊢
  rw [abs_le] at a b
  constructor <;> linarith [c.1, c.2, a.1, a.2, b.1, b.2]

/-- **One functional.** Two sequences of finite families of random pencils which satisfy the assumptions `SplitInput` and
have asymptotically the same counts have the same limits of the sums over their zeros, jointly with H_n and H'_n. The
tests are bounded Lipschitz functions, which determine weak limits. -/
theorem zeros_same_functional (h : SplitInput P Q l H W z t a₀) (h' : SplitInput P' Q' l' H' W' z t' a₁)
    (same : SameCounts P P' Q Q' l l' H H') {m : ℕ} (r : Fin m → ι) (f : Fin m → ℂ → ℝ) (tf : ∀ i, Test (f i))
    (F : ℝ × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (H n ω, fun i => ((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum) ∂P n-
      ∫ ω, F (H' n ω, fun i => ((pencilZeros (Q' n (r i) ω) (l' n (r i))).map (f i)).sum) ∂P' n) atTop (𝓝 0) :=
  zeros_same_aux h.measurable_score h'.measurable_score h h' (fun w s hs => same.merge h h' w s hs) r f tf F hF

end SparseEdge.Eigen
