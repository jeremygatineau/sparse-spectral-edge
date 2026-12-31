module

public import SparseEdge.Nearby.FirstSmallError
public import SparseEdge.Eigen.SplitFamily

@[expose] public section


/-! # One weight for all widths, disks and test functions

The weights of `first_moment_uniform` depend on a bound for the width and on the disk. The product of the first M_n of them,
where M_n → ∞ slowly, is one weight W for all widths and disks (`slow_product`): the quantities below increase with the
weight. `count_weight` states the results for the pencil of the graph in the form of `Eigen.SplitInput`: uniform
integrability of W Y², and the bound

    E W min(|ξ_κ|,|ξ_κ|²) ≤ C_f (κ^(-2/3) + κ^(-4/3) ∫ E min(Y_w²,k) dw) + ε

for n ≥ n₀(κ,ε), where k depends on κ and ε, and C_f does not. `mass_tight`: the number of smoothed zeros in a disk is bounded
in law. The tilt s is arbitrary, and s = 0 is the graph itself (`TraceLaw.tilt_zero`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real Laplacian
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

/-- If each property of a list holds for large n, then so does one whose index tends to infinity slowly. -/
lemma slow_index {Q : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, Q k n) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, Q (m n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun k => ∀ m ≥ n, Q k m) n, tendsto_atTop.mpr fun K => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h K)
    filter_upwards [eventually_ge_atTop (max N K)] with n hn
    exact Nat.le_findGreatest (le_of_max_le_right hn) fun m hm => hN m ((le_of_max_le_left hn).trans hm)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h 0)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Nat.findGreatest_spec (P := fun k => ∀ m ≥ n, Q k m) n.zero_le (fun m hm => hN m (hn.trans hm)) n le_rfl

/-- **The slow product** of a sequence of weights. It tends to one in probability, and for each j it is at most the weight
number j if n is large. -/
theorem slow_product {P : ∀ n, Measure (Sample n)} [∀ n, IsProbabilityMeasure (P n)] {V : ℕ → ∀ n, Sample n → ℝ}
    (V0 : ∀ j n A, 0 ≤ V j n A) (V1 : ∀ j n A, V j n A ≤ 1)
    (lim : ∀ j, Tendsto (fun n => (P n).real {A | V j n A ≠ 1}) atTop (𝓝 0)) :
    ∃ W : ∀ n, Sample n → ℝ, (∀ n A, 0 ≤ W n A) ∧ (∀ n A, W n A ≤ 1) ∧
      Tendsto (fun n => (P n).real {A | W n A ≠ 1}) atTop (𝓝 0) ∧ ∀ j, ∀ᶠ n in atTop, ∀ A, W n A ≤ V j n A := by
  have h (k : ℕ) : ∀ᶠ n in atTop, ∑ j ∈ range (k+1), (P n).real {A | V j n A ≠ 1} ≤ 1/((k:ℝ)+1) := by
    have t : Tendsto (fun n => ∑ j ∈ range (k+1), (P n).real {A | V j n A ≠ 1}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range (k+1)) fun j _ => lim j
    exact t.eventually_le_const (by positivity)
  obtain ⟨m, tm, hm⟩ := slow_index h
  refine ⟨fun n A => ∏ j ∈ range (m n+1), V j n A, fun n A => prod_nonneg fun j _ => V0 j n A,
    fun n A => prod_le_one₀ (fun j _ => V0 j n A) fun j _ => V1 j n A, ?_, fun j => ?_⟩
  · have r : Tendsto (fun n => 1/((m n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tm
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) (hm.mono fun n hn => ?_) r
    refine (measureReal_mono (s₂ := ⋃ j ∈ range (m n+1), {A | V j n A ≠ 1}) (fun A hA => ?_)
      (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans hn)
    by_contra c
    simp only [Set.mem_iUnion, not_exists] at c
    exact hA (prod_eq_one fun j hj => not_not.1 (c j hj))
  · filter_upwards [tm.eventually_ge_atTop j] with n hn A
    have hj : j ∈ range (m n+1) := mem_range.2 (by omega)
    rw [← mul_prod_erase _ _ hj]
    exact mul_le_of_le_one_right (V0 j n A) (prod_le_one₀ (fun i _ => V0 i n A) fun i _ => V1 i n A)

/-! ### The pencil of the graph -/

lemma pencil_level (d s κ : ℝ) (z w : ℂ) {n : ℕ} (A : Sample n) :
    pencilLevel κ (units d s z A) (slopeOf n) w = height d s κ (shiftAt z w n) A := by
  rw [pencilLevel, height, units_pencil]

lemma split_raw (d s κ : ℝ) (z : ℂ) (f : ℂ → ℝ) {n : ℕ} (A : Sample n) :
    splitError κ (units d s z A) (slopeOf n) (invShift z (((√n : ℝ) : ℂ)⁻¹)) f = rawError d s κ z f A := by
  rw [splitError, rawError]
  congr 2
  refine integral_congr_ae (.of_forall fun w => ?_)
  have e : invShift z (((√n : ℝ) : ℂ)⁻¹) w = (shiftAt z w n)⁻¹ := by rw [invShift, shiftAt, inv_mul_eq_div]
  change Eigen.dbar f w*_*_ = Eigen.dbar f w*_
  rw [e, pencil_level, mul_assoc]

section graph
variable {d : NNReal} (hd : 1 < (d:ℝ)) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)
include hd hs hz

/-- The weights for the widths and disks up to m+1. -/
lemma weight_family : ∃ (V : ℕ → ∀ n, Sample n → ℝ) (β : ℕ → ℝ), (∀ m, 0 < β m) ∧ (∀ m n A, 0 ≤ V m n A) ∧
    (∀ m n A, V m n A ≤ 1) ∧ (∀ m, Tendsto (fun n => (tiltedLaw d s n).real {A | V m n A ≠ 1}) atTop (𝓝 0)) ∧
    ∀ (m : ℕ) (κ : ℝ), 1 ≤ κ → κ ≤ m+1 → ∃ D, 0 < D ∧ Moments d s (fun _ => κ) z (m+1) (β m) D (V m) := by
  choose V α β β0 hV h using fun m : ℕ =>
    first_moment_uniform hd hs ((m:ℝ)+1) hz (by positivity : (0:ℝ) < (m:ℝ)+1)
  refine ⟨V, β, β0, fun m => (hV m).nonneg, fun m => (hV m).le_one, fun m => (hV m).lim, fun m κ k1 km => ?_⟩
  have le (c : ℝ) (c0 : 0 ≤ c) (n : ℕ) : c ≤ c*(1+s n) := le_mul_of_one_le_right c0 (by linarith [(hs n).1])
  obtain ⟨D₀, hD⟩ := h m (fun _ => κ) ⟨hs, .inl ⟨κ, k1, fun _ => rfl⟩, κ, le κ (by linarith)⟩
    fun n => km.trans (le _ (by positivity) n)
  exact ⟨max D₀ 1, by positivity, hD _ (le_max_left _ _)⟩

/-- **One weight for the count and its error**, for the matrices P = `units d s z A`, that is
n^(3/4) (A/√d - z) with the mean of the entries shifted back to d/n, and the slope l = n^(1/4). The three last statements are the fields `weight_one`, `tail` and, up to the estimate of
the means of the counts, `rigid` of `Eigen.SplitInput`. -/
theorem count_weight : ∃ W : ∀ n, Sample n → ℝ, (∀ n A, 0 ≤ W n A) ∧ (∀ n A, W n A ≤ 1) ∧
    (∀ δ > 0, Tendsto (fun n => (tiltedLaw d s n).real {A | W n A ≤ 1-δ}) atTop (𝓝 0)) ∧
    (∀ κ ≥ (1:ℝ), ∀ ρ : ℝ, ∀ ε > 0, ∃ k : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ A, W n A*max (pencilLevel κ (units d (s n) (z n) A) (slopeOf n) w^2-k) 0 ∂tiltedLaw d s n ≤ ε) ∧
    ∀ f, Test f → ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ κ ≥ (1:ℝ), ∀ ε > 0, ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
      ∫ A, W n A*min ‖splitError κ (units d (s n) (z n) A) (slopeOf n) (invShift (z n) (((√n : ℝ) : ℂ)⁻¹)) f‖
        (‖splitError κ (units d (s n) (z n) A) (slopeOf n) (invShift (z n) (((√n : ℝ) : ℂ)⁻¹)) f‖^2) ∂tiltedLaw d s n ≤
      C*(κ^(-(2/3):ℝ)+κ^(-(4/3):ℝ)*∫ w in closedBall 0 ρ,
        (∫ A, min (pencilLevel κ (units d (s n) (z n) A) (slopeOf n) w^2) k ∂tiltedLaw d s n))+ε := by
  obtain ⟨V, β, β0, V0, V1, lim, M⟩ := weight_family hd hs hz
  obtain ⟨W, W0, W1, limW, WV⟩ := slow_product V0 V1 lim
  refine ⟨W, W0, W1, fun δ hδ => ?_, fun κ k1 ρ ε hε => ?_, fun f tf => ?_⟩
  · refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) limW
    refine measureReal_mono (s₂ := {A | W n A ≠ 1}) fun A (hA : W n A ≤ 1-δ) (hB : W n A = 1) => ?_
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_ge (max κ ρ)
    obtain ⟨D, D0, Mm⟩ := M m κ k1 (by linarith [le_max_left κ ρ])
    obtain ⟨k, -, h⟩ := excess (by linarith : 0 < κ) (β0 m) D0 (V0 m) Mm hε
    refine ⟨k, ?_⟩
    filter_upwards [h, WV m] with n h l w hw
    refine (FiniteMean.mono fun A => ?_).trans (h w (closedBall_subset_closedBall (by linarith [le_max_right κ ρ]) hw))
    rw [pencil_level]
    exact mul_le_mul_of_nonneg_right (l A) (le_max_right _ _)
  · obtain ⟨S, ρ₀, S0, ρ0, hS, sf⟩ := tf.derivatives
    -- the constant is taken for the disk of f, and the weight for a larger disk
    refine ⟨8*errorConst d ρ₀ S*(1+area ρ₀), ρ₀, ?_, ρ0, fun κ k1 ε hε => ?_⟩
    · have := area_nonneg ρ₀; unfold errorConst; positivity
    obtain ⟨m, hm⟩ := exists_nat_ge (max κ ρ₀)
    obtain ⟨D, D0, Mm⟩ := M m κ k1 (by linarith [le_max_left κ ρ₀])
    have sub : ρ₀ ≤ m+1 := by linarith [le_max_right κ ρ₀]
    have Mm' : Moments d s (fun _ => κ) z ρ₀ (β m) D (V m) :=
      ⟨Mm.second.mono fun n h w hw => h w (hw.trans sub), Mm.tail.mono fun n h w hw => h w (hw.trans sub),
        Mm.pair.mono fun n h w w' hw hw' => h w w' (hw.trans sub) (hw'.trans sub),
        Mm.trace.mono fun n h w hw => h w (hw.trans sub)⟩
    obtain ⟨k, k0, h⟩ := raw_truncated hd hz ρ0.le (β0 m) D0 (V0 m) (V1 m) k1 Mm' tf sf hS hε
    refine ⟨k, k0, ?_⟩
    filter_upwards [h, WV m] with n h l
    simp only [split_raw, pencil_level]
    exact (FiniteMean.mono fun A => mul_le_mul_of_nonneg_right (l A) (le_min (norm_nonneg _) (sq_nonneg _))).trans h

/-- **The smoothed zeros in a disk are bounded in law**, for each fixed width. -/
theorem mass_tight {κ : ℝ} (k1 : 1 ≤ κ) (ρ : ℝ) :
    BoundedInLaw (tiltedLaw d s) fun n A => (pencilMass κ (units d (s n) (z n) A) (slopeOf n)).real (closedBall 0 ρ) := by
  have kp : 0 < κ := by linarith
  intro ε hε
  obtain ⟨V, β, β0, V0, V1, lim, M⟩ := weight_family hd hs hz
  obtain ⟨χ, tχ, χ0, χ1, χB, -⟩ := exists_cutoff |ρ| (abs_nonneg ρ)
  obtain ⟨r, hr⟩ := tχ.compact.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_ge (max κ r)
  obtain ⟨D, D0, Mm⟩ := M m κ k1 (by linarith [le_max_left κ r])
  obtain ⟨C, h⟩ := mass_mean_bound hz (by positivity) (β0 m) D0 (V0 m) (V1 m) k1 Mm tχ
    (hr.trans (closedBall_subset_closedBall (by linarith [le_max_right κ r])))
  refine ⟨2*(|C|+1)/ε, ?_⟩
  filter_upwards [h, (lim m).eventually_le_const (half_pos hε)] with n h l
  let X : Sample n → ℝ := fun A => ∫ w, χ w ∂pencilMass κ (units d (s n) (z n) A) (slopeOf n)
  have X0 (A : Sample n) : 0 ≤ X A := integral_nonneg χ0
  have le (A : Sample n) : (pencilMass κ (units d (s n) (z n) A) (slopeOf n)).real (closedBall 0 ρ) ≤ X A := by
    have c := pencil_density_continuous (l := slopeOf n) kp (units d (s n) (z n) A)
    have p (w : ℂ) := density_nonneg (l := slopeOf n) kp (pencil (units d (s n) (z n) A) (slopeOf n) w)
    have i : Integrable fun w => pencilDensity κ (slopeOf n) (pencil (units d (s n) (z n) A) (slopeOf n) w)*χ w :=
      (c.mul tχ.smooth.continuous).integrable_of_hasCompactSupport tχ.compact.mul_left
    have e : (pencilMass κ (units d (s n) (z n) A) (slopeOf n)).real (closedBall 0 ρ) =
        ∫ w in closedBall 0 ρ, pencilDensity κ (slopeOf n) (pencil (units d (s n) (z n) A) (slopeOf n) w) := by
      rw [measureReal_def, pencilMass, withDensity_apply _ measurableSet_closedBall,
        integral_eq_lintegral_of_nonneg_ae (.of_forall p) c.aestronglyMeasurable]
    simp only [X]
    rw [e, pencilMass_integral kp, ← integral_indicator measurableSet_closedBall]
    refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2 (ball_on c)) i fun w => ?_
    by_cases hw : w ∈ closedBall (0:ℂ) ρ
    · have : χ w = 1 := χB w ((mem_closedBall_zero_iff.1 hw).trans (le_abs_self ρ))
      rw [Set.indicator_of_mem hw]; simp only [this, mul_one, le_refl]
    · rw [Set.indicator_of_notMem hw]; exact mul_nonneg (p w) (χ0 w)
  have T : 0 < 2*(|C|+1)/ε := by positivity
  have markov : (tiltedLaw d s n).real {A | 2*(|C|+1)/ε ≤ V m n A*X A} ≤ ε/2 := by
    have q := mul_meas_ge_le_integral_of_nonneg (μ := tiltedLaw d s n)
      (.of_forall fun A => mul_nonneg (V0 m n A) (X0 A)) .of_finite (2*(|C|+1)/ε)
    have q' := q.trans (h.trans ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at q'
    have : 0 < |C|+1 := by positivity
    nlinarith
  refine (measureReal_mono (s₂ := {A | V m n A ≠ 1} ∪ {A | 2*(|C|+1)/ε ≤ V m n A*X A}) fun A hA => ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  by_cases c : V m n A = 1
  · refine .inr ?_
    have hA : 2*(|C|+1)/ε < |(pencilMass κ (units d (s n) (z n) A) (slopeOf n)).real (closedBall 0 ρ)| := hA
    rw [abs_of_nonneg measureReal_nonneg] at hA
    change _ ≤ V m n A*X A
    rw [c, one_mul]
    exact hA.le.trans (le A)
  · exact .inl c
end graph

end SparseEdge.Nearby.First
