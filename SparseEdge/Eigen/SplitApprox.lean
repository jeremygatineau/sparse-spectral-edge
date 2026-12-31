module

public import SparseEdge.Eigen.SplitClose
public import SparseEdge.Eigen.SplitError
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The truncated functional is close to the zeros in probability

Under the assumptions `SplitInput` on one sequence, |N(f) - Ψ(f)| ≤ θ with probability at least 1-η, if first κ is large,
then ε small, then k large, and then n large (`SplitInput.close`). The four terms of `truncated_close` are small by
rigidity, by the convergence of 1/z_w, by uniform integrability and by the bound of very small singular values. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real
noncomputable section
namespace SparseEdge.Eigen

/-- The factor 1/z_w tends to 1/z, uniformly on a disk. -/
lemma invShift_close {z : ℂ} (hz : z ≠ 0) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ w ∈ closedBall (0:ℂ) ρ, ‖invShift z t w-z⁻¹‖ ≤ δ := by
  have n := norm_pos_iff.2 hz
  have lim : Tendsto (fun t : ℂ => ‖t‖*|ρ|) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℂ => ‖t‖*|ρ| := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [lim.eventually_le_const (half_pos n), lim.eventually_le_const
    (by positivity : 0 < δ*(‖z‖*(‖z‖/2)))] with t a b w hw
  have tw : ‖t*w‖ ≤ ‖t‖*|ρ| := by
    rw [norm_mul]; gcongr; exact (mem_closedBall_zero_iff.1 hw).trans (le_abs_self ρ)
  have low : ‖z‖/2 ≤ ‖z+t*w‖ := by
    have := norm_sub_norm_le z (-(t*w))
    rw [norm_neg, sub_neg_eq_add] at this; linarith
  have ne : z+t*w ≠ 0 := norm_pos_iff.1 ((half_pos n).trans_le low)
  rw [invShift, inv_sub_inv ne hz, show z-(z+t*w) = -(t*w) by ring, norm_div, norm_neg, norm_mul (z+t*w),
    div_le_iff₀ (by positivity)]
  calc _ ≤ δ*(‖z‖*(‖z‖/2)) := tw.trans b
    _ ≤ δ*(‖z+t*w‖*‖z‖) := by rw [mul_comm ‖z‖]; gcongr

/-- Uniformity in the offset only requires convergence of the center. -/
lemma moving_invShift_close {z : ℂ} {a t : ℕ → ℂ} (hz : z ≠ 0)
    (ha : Tendsto a atTop (𝓝 z)) (ht : Tendsto t atTop (𝓝 0)) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ, ‖invShift (a n) (t n) w-z⁻¹‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 (continuousAt_inv₀ hz) δ hδ
  have small := (tendsto_iff_norm_sub_tendsto_zero.1 ha).add (ht.norm.mul_const |ρ|)
  simp only [norm_zero, zero_mul, add_zero] at small
  filter_upwards [small.eventually_lt_const hε] with n hn w hw
  rw [invShift, ← dist_eq_norm]
  refine (h ?_).le
  rw [dist_eq_norm, show a n+t n*w-z = (a n-z)+t n*w by ring]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hn)
  rw [norm_mul]
  gcongr
  exact (mem_closedBall_zero_iff.1 hw).trans (le_abs_self ρ)

/-- min(|x|,|x|²) is large if |x| is. -/
lemma min_sq_ge {a x : ℝ} (ha : 0 < a) (h : a ≤ x) : min a (a^2) ≤ min x (x^2) := by gcongr

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
  {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {W : ∀ n, ι → Ω n → ℝ}
  {z : ι → ℂ} {a₀ a₁ : ℕ → ι → ℂ} {t : ℕ → ℂ} {f : ℂ → ℝ} {ρ : ℝ}

/-- The error ξ_κ is small in probability for large κ. -/
lemma SplitInput.error_small (h : SplitInput P Q l H W z t a₀) (r : ι) (tf : Test f) (hρ : tsupport f ⊆ closedBall 0 ρ)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) : ∀ᶠ κ in atTop, ∀ᶠ n in atTop,
      (P n).real {ω | θ ≤ ‖splitError κ (Q n r ω) (l n r) (invShift (a₀ n r) (t n)) f‖} ≤ η := by
  let a := min θ (θ^2)
  have a0 : 0 < a := by positivity
  filter_upwards [h.rigid r f tf (a*η/4) (by positivity), eventually_gt_atTop 0] with κ hκ κ0
  filter_upwards [hκ, (h.weight_one r (1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos hη)),
    moving_invShift_close (h.direction r) (h.converges r) h.shift ρ one_pos] with n hn hw hs
  have mu : Measurable (invShift (a₀ n r) (t n)) := by unfold invShift; fun_prop
  obtain ⟨B, hB⟩ := splitError_bounded (N := N n) κ0 (l n r) (u := invShift (a₀ n r) (t n)) (C := 1+‖(z r)⁻¹‖)
    (fun w hw => by
      have := norm_add_le (invShift (a₀ n r) (t n) w-(z r)⁻¹) (z r)⁻¹
      rw [sub_add_cancel] at this
      linarith [hs w (hρ hw)]) tf
  have m := (measurable_splitError (h.measurable_pencil n r) κ0 (l n r) mu tf).norm
  have i : Integrable (fun ω => W n r ω*min ‖splitError κ (Q n r ω) (l n r) (invShift (a₀ n r) (t n)) f‖
      (‖splitError κ (Q n r ω) (l n r) (invShift (a₀ n r) (t n)) f‖^2)) (P n) := by
    refine Integrable.of_bound (C := B) ((h.measurable_weight n r).mul
      (m.min (m.pow_const 2))).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h.weight_nonneg n r ω) (by positivity))]
    exact (mul_le_of_le_one_left (by positivity) (h.weight_le_one n r ω)).trans ((min_le_left _ _).trans (hB _))
  have k := weight_markov (h.weight_nonneg n r) (fun ω => by positivity) i a0
  refine ((measureReal_mono fun ω hω => min_sq_ge hθ hω).trans k).trans ?_
  have : 2/a*∫ ω, W n r ω*min ‖splitError κ (Q n r ω) (l n r) (invShift (a₀ n r) (t n)) f‖
      (‖splitError κ (Q n r ω) (l n r) (invShift (a₀ n r) (t n)) f‖^2) ∂P n ≤ 2/a*(a*η/4) := by gcongr
  have e : 2/a*(a*η/4) = η/2 := by field_simp; norm_num
  linarith

/-- The integral of (Y_w²-k)₊ over the disk is small in probability for large k. -/
lemma SplitInput.tail_small (h : SplitInput P Q l H W z t a₀) (r : ι) {κ : ℝ} (hκ : 1 ≤ κ) (ρ0 : 0 ≤ ρ)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) : ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (P n).real {ω | θ ≤ ∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0} ≤ η := by
  have κ0 : 0 < κ := one_pos.trans_le hκ
  set v := π*ρ^2
  have v0 : 0 ≤ v := by positivity
  obtain ⟨k₀, hk₀⟩ := h.tail r κ hκ ρ (θ*η/(4*(v+1))) (by positivity)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  filter_upwards [hk₀, (h.weight_one r (1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos hη))] with n hn hw
  have ml := measurable_level (κ := κ) (h.measurable_pencil n r) (l n r)
  have mE : Measurable fun p : Ω n × ℂ => W n r p.1*max (pencilLevel κ (Q n r p.1) (l n r) p.2^2-k) 0 :=
    ((h.measurable_weight n r).comp measurable_fst).mul (((ml.pow_const 2).sub_const k).max measurable_const)
  have fin : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) ρ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have iE : Integrable (fun p : Ω n × ℂ => W n r p.1*max (pencilLevel κ (Q n r p.1) (l n r) p.2^2-k) 0)
      ((P n).prod (volume.restrict (closedBall 0 ρ))) := by
    refine Integrable.of_bound (C := (Fintype.card (N n)/κ)^2+|k|) mE.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h.weight_nonneg n r _) (le_max_right _ _))]
    refine (mul_le_of_le_one_left (le_max_right _ _) (h.weight_le_one n r _)).trans (max_le ?_ (by positivity))
    have := pow_le_pow_left₀ (pencilLevel_nonneg κ0 (Q n r p.1) (l n r) p.2) (pencilLevel_le κ0 _ _ _) 2
    linarith [neg_abs_le k]
  have e (ω) : ∫ w in closedBall 0 ρ, W n r ω*max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0 =
      W n r ω*∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0 := integral_const_mul _ _
  have i := iE.integral_prod_left
  simp only [e] at i
  have total : ∫ ω, W n r ω*(∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0) ∂P n ≤
      θ*η/(4*(v+1))*v := by
    simp only [← e]
    rw [integral_integral_swap iE]
    calc _ ≤ ∫ _ in closedBall (0:ℂ) ρ, θ*η/(4*(v+1)) := by
          refine setIntegral_mono_on iE.integral_prod_right (integrable_const _) measurableSet_closedBall fun w hw => ?_
          refine le_trans (integral_mono (integrable_tail (h.measurable_pencil n r) (h.measurable_weight n r)
            (h.weight_nonneg n r) (h.weight_le_one n r) κ0 (l n r) w k) (integrable_tail (h.measurable_pencil n r)
              (h.measurable_weight n r) (h.weight_nonneg n r) (h.weight_le_one n r) κ0 (l n r) w k₀) fun ω => ?_) (hn w hw)
          have := h.weight_nonneg n r ω
          dsimp only
          gcongr
      _ = _ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_closedBall]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ρ0, ENNReal.coe_toReal,
            NNReal.coe_real_pi]
          ring
  have m := weight_markov (X := fun ω => ∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0)
    (h.weight_nonneg n r) (fun ω => integral_nonneg fun w => le_max_right _ _) i hθ
  refine m.trans ?_
  have a : 2/θ*(θ*η/(4*(v+1))*v) ≤ η/2 := by
    rw [show 2/θ*(θ*η/(4*(v+1))*v) = η/2*(v/(v+1)) by field_simp; norm_num]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have b := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2/θ)
  linarith

/-- **The truncated functional is close to the sum over the zeros**, with high probability. -/
theorem SplitInput.close (h : SplitInput P Q l H W z t a₀) (r : ι) (tf : Test f) (hρ : tsupport f ⊆ closedBall 0 ρ)
    (ρ0 : 0 ≤ ρ) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ κ in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (P n).real {ω | θ < |((pencilZeros (Q n r ω) (l n r)).map f).sum-
        truncated f (z r) ρ κ ε k (Q n r ω) (l n r)|} ≤ η := by
  obtain ⟨S, -, S0, -, hS, -⟩ := tf.derivatives
  filter_upwards [h.error_small r tf hρ (by positivity : 0 < θ/4) (by positivity : 0 < η/3), eventually_ge_atTop 1]
    with κ h1 κ1
  have κ0 : 0 < κ := one_pos.trans_le κ1
  filter_upwards [h.soft r ρ (θ/(4*S)) (by positivity) (η/3) (by positivity), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds κ0)] with ε h2 (ε0 : 0 < ε) hε
  set c := 1+‖(z r)⁻¹‖+κ^2/ε
  have c0 : 0 < c := by positivity
  filter_upwards [h.tail_small r κ1 ρ0 (by positivity : 0 < θ/(4*S*c)) (by positivity : 0 < η/3), eventually_ge_atTop 1]
    with k h3 k1
  have k0 : 0 < k := one_pos.trans_le k1
  set δ := min 1 (θ/(4*S*k*(π*ρ^2+1)))
  have δ0 : 0 < δ := by positivity
  filter_upwards [h1, h2, h3, h.slope, moving_invShift_close (h.direction r) (h.converges r) h.shift ρ δ0] with n a b d hl hs
  refine ((measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add a b)) d))).trans (by linarith)
  by_contra bad
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at bad
  obtain ⟨⟨b1, b2⟩, b3⟩ := bad
  have g := truncated_close (z := z r) tf hS hρ ρ0 ε0 hε k1 (hl r) hs (Q n r ω)
  refine (not_le.2 hω) (g.trans ?_)
  have E0 : 0 ≤ ∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0 :=
    integral_nonneg fun w => le_max_right _ _
  have t1 : S*(δ*k*(π*ρ^2)) ≤ θ/4 := by
    calc _ ≤ S*(θ/(4*S*k*(π*ρ^2+1))*k*(π*ρ^2+1)) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = _ := by field_simp
  have t2 : S*((δ+‖(z r)⁻¹‖+κ^2/ε)*∫ w in closedBall 0 ρ, max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0) ≤ θ/4 := by
    calc _ ≤ S*(c*(θ/(4*S*c))) := by
          have : δ+‖(z r)⁻¹‖+κ^2/ε ≤ c := by have : δ ≤ 1 := min_le_left _ _; simp only [c]; linarith
          gcongr
      _ = _ := by field_simp
  have t3 : S*(∫ w in closedBall 0 ρ, pencilPot ε (Q n r ω) (l n r) w) ≤ θ/4 := by
    calc _ ≤ S*(θ/(4*S)) := by gcongr
      _ = _ := by field_simp
  rw [mul_add, mul_add]
  linarith

end SparseEdge.Eigen
