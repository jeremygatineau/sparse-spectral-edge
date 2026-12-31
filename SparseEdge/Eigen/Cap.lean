module

public import SparseEdge.Eigen.SplitApprox
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The error with constant denominator

For a fixed width, uniform integrability bounds the weighted mean of the integral of Y².
Thus replacing the denominator z + tw by z costs o(1). The square of the capped norm is
at most min(|ξ|, |ξ|²), giving the exponent 1/3 for both pencils. -/

open MeasureTheory Matrix Filter Topology Metric Set
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
  {Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ℂ} {W : ∀ n, Ω n → ℝ}
  {z : ℂ} {t : ℕ → ℂ} {f : ℂ → ℝ}

attribute [local irreducible] pencilLevel

/-- The common conversion of rates. -/
theorem cap_rate (tf : Test f) (mQ : ∀ n, Measurable (Q n)) (mW : ∀ n, Measurable (W n))
    (W0 : ∀ n ω, 0 ≤ W n ω) (W1 : ∀ n ω, W n ω ≤ 1)
    (one : Tendsto (fun n => (P n).real {ω | W n ω ≤ 1-1/2}) atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, l n ≠ 0) (hz : z ≠ 0) (ht : Tendsto t atTop (𝓝 0))
    (tail : ∀ κ ≥ (1:ℝ), ∀ ρ : ℝ, ∀ ε > 0, ∃ k : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ ω, W n ω*max (pencilLevel κ (Q n ω) (l n) w^2-k) 0 ∂P n ≤ ε)
    {C : ℝ} (_C0 : 0 ≤ C) (rate : ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
      ∫ ω, W n ω*min ‖splitError κ (Q n ω) (l n) (invShift z (t n)) f‖
        (‖splitError κ (Q n ω) (l n) (invShift z (t n)) f‖^2) ∂P n ≤ C*κ^(-(2/3):ℝ)+δ) :
    ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
      ∫ ω, min 1 ‖splitError κ (Q n ω) (l n) (fun _ => z⁻¹) f‖ ∂P n ≤ (2*C+5)*κ^(-(1/3):ℝ)+δ := by
  intro κ κ1 δ δ0
  have κ0 : 0 < κ := by linarith
  let b := κ^(-(1/3):ℝ)
  have b0 : 0 < b := by positivity
  have b2 : κ^(-(2/3):ℝ) = b^2 := by unfold b; rw [← Real.rpow_mul_natCast κ0.le]; norm_num
  obtain ⟨S, -, S0, -, hS, -⟩ := tf.derivatives
  obtain ⟨ρ, hf⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := tail κ κ1 ρ 1 one_pos
  let D := closedBall (0:ℂ) ρ
  let V := volume.real D
  have V0 : 0 ≤ V := measureReal_nonneg
  let a := b/(2*S*(V*(1+|k|)+1))
  have a0 : 0 < a := by positivity
  filter_upwards [hl, hk, ht.eventually (invShift_close hz ρ a0), one.eventually_le_const b0,
    rate κ κ1 (b^2) (by positivity)] with n ln hn hs hw hr
  have fin : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let Y (ω : Ω n) (w : ℂ) := pencilLevel κ (Q n ω) (l n) w^2
  have mY := (measurable_level (κ := κ) (mQ n) (l n)).pow_const 2
  have iY : Integrable (fun p : Ω n × ℂ => W n p.1*Y p.1 p.2) ((P n).prod (volume.restrict D)) := by
    refine Integrable.of_bound (C := (Fintype.card (N n)/κ)^2)
      (((mW n).comp measurable_fst).mul mY).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (W0 n _) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (W1 n _)).trans
      (pow_le_pow_left₀ (pencilLevel_nonneg κ0 _ _ _) (pencilLevel_le κ0 _ _ _) 2)
  let J (ω : Ω n) := ∫ w in D, W n ω*Y ω w
  have iJ : Integrable J (P n) := iY.integral_prod_left
  have j : ∫ ω, J ω ∂P n ≤ V*(1+|k|) := by
    unfold J
    rw [integral_integral_swap iY]
    calc _ ≤ ∫ _ in D, 1+|k| := by
          refine setIntegral_mono_on iY.integral_prod_right (integrable_const _) measurableSet_closedBall fun w h => ?_
          have I := integrable_tail (P := P n) (mQ n) (mW n) (W0 n) (W1 n) κ0 (l n) w k
          refine (integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (W0 n ω) (sq_nonneg _))
            (I.add (integrable_const |k|)) (.of_forall fun ω => ?_)).trans ?_
          · change W n ω*Y ω w ≤ W n ω*max (Y ω w-k) 0+|k|
            nlinarith [mul_le_mul_of_nonneg_left (le_max_left (Y ω w-k) 0) (W0 n ω),
              mul_le_mul_of_nonneg_left (le_abs_self k) (W0 n ω), mul_le_of_le_one_left (abs_nonneg k) (W1 n ω)]
          · simp only [Pi.add_apply]
            rw [integral_add I (integrable_const _)]
            simpa using add_le_add_left (hn w h) |k|
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  let u := invShift z (t n)
  have mu : Measurable u := by unfold u invShift; fun_prop
  have hu (w) (h : w ∈ tsupport f) : ‖u w‖ ≤ a+‖z⁻¹‖ := by
    have := norm_add_le (u w-z⁻¹) z⁻¹
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add_left (hs w (hf h)) _)
  let x (ω : Ω n) := ‖splitError κ (Q n ω) (l n) u f‖
  let y (ω : Ω n) := ‖splitError κ (Q n ω) (l n) (fun _ => z⁻¹) f‖
  let L (ω : Ω n) := W n ω*min (x ω) (x ω^2)
  have pos (ω) : 0 ≤ L ω := mul_nonneg (W0 n _) (le_min (norm_nonneg _) (sq_nonneg _))
  have iL : Integrable L (P n) := by
    obtain ⟨B, hB⟩ := splitError_bounded (N := N n) κ0 (l n) hu tf
    have mx := (measurable_splitError (mQ n) κ0 (l n) mu tf).norm
    refine Integrable.of_bound (C := B) ((mW n).mul (mx.min (mx.pow_const 2))).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pos ω)]
    exact (mul_le_of_le_one_left (le_min (norm_nonneg _) (sq_nonneg _)) (W1 n ω)).trans
      ((min_le_left _ _).trans (hB _))
  let E := {ω | W n ω ≤ 1-1/2}
  have me : MeasurableSet E := measurableSet_le (mW n) measurable_const
  have ie := (integrable_const (μ := P n) (1:ℝ)).indicator me
  have point (ω) : min 1 (y ω) ≤ E.indicator (fun _ => (1:ℝ)) ω+b+(2/b)*L ω+2*S*a*J ω := by
    have j0 : 0 ≤ J ω := integral_nonneg fun w => mul_nonneg (W0 n ω) (sq_nonneg _)
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      have := pos ω
      exact (min_le_left _ _).trans (by linarith [show 0 ≤ 2/b*L ω by positivity, show 0 ≤ 2*S*a*J ω by positivity])
    rw [indicator_of_notMem h]
    have w : 1 ≤ 2*W n ω := by change ¬ W n ω ≤ 1-1/2 at h; linarith
    have diff : y ω ≤ x ω+2*S*a*J ω := by
      have i1 := (count_split tf κ0 ln (Q n ω) mu hu).1
      have i2 := (count_split tf κ0 ln (Q n ω) (measurable_const (a := z⁻¹))
        (C := ‖z⁻¹‖) (fun _ _ => le_rfl)).1
      let F (v : ℂ) := dbar f v*(u v-z⁻¹)*((Y ω v : ℝ):ℂ)
      have eq : splitError κ (Q n ω) (l n) (fun _ => z⁻¹) f =
          splitError κ (Q n ω) (l n) u f+(π:ℂ)⁻¹*∫ v, F v := by
        simp only [F, Y, mul_sub, sub_mul]
        rw [integral_sub i1 i2, splitError, splitError]; ring
      unfold y
      rw [eq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have p : ‖(π:ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) p).trans ?_
      have out (v) (hv : v ∉ D) : F v = 0 := by
        simp [F, Test.dbar_zero (show v ∉ tsupport f from fun c => hv (hf c))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
      unfold J
      rw [← integral_const_mul]
      have cy : Continuous (Y ω) := (pencilLevel_continuous κ0 (Q n ω) (l n)).pow 2
      refine norm_integral_le_of_norm_le (((cy.continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℂ) ρ)).const_mul (W n ω)).const_mul (2*S*a))
        ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun v hv => ?_))
      have y0 : 0 ≤ Y ω v := sq_nonneg _
      unfold F
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg y0]
      calc _ ≤ S*a*Y ω v := by gcongr; exact (hS v).1; exact hs v hv
        _ ≤ S*a*Y ω v*(2*W n ω) := le_mul_of_one_le_right (by positivity) w
        _ = _ := by ring
    have xx : min 1 (x ω) ≤ b+2/b*L ω := by
      have x0 : 0 ≤ x ω := norm_nonneg _
      have m : min (x ω) (x ω^2) ≤ 2*L ω := by
        unfold L; rw [← mul_assoc]; exact le_mul_of_one_le_left (by positivity) w
      rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ b0]
      refine le_trans ?_ m
      rcases le_total (x ω) 1 with p | p
      · rw [min_eq_right p]; exact le_min (by nlinarith) (by nlinarith [sq_nonneg (x ω-b)])
      · rw [min_eq_left p]; exact le_min (by nlinarith [sq_nonneg (1-b)]) (by nlinarith [sq_nonneg (1-b)])
    rw [zero_add]
    rcases le_total 1 (x ω) with p | p
    · rw [min_eq_left p] at xx
      exact (min_le_left _ _).trans (by linarith [show 0 ≤ 2*S*a*J ω by positivity])
    · rw [min_eq_right p] at xx
      exact (min_le_right _ _).trans (by linarith)
  refine (integral_mono_of_nonneg (.of_forall fun ω => le_min zero_le_one (norm_nonneg _))
    (((ie.add (integrable_const b)).add (iL.const_mul (2/b))).add (iJ.const_mul (2*S*a)))
    (.of_forall point)).trans ?_
  rw [integral_add' ((ie.add (integrable_const b)).add (iL.const_mul _)) (iJ.const_mul _),
    integral_add' (ie.add (integrable_const b)) (iL.const_mul _), integral_add' ie (integrable_const _),
    show (∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂P n) = (P n).real E from integral_indicator_one me, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  rw [b2] at hr
  have r : 2/b*(∫ ω, L ω ∂P n) ≤ 2*(C+1)*b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ b0]; change ∫ ω, L ω ∂P n ≤ _ at hr; linarith
  have q : 2*S*a*(∫ ω, J ω ∂P n) ≤ b := by
    refine (mul_le_mul_of_nonneg_left (j.trans (le_add_of_nonneg_right zero_le_one)) (by positivity : 0 ≤ 2*S*a)).trans_eq ?_
    unfold a; field_simp
  change (P n).real E ≤ b at hw
  change _ ≤ (2*C+5)*b+δ
  linarith

end SparseEdge.Eigen
