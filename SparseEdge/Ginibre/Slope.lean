module

public import SparseEdge.Ginibre.Rigid

@[expose] public section


/-! # The Ginibre pencil with a slope that does not depend on p

The slope l = -z̄L/T of the pencil K'_w depends on p through L. For random p we take the slope at p = 0,

    l₀ = -z̄ √(m/T),       K''_w = L(p) + √T N - l₀ w,

so only the constant matrix depends on p. This is the pencil K' at the point θw with θ = √(1+p/T) (`pencil_slope`).
The bounds at fixed p hold for K'' as well: `slope_third` for the third moment of Y_w, and for the error ξ_κ with the
weight 1/(z+w/T) and the mass μ_κ(f)

    E min(|ξ_κ|, |ξ_κ|²) ≤ C (1+|p|) (κ^(-2/3) + κ^(8/3)/T² + κ^(2/3)|p|/T)                             (`slope_error`),
    E |μ_κ(f)| ≤ C (1+|p|) κ^(8/3)                                                                   (`slope_mass`).

The last term of the first bound comes from the weight θ/(z+θw/T) in `error_second`, which differs from 1/(z+w/T) by
O(|p|/T). -/

open MeasureTheory Matrix Finset Metric
open scoped Real Laplacian Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

/-- **The slope l₀.** The third moment of Y_w. -/
theorem slope_third {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (N : Noise) (ϑ : ℝ) (m : ℕ)
    (T p κ : ℝ) (z w : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → ‖w‖ ≤ ρ → 1 ≤ κ →
      expect N (scalar T p m) T (fun Q : Matrix (Fin m) (Fin m) ℂ => pencilLevel κ Q (slope z T m) w^3)
        ≤ C*((1+|p|)^(3/2:ℝ)+κ) := by
  obtain ⟨C, T₀, C1, T1, H⟩ := model_third hc (show 0 ≤ 2*ρ by linarith)
  refine ⟨C, T₀, C1, T1, fun N ϑ m T p κ z w hN hT h hw hκ => ?_⟩
  have T0 : 0 < T := by linarith
  have s : 0 < T+p := by linarith [(abs_le.1 h.small).1]
  simp only [pencilLevel, pencil_slope T0 s]
  exact H N ϑ m T p κ z _ hN hT h (stretch_ball T0 h.small hw) hκ

/-- The two weights are close. -/
lemma shift_near {z w : ℂ} {T θ ρ : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ ρ) (hT : 4*ρ < T) (θ1 : 1/2 ≤ θ) (θ2 : θ ≤ 2) :
    ‖modelShift z T θ w-invShift z (1/T : ℝ) w‖ ≤ 4*|θ-1| ∧ ‖modelShift z T θ w‖ ≤ 4 := by
  have ρ0 := (norm_nonneg w).trans hw
  have T0 : 0 < T := by linarith
  have low (x : ℝ) (x0 : 0 ≤ x) (x2 : x ≤ 2) : 1/2 ≤ ‖z+(x/T : ℝ)*w‖ := by
    have a : ‖((x/T : ℝ):ℂ)*w‖ ≤ 1/2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ T0]
      nlinarith [norm_nonneg w]
    have := norm_sub_norm_le z (-(((x/T : ℝ):ℂ)*w))
    rw [norm_neg, sub_neg_eq_add, hz] at this
    linarith
  have a := low θ (by linarith) θ2
  have b := low 1 zero_le_one one_le_two
  have a0 : z+(θ/T : ℝ)*w ≠ 0 := norm_pos_iff.1 (by linarith)
  have b0 : z+(1/T : ℝ)*w ≠ 0 := norm_pos_iff.1 (by linarith)
  constructor
  · have e : modelShift z T θ w-invShift z (1/T : ℝ) w
        = ((θ-1 : ℝ):ℂ)*z/((z+(θ/T : ℝ)*w)*(z+(1/T : ℝ)*w)) := by
      rw [modelShift, invShift, invShift, eq_div_iff (mul_ne_zero a0 b0)]
      have : θ*(z+(θ/T : ℝ)*w)⁻¹*((z+(θ/T : ℝ)*w)*(z+(1/T : ℝ)*w)) = θ*(z+(1/T : ℝ)*w) := by field_simp
      have h2 : (z+(1/T : ℝ)*w)⁻¹*((z+(θ/T : ℝ)*w)*(z+(1/T : ℝ)*w)) = z+(θ/T : ℝ)*w := by field_simp
      rw [sub_mul, this, h2]; push_cast; ring
    rw [e, norm_div, norm_mul, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    have : 1/4 ≤ ‖z+(θ/T : ℝ)*w‖*‖z+(1/T : ℝ)*w‖ := by nlinarith
    nlinarith [abs_nonneg (θ-1)]
  · rw [modelShift, invShift, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith

lemma min_split {a b s : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s0 : 0 ≤ s) (h : s ≤ a+b) : min s (s^2) ≤ 2*a^2+2*b := by
  rcases le_total b 1 with c | c
  · refine (min_le_right _ _).trans ?_
    nlinarith [sq_nonneg (a-b)]
  · refine (min_le_left _ _).trans ?_
    nlinarith [sq_nonneg (a-1)]

section
variable {f : ℂ → ℝ} (tf : Test f)
include tf

/-- The integral of |∂̄f| Y². -/
def bulk (f : ℂ → ℝ) (κ : ℝ) {m : ℕ} (l : ℂ) : Matrix (Fin m) (Fin m) ℂ → ℝ :=
  average (fun w => ‖dbar f w‖) (fun Q => (reg κ Q/κ)^2) l

lemma bulk_nice {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (l : ℂ) : Nice (bulk f κ l : Matrix (Fin m) (Fin m) ℂ → ℝ) :=
  nice_average tf.dbar_continuous.norm (dbar_compact tf).norm l (nice_pow (nice_width hκ) 2)

/-- An integral of ∂̄f Y² against a bounded weight. -/
lemma bulk_le {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (l : ℂ) {u : ℂ → ℂ} {b : ℝ}
    (hu : ∀ w ∈ tsupport f, ‖u w‖ ≤ b) :
    ‖(π:ℂ)⁻¹*∫ w, dbar f w*u w*((pencilLevel κ Q l w^2 : ℝ) : ℂ)‖ ≤ b*bulk f κ l Q := by
  have i := average_integrable tf.dbar_continuous.norm (dbar_compact tf).norm l
    (nice_pow (nice_width (n := Fin m) hκ) 2).1 Q
  have p : ‖(π:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) p).trans ?_
  rw [bulk, average, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i.const_mul b) (.of_forall fun w => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul, ← mul_assoc, mul_comm b]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hw : w ∈ tsupport f
  · exact mul_le_mul_of_nonneg_left (hu w hw) (norm_nonneg _)
  · simp [Test.dbar_zero hw]

omit tf in
/-- The mean of the integral of |∂̄f| Y² for the slope l₀. -/
lemma bulk_mean_uniform {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) {B : ℝ} (B0 : 0 ≤ B) : ∃ C T₀, 0 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (f : ℂ → ℝ), Test f → tsupport f ⊆ closedBall 0 ρ → testSize f ≤ B →
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      expect N (scalar T p m) T (bulk f κ (slope z T m) : Matrix (Fin m) (Fin m) ℂ → ℝ) ≤ C*(κ^(2/3:ℝ)*(1+|p|)) := by
  obtain ⟨D, T₀, D1, T1, low⟩ := model_low hc (show 0 ≤ 2*ρ by linarith)
  refine ⟨B*D, T₀, by positivity, T1, fun f tf hf size N ϑ m T p κ z hN hT h hκ => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith
  have s : 0 < T+p := by linarith [(abs_le.1 h.small).1]
  have := expect_average_le tf.dbar_continuous.norm (dbar_compact tf).norm (slope z T m) (fun _ => norm_nonneg _)
    (nice_pow (nice_width (n := Fin m) k0) 2) (fun _ => sq_nonneg _) N (scalar T p m) T
    (e := D*(κ^(1/3:ℝ)*√(1+|p|))^2) fun w hw => by
      have : w ∈ tsupport f := by by_contra c; exact hw (by simp [Test.dbar_zero c])
      have e : (scalar T p m : ℂ)-slope z T m*w = scalar T p m*tilt z T (stretch T p*w) := by
        rw [← level_tilt, slope, rate_zero T0 s]; ring
      rw [e]
      exact (low N ϑ m T p κ z _ hN hT h (stretch_ball T0 h.small (mem_closedBall_zero_iff.1 (hf this))) hκ).2
  have hi : ∫ w, ‖dbar f w‖ ≤ B := le_trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (testSize_integrable tf) (by filter_upwards with w; linarith [norm_nonneg (dbar f w), abs_nonneg ((Δ f) w)])) size
  refine this.trans ((mul_le_mul_of_nonneg_right hi (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul k0.le]
  norm_num; ring

lemma bulk_mean {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) : ∃ C T₀, 0 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      expect N (scalar T p m) T (bulk f κ (slope z T m) : Matrix (Fin m) (Fin m) ℂ → ℝ) ≤ C*(κ^(2/3:ℝ)*(1+|p|)) := by
  obtain ⟨C, T, c, t, h⟩ := bulk_mean_uniform hc hρ (abs_nonneg (testSize f))
  exact ⟨C, T, c, t, h f tf hf (le_abs_self _)⟩

lemma weight_integrable {ρ κ T θ : ℝ} (hκ : 0 < κ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : ρ < T/θ) {z : ℂ}
    (hz : ‖z‖ = 1)
    {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (l : ℂ) :
    Integrable fun w => dbar f w*modelShift z T θ w*((pencilLevel κ Q l w^2 : ℝ) : ℂ) := by
  obtain ⟨c, s⟩ := drift_nice tf hf hz hT
  simp only [drift_eq f hz]
  exact ((continuous_const.mul c).mul (Complex.continuous_ofReal.comp ((pencilLevel_continuous hκ Q l).pow 2))
    ).integrable_of_hasCompactSupport (s.mul_left (f := fun _ => (θ:ℂ))).mul_right

/-- The errors for the two weights are close. -/
lemma error_near {ρ κ T θ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 4*ρ < T)
    (θ1 : 1/2 ≤ θ) (θ2 : θ ≤ 2) {z : ℂ} (hz : ‖z‖ = 1) {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (l : ℂ) :
    ‖splitError κ Q l (invShift z (1/T : ℝ)) f‖
      ≤ ‖splitError κ Q l (modelShift z T θ) f‖+4*(|θ-1|)*bulk f κ l Q := by
  have one : modelShift z T 1 = invShift z (1/T : ℝ) := by funext w; simp [modelShift]
  have i1 := weight_integrable tf hκ hf (θ := θ) (show ρ < T/θ by rw [lt_div_iff₀ (by linarith)]; nlinarith) hz Q l
  have i2 := weight_integrable tf hκ hf (θ := 1) (show ρ < T/1 by rw [div_one]; linarith) hz Q l
  rw [one] at i2
  have e : splitError κ Q l (invShift z (1/T : ℝ)) f = splitError κ Q l (modelShift z T θ) f+(π:ℂ)⁻¹*∫ w, dbar f w
      *(modelShift z T θ w-invShift z (1/T : ℝ) w)*((pencilLevel κ Q l w^2 : ℝ) : ℂ) := by
    simp only [mul_sub, sub_mul]
    rw [integral_sub i1 i2, splitError, splitError]; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_right (bulk_le tf hκ Q l fun w hw =>
    (shift_near hz (mem_closedBall_zero_iff.1 (hf hw)) hT θ1 θ2).1) _)

/-- **Fixed p and the slope l₀** and the weight 1/(z+w/T). The left side is bounded by a bounded
continuous function G of the matrix whose mean is small. -/
theorem slope_error {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      ∃ G : Matrix (Fin m) (Fin m) ℂ → ℝ, Nice G ∧
        (∀ Q, min ‖splitError κ Q (slope z T m) (invShift z (1/T : ℝ)) f‖
          (‖splitError κ Q (slope z T m) (invShift z (1/T : ℝ)) f‖^2) ≤ G Q) ∧
        expect N (scalar T p m) T G ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2+κ^(2/3:ℝ)*(|p|/T))) := by
  obtain ⟨C, T₀, C1, T1, H⟩ := error_second tf hc hρ hf
  obtain ⟨D, T₁, D0, T2, B⟩ := bulk_mean tf hc hρ hf
  refine ⟨2*C+8*D, T₀+T₁+4*ρ, by linarith, by linarith, fun N ϑ m T p κ z hN hT h hκ => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith
  have s : 0 < T+p := by linarith [(abs_le.1 h.small).1]
  obtain ⟨θ1, θ2, θ3⟩ := stretch_near T0 h.small
  have T3 : 2*ρ < T/stretch T p := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have el : slope z T m = stretch T p*rate z T p m := rate_zero T0 s z m
  have n1 : Nice fun Q : Matrix (Fin m) (Fin m) ℂ =>
      ‖splitError κ Q (slope z T m) (modelShift z T (stretch T p)) f‖^2 := by
    simp only [error_parts, el]
    exact (nice_const _).mul ((part_nice tf k0 hρ hf T3 h.unit p m 1).add (part_nice tf k0 hρ hf T3 h.unit p m Complex.I))
  have n2 := bulk_nice tf k0 (m := m) (slope z T m)
  have co (r : ℝ) {F : Matrix (Fin m) (Fin m) ℂ → ℝ} (hF : Nice F) : Nice fun Q => r*F Q := (nice_const r).mul hF
  refine ⟨_, (co 2 n1).add (co (8*(|p|/T)) n2), fun Q => ?_, ?_⟩
  · have b0 : 0 ≤ bulk f κ (slope z T m) Q :=
      average_nonneg tf.dbar_continuous.norm (dbar_compact tf).norm _ (fun _ => norm_nonneg _) (fun _ => sq_nonneg _) Q
    have near := error_near tf k0 hρ hf (show 4*ρ < T by linarith) θ1 θ2 h.unit Q (slope z T m)
    have := min_split (norm_nonneg _) (by positivity) (norm_nonneg _) near
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left θ3 (show (0:ℝ) ≤ 8 by norm_num)) b0
    linarith
  · rw [expect_add (co 2 n1) (co _ n2), expect_mul, expect_mul]
    have a := H N ϑ m T p κ _ z hN (by linarith) h hκ θ1 θ2
    have b := B N ϑ m T p κ z hN (by linarith) h hκ
    rw [← el] at a
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ 8*(|p|/T) by positivity)
    have : 0 ≤ D*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by positivity
    have : 0 ≤ C*((1+|p|)*(κ^(2/3:ℝ)*(|p|/T))) := by positivity
    nlinarith

omit tf in
/-- The mean of the smoothed count at fixed p for the slope l₀. -/
theorem slope_mass_uniform {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) {B : ℝ} (B0 : 0 ≤ B) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (f : ℂ → ℝ), Test f → tsupport f ⊆ closedBall 0 ρ → testSize f ≤ B →
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      ∃ G : Matrix (Fin m) (Fin m) ℂ → ℝ, Nice G ∧ (∀ Q, |∫ w, f w ∂pencilMass κ Q (slope z T m)| ≤ G Q) ∧
        expect N (scalar T p m) T G ≤ C*((1+|p|)*κ^(8/3:ℝ)) := by
  obtain ⟨C, T₀, C1, T1, H⟩ := error_second_uniform hc hρ B0
  obtain ⟨D, T₁, D0, T2, B⟩ := bulk_mean_uniform hc hρ B0
  refine ⟨1+2*C+4*D, T₀+T₁+4*ρ, by linarith, by linarith, fun f tf hf size N ϑ m T p κ z hN hT h hκ => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith
  have s : 0 < T+p := by linarith [(abs_le.1 h.small).1]
  obtain ⟨θ1, θ2, θ3⟩ := stretch_near T0 h.small
  have T3 : 2*ρ < T/stretch T p := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have el : slope z T m = stretch T p*rate z T p m := rate_zero T0 s z m
  have n1 : Nice fun Q : Matrix (Fin m) (Fin m) ℂ =>
      ‖splitError κ Q (slope z T m) (modelShift z T (stretch T p)) f‖^2 := by
    simp only [error_parts, el]
    exact (nice_const _).mul ((part_nice tf k0 hρ hf T3 h.unit p m 1).add (part_nice tf k0 hρ hf T3 h.unit p m Complex.I))
  have n2 := bulk_nice tf k0 (m := m) (slope z T m)
  have n3 : Nice fun Q => 4*bulk f κ (slope z T m) Q := (nice_const 4).mul n2
  have n4 := (nice_const (X := Matrix (Fin m) (Fin m) ℂ) (1:ℝ)).add n1
  refine ⟨_, n4.add n3, fun Q => ?_, ?_⟩
  · have b := bulk_le tf k0 Q (slope z T m) (u := modelShift z T (stretch T p)) (b := 4) fun w hw =>
      (shift_near h.unit (mem_closedBall_zero_iff.1 (hf hw)) (by linarith) θ1 θ2).2
    have a : ((∫ w, f w ∂pencilMass κ Q (slope z T m) : ℝ):ℂ)
        = splitError κ Q (slope z T m) (modelShift z T (stretch T p)) f
        +(π:ℂ)⁻¹*∫ w, dbar f w*modelShift z T (stretch T p) w*((pencilLevel κ Q (slope z T m) w^2 : ℝ) : ℂ) := by
      rw [splitError]; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, a]
    refine (norm_add_le _ _).trans (add_le_add ?_ b)
    nlinarith [sq_nonneg (‖splitError κ Q (slope z T m) (modelShift z T (stretch T p)) f‖-1)]
  · rw [expect_add n4 n3, expect_add (nice_const 1) n1, expect_const, expect_mul]
    have a := H f tf hf size N ϑ m T p κ _ z hN (by linarith) h hκ θ1 θ2
    have b := B f tf hf size N ϑ m T p κ z hN (by linarith) h hκ
    rw [← el] at a
    have k1 : 1 ≤ κ^(8/3:ℝ) := Real.one_le_rpow hκ (by norm_num)
    have k2 : κ^(-(2/3):ℝ) ≤ κ^(8/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
    have k3 : κ^(2/3:ℝ) ≤ κ^(8/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
    have k4 : κ^(8/3:ℝ)/T^2 ≤ κ^(8/3:ℝ) := div_le_self (by linarith) (one_le_pow₀ (by linarith))
    have P1 : 1 ≤ 1+|p| := by linarith [abs_nonneg p]
    generalize κ^(8/3:ℝ) = K at *
    have a' := a.trans (show _ ≤ C*((1+|p|)*(K+K)) by gcongr)
    have b' := b.trans (show _ ≤ D*(K*(1+|p|)) by gcongr)
    have : 1 ≤ (1+|p|)*K := one_le_mul_of_one_le_of_one_le P1 k1
    linarith

theorem slope_mass {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      ∃ G : Matrix (Fin m) (Fin m) ℂ → ℝ, Nice G ∧ (∀ Q, |∫ w, f w ∂pencilMass κ Q (slope z T m)| ≤ G Q) ∧
        expect N (scalar T p m) T G ≤ C*((1+|p|)*κ^(8/3:ℝ)) := by
  obtain ⟨C, T, c, t, h⟩ := slope_mass_uniform hc hρ (abs_nonneg (testSize f))
  exact ⟨C, T, c, t, h f tf hf (le_abs_self _)⟩

end
end SparseEdge.Ginibre
