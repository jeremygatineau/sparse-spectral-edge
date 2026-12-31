module

public import SparseEdge.Nearby.FirstError

@[expose] public section


/-! # The error of the count is small under the weight

Take φ = W Φ(ξ̂) in the first moment, where |Φ| ≤ 1 and Φ is Lipschitz. The main terms combine to E W Φ(ξ̂) ξ, and

    |E W Φ(ξ̂) ξ̂| ≤ C_f ∫ E W [Y_w/κ+(1+Y_w²)/κ²] dw + O(n^(-β/2))

over the disk which contains the support of f (`capped_moment`). The constant C_f does not depend on κ. With
Φ(x) = x̄/(2(1+|x|)) this bounds E W min(|ξ|,|ξ|²) (`raw_small`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real Laplacian
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

/-- The mean of Y/κ+(1+Y²)/κ² under the weight. -/
def loss (d : ℝ) (s : ℕ → ℝ) (κ : ℝ) (z : ℂ) {n : ℕ} (W : Sample n → ℝ) (w : ℂ) : ℝ :=
  ∫ A, W A*(height d (s n) κ (shiftAt z w n) A/κ+(1+height d (s n) κ (shiftAt z w n) A^2)/κ^2) ∂tiltedLaw d s n

/-- The area of the disk. -/
def area (ρ : ℝ) : ℝ := volume.real (closedBall (0:ℂ) ρ)

/-- The constant C_f. It depends on f only through its disk and the bound S for its derivatives. -/
def errorConst (d ρ S : ℝ) : ℝ := S*(2+48*S*√d*area ρ)

lemma area_nonneg (ρ : ℝ) : 0 ≤ area ρ := measureReal_nonneg

lemma ball_const (ρ c : ℝ) : ∫ _ in closedBall (0:ℂ) ρ, c = area ρ*c := by
  rw [setIntegral_const, smul_eq_mul]; rfl

lemma ball_on {ρ : ℝ} {g : ℂ → ℝ} (c : Continuous g) : IntegrableOn g (closedBall (0:ℂ) ρ) :=
  c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma ball_affine (ρ a c : ℝ) {g : ℂ → ℝ} (cg : Continuous g) :
    ∫ w in closedBall (0:ℂ) ρ, (a*g w+c) = a*(∫ w in closedBall 0 ρ, g w)+area ρ*c := by
  have i : IntegrableOn (fun w => a*g w) (closedBall (0:ℂ) ρ) := ball_on (continuous_const.mul cg)
  have j : IntegrableOn (fun _ => c) (closedBall (0:ℂ) ρ) := ball_on continuous_const
  rw [integral_add i j, integral_const_mul, ball_const]

section one
variable {n : ℕ} {d κ k ρ S : ℝ} {s : ℕ → ℝ} {z : ℂ} {f : ℂ → ℝ} {W : Sample n → ℝ}

lemma height_nonneg (hκ : 0 < κ) (s : ℝ) (z : ℂ) (A : Sample n) : 0 ≤ height d s κ z A :=
  div_nonneg (Resolvent.reg_nonneg hκ _) hκ.le

lemma loss_continuous (hκ : 0 < κ) (d : ℝ) (s : ℕ → ℝ) (z : ℂ) (W : Sample n → ℝ) : Continuous (loss d s κ z W) :=
  mean_continuous fun A => continuous_const.mul (((height_continuous hκ d (s n) z A).div_const _).add
    ((continuous_const.add ((height_continuous hκ d (s n) z A).pow 2)).div_const _))

lemma loss_nonneg (hκ : 0 < κ) (W0 : ∀ A, 0 ≤ W A) (w : ℂ) : 0 ≤ loss d s κ z W w := integral_nonneg fun A => by
  have := height_nonneg (d := d) hκ (s n) (shiftAt z w n) A
  have := W0 A
  simp only [Pi.zero_apply]; positivity

/-- The main error at two shifts is at most the sum of the losses. -/
lemma pair_loss (hκ : 0 < κ) (W0 : ∀ A, 0 ≤ W A) (w w' : ℂ) :
    ∫ A, W A*pairMean κ (units d (s n) (shiftAt z w n) A) (units d (s n) (shiftAt z w' n) A) ∂tiltedLaw d s n ≤
      loss d s κ z W w+loss d s κ z W w' := by
  unfold loss
  rw [← FiniteMean.add]
  refine FiniteMean.mono fun A => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (W0 A)
  unfold pairMean height
  have : 0 ≤ 1/κ^2 := by positivity
  rw [← sub_nonneg]
  calc 0 ≤ 1/κ^2 := this
    _ = _ := by ring

lemma level_loss (hκ : 0 < κ) (W0 : ∀ A, 0 ≤ W A) (w : ℂ) :
    (∫ A, W A*height d (s n) κ (shiftAt z w n) A ∂tiltedLaw d s n)/κ ≤ loss d s κ z W w := by
  rw [← integral_div]
  refine FiniteMean.mono fun A => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (W0 A)

/-- The mean of φ ξ in terms of the two main terms of the first moment. -/
lemma raw_mean (hκ : 0 < κ) {P : Measure (Sample n)} [IsProbabilityMeasure P] (tf : Test f)
    (z1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt z w n‖) (s : ℝ) (φ : Sample n → ℂ) :
    ∫ A, φ A*rawError d s κ z f A ∂P =
      (∫ A, φ A*((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ) ∂P)
      -(π:ℂ)⁻¹*∫ w, dbar f w*((shiftAt z w n)⁻¹*∫ A, φ A*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ) ∂P) := by
  obtain ⟨cq, -⟩ := inverse_shift z1
  let F := fun (A : Sample n) (w : ℂ) => dbar f w*((shiftAt z w n)⁻¹*(φ A*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ)))
  have i (A : Sample n) : Integrable (F A) := dbar_integrable tf (cq.mul (continuous_const.mul
    (Complex.continuous_ofReal.comp ((height_continuous hκ d s z A).pow 2))).continuousOn)
  have a (A : Sample n) : φ A*rawError d s κ z f A =
      φ A*((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ)-(π:ℂ)⁻¹*∫ w, F A w := by
    have e : ∫ w, F A w = φ A*∫ w, dbar f w*((shiftAt z w n)⁻¹*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul (φ A)]
      exact integral_congr_ae (.of_forall fun w => by simp only [F]; ring)
    rw [e, rawError]; ring
  rw [funext a, integral_sub .of_finite .of_finite, integral_const_mul, mean_swap i]
  congr 2
  exact integral_congr_ae (.of_forall fun w => by simp only [F, integral_const_mul])
end one

/-! ### The first moment with the weight W Φ(ξ̂) -/

section moments
variable {d : ℝ} {s κ : ℕ → ℝ} {z : ℕ → ℂ} {ρ β D S : ℝ} {W : ∀ n, Sample n → ℝ} {f : ℂ → ℝ}

/-- The shifts stay away from zero. -/
lemma shift_half (hz : ∀ n, ‖z n‖ = 1) (hρ : 0 ≤ ρ) : ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ → 1/2 ≤ ‖shiftAt (z n) w n‖ := by
  have t := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop (2*ρ+1), eventually_ge_atTop 1] with n h n1 w hw
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  have h : 2*ρ+1 ≤ √(n:ℝ) := h
  have a := (shift_circle (hz n) n1 hw).1
  have b : ρ/√n ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have c := norm_sub_norm_le (z n) (shiftAt (z n) w n)
  rw [norm_sub_rev, hz] at c
  linarith

variable (hd : 1 < d) (hz : ∀ n, ‖z n‖ = 1) (hρ : 0 ≤ ρ) (β0 : 0 < β) (D0 : 0 < D) (W0 : ∀ n A, 0 ≤ W n A) (k1 : ∀ n, 1 ≤ κ n)
  (M : Moments d s κ z ρ β D W) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ)
  (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S)
include hd hz hρ β0 D0 W0 k1 M tf sf hS

/-- The moment of ξ with the factor Φ(ξ̂). -/
theorem raw_moment_with : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u : ℂ → ℂ,
    ContinuousOn u (tsupport f) → (∀ w ∈ tsupport f, ‖u w‖ ≤ 2) → ∀ Φ : ℂ → ℂ, (∀ a, ‖Φ a‖ ≤ 1) → (∀ a b, ‖Φ a-Φ b‖ ≤ ‖a-b‖) →
    let φ := fun A => (W n A : ℂ)*Φ (cappedWith u d (s n) (κ n) (capOf β n) (z n) f A)
    let L := loss d s (κ n) (z n) (W n)
    let e := fun w => (2+24*S*√d*area ρ)*L w+(24*S*√d*(∫ v in closedBall 0 ρ, L v)
      +(D+4*S*area ρ*D)*(n:ℝ)^(-(β/2)))
    (∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖shiftAt (z n) w n*∫ A, φ A*crossTrace (κ n) (units d (s n) (shiftAt (z n) w n) A) ∂tiltedLaw d s n
        +((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂tiltedLaw d s n
        -((n:ℝ)^(-(1/4):ℝ) : ℝ)*∫ A, φ A*((height d (s n) (κ n) (shiftAt (z n) w n) A^2 : ℝ) : ℂ) ∂tiltedLaw d s n‖ ≤
        (n:ℝ)^(-(1/4):ℝ)*e w) ∧
    ‖∫ A, φ A*rawError d (s n) (κ n) (z n) f A ∂tiltedLaw d s n‖ ≤
      errorConst d ρ S*(∫ w in closedBall 0 ρ, loss d s (κ n) (z n) (W n) w)+C*(n:ℝ)^(-(β/2)) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have V0 := area_nonneg ρ
  set V := area ρ with eV
  refine ⟨S*(V*D)*(1+4*S*V), ?_⟩
  filter_upwards [M.trace, M.pair, shift_half hz hρ, eventually_ge_atTop 1] with n tr pr z1 n1 u cu bu Φ Φ1 Φ2
  have kp : 0 < κ n := zero_lt_one.trans_le (k1 n)
  have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
  have z1' : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt (z n) w n‖ := fun w hw => z1 w (mem_closedBall_zero_iff.1 (sf hw))
  set r := (n:ℝ)^(-(β/2)) with er
  set ν := (n:ℝ)^(-(1/4):ℝ) with eν
  have r0 : 0 < r := by positivity
  have νp : 0 < ν := by positivity
  let L := loss d s (κ n) (z n) (W n)
  have cL : Continuous L := loss_continuous kp d s (z n) (W n)
  have L0 (w : ℂ) : 0 ≤ L w := loss_nonneg kp (W0 n) w
  set I := ∫ w in closedBall 0 ρ, L w with eI
  let φ : Sample n → ℂ := fun A => (W n A : ℂ)*Φ (cappedWith u d (s n) (κ n) (capOf β n) (z n) f A)
  let e : ℂ → ℝ := fun w => (2+24*S*√d*V)*L w+(24*S*√d*I+(D+4*S*V*D)*r)
  have ce : Continuous e := (continuous_const.mul cL).add continuous_const
  have rb : (n:ℝ)^(-β) ≤ r := Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
  -- the last error
  have last (w : ℂ) (hw : ‖w‖ ≤ ρ) : (tilt d (s n) n : ℝ)*∫ A, extra (κ n) (stepOf d n) (units d (s n) (shiftAt (z n) w n) A)
      (changeWith u d (s n) (κ n) (capOf β n) (z n) f (W n) Φ A) ∂tiltedLaw d s n ≤ ν*(S*(6*√d*(V*L w+I)+V*(D*r))) := by
    have a := extra_with (z := z n) (s := s n) (k := capOf β n) (P := tiltedLaw d s n) kp (by linarith : 0 < d) tf sf hS cu bu (W0 n) Φ2 w
    have p0 : 0 ≤ (tilt d (s n) n : ℝ) := (tilt d (s n) n).2.1
    refine (mul_le_mul_of_nonneg_left a p0).trans ?_
    rw [mul_left_comm, ← integral_const_mul]
    have c : Continuous fun w' => (tilt d (s n) n : ℝ)*∫ A, W n A*pairTotal (κ n) (capOf β n) (stepOf d n)
        (units d (s n) (shiftAt (z n) w n) A) (units d (s n) (shiftAt (z n) w' n) A) ∂tiltedLaw d s n :=
      continuous_const.mul (mean_continuous fun A => continuous_const.mul (total_continuous kp _ _ _ _ (z n) _ A))
    have cG : Continuous fun w' => ν*(6*√d*(L w+L w')+D*r) :=
      continuous_const.mul ((continuous_const.mul (continuous_const.add cL)).add continuous_const)
    have b : _ ≤ ∫ w' in closedBall (0:ℂ) ρ, ν*(6*√d*(L w+L w')+D*r) :=
      setIntegral_mono_on (ball_on (ρ := ρ) c) (ball_on (ρ := ρ) cG) measurableSet_closedBall fun w' hw' =>
        (pr w w' hw (mem_closedBall_zero_iff.1 hw')).trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (pair_loss (d := d) (s := s) (z := z n) kp (W0 n) w w') (by positivity)) le_rfl) νp.le)
    have g : ∫ w' in closedBall (0:ℂ) ρ, ν*(6*√d*(L w+L w')+D*r) = ν*(6*√d*(V*L w+I)+V*(D*r)) := by
      have q := ball_affine ρ (ν*(6*√d)) (ν*(6*√d*L w+D*r)) cL
      calc _ = ∫ w' in closedBall (0:ℂ) ρ, (ν*(6*√d)*L w'+ν*(6*√d*L w+D*r)) := by congr 1; funext w'; ring
        _ = _ := by rw [q]; ring
    rw [g] at b
    exact (mul_le_mul_of_nonneg_left b S0).trans_eq (by ring)
  have φW (A : Sample n) : ‖φ A‖ ≤ W n A := by
    simp only [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W0 n A)]
    exact mul_le_of_le_one_right (W0 n A) (Φ1 _)
  have ie : Integrable fun w => ‖dbar f w‖*e w := by
    refine (dbar_integrable tf (Complex.continuous_ofReal.comp ce).continuousOn).norm.congr (.of_forall fun w => ?_)
    have : 0 ≤ e w := by
      have := L0 w
      have : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun w _ => L0 w
      simp only [e]; positivity
    change ‖dbar f w*((e w : ℝ) : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this]
  have point :
    ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖shiftAt (z n) w n*∫ A, φ A*crossTrace (κ n) (units d (s n) (shiftAt (z n) w n) A) ∂tiltedLaw d s n
        +((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂tiltedLaw d s n
        -((n:ℝ)^(-(1/4):ℝ) : ℝ)*∫ A, φ A*((height d (s n) (κ n) (shiftAt (z n) w n) A^2 : ℝ) : ℂ) ∂tiltedLaw d s n‖ ≤
        (n:ℝ)^(-(1/4):ℝ)*e w := by
    intro w hw
    refine (tr w hw φ φW _ (changes_product (W0 n) fun A => Φ1 _)).trans ?_
    have a := last w hw
    have b := level_loss (d := d) (s := s) (z := z n) kp (W0 n) w
    have c := mul_le_mul_of_nonneg_left rb D0.le
    have t : 2*(∫ A, W n A*height d (s n) (κ n) (shiftAt (z n) w n) A ∂tiltedLaw d s n)/κ n ≤ 2*L w := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left b zero_le_two
    calc _ ≤ ν*(2*L w+D*r)+4*(ν*(S*(6*√d*(V*L w+I)+V*(D*r)))) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add t c) νp.le) (mul_le_mul_of_nonneg_left a (by norm_num))
      _ = ν*e w := by simp only [e]; ring
  refine ⟨point, ?_⟩
  have m := mass_moment (d := d) (s := s n) (z := z n) n1 kp (P := tiltedLaw d s n) tf (φ := φ) (e := e) ie z1'
    fun w hw => point w (mem_closedBall_zero_iff.1 (sf hw))
  rw [← raw_mean kp tf z1' (s n) φ] at m
  refine m.trans ?_
  have π1 : 2/π ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  have e0 (w : ℂ) : 0 ≤ e w := by
    have := L0 w
    have : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun w _ => L0 w
    simp only [e]; positivity
  have fin : ∫ w, ‖dbar f w‖*e w ≤ S*∫ w in closedBall 0 ρ, e w := by
    refine (Real.le_norm_self _).trans (ball_norm (S := S) (ρ := ρ) (g := fun w => ‖dbar f w‖*e w) ce (fun w _ => ?_)
      fun w hw => ?_)
    · rw [norm_mul, norm_norm, Real.norm_of_nonneg (e0 w)]
      exact mul_le_mul_of_nonneg_right (hS w).1 (e0 w)
    · rw [dbar_support fun c => hw (sf c), norm_zero, zero_mul]
  have val : ∫ w in closedBall 0 ρ, e w = (2+24*S*√d*V)*I+V*(24*S*√d*I+(D+4*S*V*D)*r) := ball_affine ρ _ _ cL
  refine (mul_le_of_le_one_left (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (e0 w)) π1).trans (fin.trans ?_)
  rw [val, errorConst, ← eV]
  exact le_of_eq (by ring)

/-- The moment of ξ with the factor Φ(ξ̂). -/
theorem raw_moment : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ Φ : ℂ → ℂ, (∀ a, ‖Φ a‖ ≤ 1) → (∀ a b, ‖Φ a-Φ b‖ ≤ ‖a-b‖) →
    ‖∫ A, (W n A : ℂ)*Φ (cappedError d (s n) (κ n) (capOf β n) (z n) f A)*rawError d (s n) (κ n) (z n) f A ∂tiltedLaw d s n‖ ≤
      errorConst d ρ S*(∫ w in closedBall 0 ρ, loss d s (κ n) (z n) (W n) w)+C*(n:ℝ)^(-(β/2)) := by
  obtain ⟨C, h⟩ := raw_moment_with hd hz hρ β0 D0 W0 k1 M tf sf hS
  refine ⟨C, ?_⟩
  filter_upwards [h, shift_half hz hρ] with n hn z1 Φ Φ1 Φ2
  obtain ⟨cu, bu⟩ := inverse_shift (f := f) fun w hw => z1 w (mem_closedBall_zero_iff.1 (sf hw))
  exact (hn _ cu bu Φ Φ1 Φ2).2

omit hd in
/-- The capped error is close to the error. -/
theorem capped_close : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∫ A, W n A*‖rawError d (s n) (κ n) (z n) f A-cappedError d (s n) (κ n) (capOf β n) (z n) f A‖ ∂tiltedLaw d s n ≤
      C*(n:ℝ)^(-(β/2)) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have V0 := area_nonneg ρ
  refine ⟨S*(area ρ*(2*D)), ?_⟩
  have t := (tendsto_rpow_atTop (half_pos β0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [M.tail, shift_half hz hρ, t.eventually_ge_atTop D, eventually_ge_atTop 1] with n tl z1 kD n1
  have kp : 0 < κ n := zero_lt_one.trans_le (k1 n)
  have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
  have z1' : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt (z n) w n‖ := fun w hw => z1 w (mem_closedBall_zero_iff.1 (sf hw))
  have kD : D ≤ capOf β n := kD
  let Y : ℂ → Sample n → ℝ := fun w A => height d (s n) (κ n) (shiftAt (z n) w n) A
  have cY (A : Sample n) : Continuous fun w => Y w A := height_continuous kp d (s n) (z n) A
  have Y0 (w : ℂ) (A : Sample n) : 0 ≤ Y w A := height_nonneg kp _ _ A
  have k0 : 0 ≤ capOf β n := D0.le.trans kD
  have g0 (w : ℂ) (A : Sample n) : 0 ≤ Y w A^2-cap (capOf β n) (Y w A) :=
    sub_nonneg.2 (pow_le_pow_left₀ (le_min (Y0 w A) k0) (min_le_left _ _) 2)
  have cg (A : Sample n) : Continuous fun w => Y w A^2-cap (capOf β n) (Y w A) :=
    ((cY A).pow 2).sub ((cap_continuous _).comp (cY A))
  have pt (A : Sample n) : ‖rawError d (s n) (κ n) (z n) f A-cappedError d (s n) (κ n) (capOf β n) (z n) f A‖ ≤
      S*∫ w in closedBall 0 ρ, (Y w A^2-cap (capOf β n) (Y w A)) := by
    have q := quotient_step (z := z n) (n := n) tf sf hS z1' ((cap_continuous (capOf β n)).comp (cY A)) ((cY A).pow 2) (cg A)
      fun w _ => (abs_of_nonneg (g0 w A)).le
    rw [rawError, cappedError, cappedWith, sub_sub_sub_cancel_left, norm_sub_rev]
    exact q
  have r : (n:ℝ)^(-(β/2)) = 1/capOf β n := by rw [capOf, Real.rpow_neg (by linarith), one_div]
  calc _ ≤ ∫ A, S*(∫ w in closedBall 0 ρ, W n A*(Y w A^2-cap (capOf β n) (Y w A))) ∂tiltedLaw d s n :=
        FiniteMean.mono fun A => by
          rw [integral_const_mul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (pt A) (W0 n A)
    _ = S*∫ w in closedBall 0 ρ, (∫ A, W n A*(Y w A^2-cap (capOf β n) (Y w A)) ∂tiltedLaw d s n) := by
        rw [integral_const_mul, mean_ball fun A => (cg A).const_mul _]
    _ ≤ S*∫ w in closedBall (0:ℂ) ρ, 2*D*(n:ℝ)^(-(β/2)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (ball_on (mean_continuous fun A => (cg A).const_mul _))
          (ball_on continuous_const) measurableSet_closedBall fun w hw => ?_) S0
        refine (FiniteMean.mono fun A => ?_).trans ((tl w (mem_closedBall_zero_iff.1 hw) _ kD).trans ?_)
        · refine mul_le_mul_of_nonneg_left ?_ (W0 n A)
          by_cases h : capOf β n < Y w A
          · rw [Set.indicator_of_mem (by exact h)]
            exact sub_le_self _ (sq_nonneg _)
          · rw [Set.indicator_of_notMem (by exact h), cap, min_eq_left (not_lt.1 h), sub_self]
        · rw [← r]
          have : (n:ℝ)^(-β) ≤ (n:ℝ)^(-(β/2)) := Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
          nlinarith
    _ = _ := by rw [ball_const]; ring

/-- **The first moment with the weight W Φ(ξ̂)**: the bound for E W Φ(ξ̂) ξ̂. -/
theorem capped_moment : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ Φ : ℂ → ℂ, (∀ a, ‖Φ a‖ ≤ 1) → (∀ a b, ‖Φ a-Φ b‖ ≤ ‖a-b‖) →
    ‖∫ A, (W n A : ℂ)*Φ (cappedError d (s n) (κ n) (capOf β n) (z n) f A)*cappedError d (s n) (κ n) (capOf β n) (z n) f A
      ∂tiltedLaw d s n‖ ≤
      errorConst d ρ S*(∫ w in closedBall 0 ρ, loss d s (κ n) (z n) (W n) w)+C*(n:ℝ)^(-(β/2)) := by
  obtain ⟨C, h⟩ := raw_moment hd hz hρ β0 D0 W0 k1 M tf sf hS
  obtain ⟨C', h'⟩ := capped_close hz hρ β0 D0 W0 k1 M tf sf hS
  refine ⟨C+C', ?_⟩
  filter_upwards [h, h'] with n h h' Φ Φ1 Φ2
  have a := h Φ Φ1 Φ2
  let ξ := rawError (n := n) d (s n) (κ n) (z n) f
  let ξ' := cappedError (n := n) d (s n) (κ n) (capOf β n) (z n) f
  have e : ∫ A, (W n A : ℂ)*Φ (ξ' A)*ξ' A ∂tiltedLaw d s n = (∫ A, (W n A : ℂ)*Φ (ξ' A)*ξ A ∂tiltedLaw d s n)
      -∫ A, (W n A : ℂ)*Φ (ξ' A)*(ξ A-ξ' A) ∂tiltedLaw d s n := by
    rw [← integral_sub .of_finite .of_finite]; congr 1; funext A; ring
  have b : ‖∫ A, (W n A : ℂ)*Φ (ξ' A)*(ξ A-ξ' A) ∂tiltedLaw d s n‖ ≤ ∫ A, W n A*‖ξ A-ξ' A‖ ∂tiltedLaw d s n :=
    norm_integral_le_of_norm_le .of_finite (.of_forall fun A => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W0 n A)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (W0 n A) (Φ1 _)) (norm_nonneg _))
  change ‖∫ A, (W n A : ℂ)*Φ (ξ' A)*ξ' A ∂tiltedLaw d s n‖ ≤ _
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add a (b.trans h')).trans_eq (by ring))
end moments

end SparseEdge.Nearby.First
