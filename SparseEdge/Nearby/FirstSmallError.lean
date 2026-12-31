module

public import SparseEdge.Nearby.FirstRigid
public import SparseEdge.Nearby.FirstInputs
public import SparseEdge.Eigen.SplitError

@[expose] public section


/-! # Consequences of the first moment for one weight and one fixed width

`raw_small` bounds E W min(|ξ|,|ξ|²) by the first moment with the function Φ(x) = x̄/(2(1+|x|)) of the capped error.
`raw_truncated` writes the bound with means of bounded functions of the counts, without the weight, and with powers of κ:

    E W min(|ξ|,|ξ|²) ≤ C_f (κ^(-2/3) + κ^(-4/3) ∫ E min(Y_w²,k) dw) + ε.

`mass_mean_bound` bounds the mean number of smoothed zeros in a disk under the weight. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real Laplacian
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

/-! ### The function Φ -/

/-- The function Φ(x) = x̄/(2(1+|x|)). -/
def probe (x : ℂ) : ℂ := (((2*(1+‖x‖))⁻¹ : ℝ) : ℂ)*conj x

lemma probe_norm (x : ℂ) : ‖probe x‖ = ‖x‖/(2*(1+‖x‖)) := by
  have : 0 ≤ (2*(1+‖x‖))⁻¹ := by positivity
  rw [probe, norm_mul, Complex.norm_real, Real.norm_of_nonneg this, RCLike.norm_conj]; ring

lemma probe_le (x : ℂ) : ‖probe x‖ ≤ 1/2 := by
  rw [probe_norm, div_le_iff₀ (by positivity)]; linarith [norm_nonneg x]

lemma probe_lipschitz (x y : ℂ) : ‖probe x-probe y‖ ≤ ‖x-y‖ := by
  have hx := norm_nonneg x; have hy := norm_nonneg y
  have e : probe x-probe y = (((2*(1+‖x‖)*(1+‖y‖))⁻¹ : ℝ) : ℂ)*(((1+‖y‖ : ℝ) : ℂ)*conj (x-y)+((‖y‖-‖x‖ : ℝ) : ℂ)*conj y) := by
    have a : ((1+‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have b : ((1+‖y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    unfold probe
    push_cast at a b ⊢
    rw [map_sub]
    field_simp
    ring
  have b : ‖((1+‖y‖ : ℝ) : ℂ)*conj (x-y)+((‖y‖-‖x‖ : ℝ) : ℂ)*conj y‖ ≤ (1+‖y‖)*‖x-y‖+‖x-y‖*‖y‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), RCLike.norm_conj]
    · rw [norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) hy
  have p : 0 < 2*(1+‖x‖)*(1+‖y‖) := by positivity
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p]
  refine b.trans ?_
  have : 0 ≤ ‖x-y‖ := norm_nonneg _
  have : 0 ≤ ‖x-y‖*(‖x‖*(1+‖y‖)) := by positivity
  linarith

/-- The lower bound for Re Φ(b) b. -/
lemma small_min (a b : ℂ) : min ‖a‖ (‖a‖^2) ≤ 4*(probe b*b).re+2*‖a-b‖ := by
  have hb := norm_nonneg b
  have ha := norm_nonneg a
  have t := norm_sub_norm_le a b
  have e : (probe b*b).re = ‖b‖^2/(2*(1+‖b‖)) := by
    rw [probe, mul_assoc, mul_comm (conj b), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]; ring
  rw [e, mul_div_assoc', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  rcases le_total 1 ‖b‖ with h | h
  · have : min ‖a‖ (‖a‖^2)-2*‖a-b‖ ≤ ‖b‖ := by linarith [min_le_left ‖a‖ (‖a‖^2), norm_nonneg (a-b)]
    calc _ ≤ ‖b‖*(2*(1+‖b‖)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ _ := by nlinarith
  · have : min ‖a‖ (‖a‖^2)-2*‖a-b‖ ≤ ‖b‖^2 := by
      rcases le_total 1 ‖a‖ with h' | h'
      · nlinarith [min_le_left ‖a‖ (‖a‖^2)]
      · nlinarith [min_le_right ‖a‖ (‖a‖^2), norm_nonneg (a-b)]
    calc _ ≤ ‖b‖^2*(2*(1+‖b‖)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg ‖b‖]

/-- The mean of min(|a|,|a|²) in terms of the moment of b with the factor Φ(b). -/
lemma weighted_min {n : ℕ} {P : Measure (Sample n)} [IsProbabilityMeasure P] {W : Sample n → ℝ} (W0 : ∀ A, 0 ≤ W A)
    (a b : Sample n → ℂ) : ∫ A, W A*min ‖a A‖ (‖a A‖^2) ∂P ≤
      4*‖∫ A, (W A : ℂ)*probe (b A)*b A ∂P‖+2*∫ A, W A*‖a A-b A‖ ∂P := by
  have re : ∫ A, W A*(probe (b A)*b A).re ∂P ≤ ‖∫ A, (W A : ℂ)*probe (b A)*b A ∂P‖ := by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    have i : Integrable (fun A => (W A : ℂ)*probe (b A)*b A) P := .of_finite
    have q : ∫ A, ((W A : ℂ)*probe (b A)*b A).re ∂P = (∫ A, (W A : ℂ)*probe (b A)*b A ∂P).re := integral_re i
    rw [← q]; congr 1; funext A
    rw [mul_assoc, Complex.re_ofReal_mul]
  calc _ ≤ ∫ A, (4*(W A*(probe (b A)*b A).re)+2*(W A*‖a A-b A‖)) ∂P :=
        FiniteMean.mono fun A => (mul_le_mul_of_nonneg_left (small_min (a A) (b A)) (W0 A)).trans_eq (by ring)
    _ = 4*(∫ A, W A*(probe (b A)*b A).re ∂P)+2*∫ A, W A*‖a A-b A‖ ∂P := by
        rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-! ### The error of the count -/

section moments
variable {d : ℝ} {s : ℕ → ℝ} {κ : ℝ} {z : ℕ → ℂ} {ρ β D S : ℝ} {W : ∀ n, Sample n → ℝ} {f : ℂ → ℝ}
variable (hd : 1 < d) (hz : ∀ n, ‖z n‖ = 1) (hρ : 0 ≤ ρ) (β0 : 0 < β) (D0 : 0 < D) (W0 : ∀ n A, 0 ≤ W n A) (k1 : 1 ≤ κ)
  (M : Moments d s (fun _ => κ) z ρ β D W) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ)
  (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S)
include hd hz hρ β0 D0 W0 k1 M tf sf hS

/-- **The error is small under the weight.** -/
theorem raw_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∫ A, W n A*min ‖rawError d (s n) κ (z n) f A‖ (‖rawError d (s n) κ (z n) f A‖^2) ∂tiltedLaw d s n ≤
      4*errorConst d ρ S*(∫ w in closedBall 0 ρ, loss d s κ (z n) (W n) w)+ε := by
  obtain ⟨C, h⟩ := capped_moment hd hz hρ β0 D0 W0 (fun _ => k1) M tf sf hS
  obtain ⟨C', h'⟩ := capped_close hz hρ β0 D0 W0 (fun _ => k1) M tf sf hS
  have t : Tendsto (fun n : ℕ => (4*C+2*C')*(n:ℝ)^(-(β/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos β0)).comp tendsto_natCast_atTop_atTop).const_mul (4*C+2*C')
  filter_upwards [h, h', t.eventually_le_const hε] with n h h' t
  have a := h probe (fun x => (probe_le x).trans (by norm_num)) probe_lipschitz
  have m := weighted_min (P := tiltedLaw d s n) (W0 n) (rawError d (s n) κ (z n) f)
    (cappedError d (s n) κ (capOf β n) (z n) f)
  linarith
end moments

section single
variable {d : ℝ} {s : ℕ → ℝ} {κ : ℝ} {z : ℕ → ℂ} {ρ β D : ℝ} {W : ∀ n, Sample n → ℝ}

/-- Uniform integrability of Y² under the weight. -/
lemma excess (kp : 0 < κ) (β0 : 0 < β) (D0 : 0 < D) (W0 : ∀ n A, 0 ≤ W n A) (M : Moments d s (fun _ => κ) z ρ β D W) {ε : ℝ}
    (hε : 0 < ε) : ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ A, W n A*max (height d (s n) κ (shiftAt (z n) w n) A^2-k) 0 ∂tiltedLaw d s n ≤ ε := by
  obtain ⟨y, h⟩ := moments_tail β0 D0 M hε
  refine ⟨max y 0^2, sq_nonneg _, h.mono fun n h w hw => (FiniteMean.mono fun A => ?_).trans (h w hw)⟩
  refine mul_le_mul_of_nonneg_left ?_ (W0 n A)
  by_cases c : y < height d (s n) κ (shiftAt (z n) w n) A
  · rw [Set.indicator_of_mem (by exact c)]
    exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  · rw [Set.indicator_of_notMem (by exact c)]
    refine max_le (sub_nonpos.2 ?_) le_rfl
    exact pow_le_pow_left₀ (height_nonneg kp _ _ A) ((not_lt.1 c).trans (le_max_left _ _)) 2

/-- The loss in terms of the capped squares of the counts, without the weight. -/
lemma loss_truncated (k1 : 1 ≤ κ) {n : ℕ} (W0 : ∀ A, 0 ≤ W n A) (W1 : ∀ A, W n A ≤ 1) (k : ℝ) (k0 : 0 ≤ k) (w : ℂ) :
    loss d s κ (z n) (W n) w ≤ 2*κ^(-(2/3):ℝ)+2*κ^(-(4/3):ℝ)*((∫ A, min (height d (s n) κ (shiftAt (z n) w n) A^2) k ∂tiltedLaw d s n)
      +∫ A, W n A*max (height d (s n) κ (shiftAt (z n) w n) A^2-k) 0 ∂tiltedLaw d s n) := by
  have kp : 0 < κ := by linarith
  set t := κ^(-(1/3):ℝ) with et
  have t0 : 0 < t := Real.rpow_pos_of_pos kp _
  have t1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos k1 (by norm_num)
  have e2 : κ^(-(2/3):ℝ) = t^2 := by rw [et, ← Real.rpow_natCast, ← Real.rpow_mul kp.le]; norm_num
  have e4 : κ^(-(4/3):ℝ) = t^4 := by rw [et, ← Real.rpow_natCast, ← Real.rpow_mul kp.le]; norm_num
  have e3 : 1/κ = t^3 := by
    rw [et, ← Real.rpow_natCast, ← Real.rpow_mul kp.le, one_div, ← Real.rpow_neg_one]; norm_num
  rw [e2, e4, ← integral_add .of_finite .of_finite, ← integral_const_mul, loss]
  have c : 2*t^2 = ∫ _ : Sample n, 2*t^2 ∂tiltedLaw d s n := (FiniteMean.const _).symm
  rw [c, ← integral_add .of_finite .of_finite]
  refine FiniteMean.mono fun A => ?_
  set Y := height d (s n) κ (shiftAt (z n) w n) A
  have a : Y/κ+(1+Y^2)/κ^2 ≤ 2*t^2+2*t^4*Y^2 := by
    have : Y/κ+(1+Y^2)/κ^2 = t^3*Y+(1+Y^2)*(t^3)^2 := by rw [← e3]; field_simp
    rw [this]
    have a1 : t^3*Y ≤ (t^2+t^4*Y^2)/2 := by nlinarith [sq_nonneg (t-t^2*Y)]
    have a2 : t^6 ≤ t^2 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
    have a3 : t^6*Y^2 ≤ t^4*Y^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (by norm_num)) (sq_nonneg Y)
    have : 0 ≤ t^2 := by positivity
    have : 0 ≤ t^4*Y^2 := by positivity
    linarith [show (1+Y^2)*(t^3)^2 = t^6+t^6*Y^2 by ring]
  have b : W n A*Y^2 ≤ min (Y^2) k+W n A*max (Y^2-k) 0 := by
    have w0 := W0 A; have w1 := W1 A
    rcases le_total (Y^2) k with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), mul_zero, add_zero]
      exact mul_le_of_le_one_left (sq_nonneg _) w1
    · rw [min_eq_right h, max_eq_left (by linarith)]
      nlinarith
  calc _ ≤ W n A*(2*t^2+2*t^4*Y^2) := mul_le_mul_of_nonneg_left a (W0 A)
    _ = W n A*(2*t^2)+2*t^4*(W n A*Y^2) := by ring
    _ ≤ 2*t^2+2*t^4*(min (Y^2) k+W n A*max (Y^2-k) 0) :=
        add_le_add (mul_le_of_le_one_left (by positivity) (W1 A)) (mul_le_mul_of_nonneg_left b (by positivity))

/-- **The error with bounded functions of the counts**, and with powers of κ. -/
theorem raw_truncated (hd : 1 < d) (hz : ∀ n, ‖z n‖ = 1) (hρ : 0 ≤ ρ) (β0 : 0 < β) (D0 : 0 < D) (W0 : ∀ n A, 0 ≤ W n A)
    (W1 : ∀ n A, W n A ≤ 1) (k1 : 1 ≤ κ) (M : Moments d s (fun _ => κ) z ρ β D W) {f : ℂ → ℝ} (tf : Test f)
    (sf : tsupport f ⊆ closedBall 0 ρ) {S : ℝ} (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
    ∫ A, W n A*min ‖rawError d (s n) κ (z n) f A‖ (‖rawError d (s n) κ (z n) f A‖^2) ∂tiltedLaw d s n ≤
      8*errorConst d ρ S*(1+area ρ)*(κ^(-(2/3):ℝ)+κ^(-(4/3):ℝ)*∫ w in closedBall 0 ρ,
        (∫ A, min (height d (s n) κ (shiftAt (z n) w n) A^2) k ∂tiltedLaw d s n))+ε := by
  have kp : 0 < κ := by linarith
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have V0 := area_nonneg ρ
  have E0 : 0 ≤ errorConst d ρ S := by unfold errorConst; positivity
  set c := 8*errorConst d ρ S*(1+area ρ) with ec
  have c0 : 0 ≤ c := by positivity
  obtain ⟨k, k0, h⟩ := excess (ε := ε/(2*(c+1))) kp β0 D0 W0 M (by positivity)
  refine ⟨k, k0, ?_⟩
  filter_upwards [h, raw_small hd hz hρ β0 D0 W0 k1 M tf sf hS (half_pos hε)] with n h r
  refine r.trans ?_
  set η := ε/(2*(c+1)) with eη
  have η0 : 0 < η := by positivity
  set a := κ^(-(2/3):ℝ)
  set b := κ^(-(4/3):ℝ)
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have b1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos k1 (by norm_num)
  let G : ℂ → ℝ := fun w => ∫ A, min (height d (s n) κ (shiftAt (z n) w n) A^2) k ∂tiltedLaw d s n
  have cG : Continuous G := mean_continuous fun A => ((height_continuous kp d (s n) (z n) A).pow 2).min continuous_const
  have G0 : 0 ≤ ∫ w in closedBall 0 ρ, G w := setIntegral_nonneg measurableSet_closedBall fun w _ =>
    integral_nonneg fun A => le_min (sq_nonneg _) k0
  have l : ∫ w in closedBall 0 ρ, loss d s κ (z n) (W n) w ≤ ∫ w in closedBall (0:ℂ) ρ, (2*b*G w+(2*a+2*b*η)) := by
    refine setIntegral_mono_on (ball_on (loss_continuous kp d s (z n) (W n)))
      (ball_on ((continuous_const.mul cG).add continuous_const)) measurableSet_closedBall fun w hw => ?_
    refine (loss_truncated (z := z) k1 (W0 n) (W1 n) k k0 w).trans ?_
    have := mul_le_mul_of_nonneg_left (h w hw) (by positivity : 0 ≤ 2*b)
    simp only [G]; linarith
  rw [ball_affine ρ _ _ cG] at l
  have l' := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 4*errorConst d ρ S)
  refine (add_le_add l' le_rfl).trans ?_
  set I := ∫ w in closedBall 0 ρ, G w
  have q : c*(b*η) ≤ ε/2 := by
    have : c*(b*η) ≤ c*(1*η) := by gcongr
    have e : (c+1)*η = ε/2 := by rw [eη]; field_simp
    linarith
  have x1 : 0 ≤ errorConst d ρ S*a := by positivity
  have x2 : 0 ≤ errorConst d ρ S*(b*I)*area ρ := by positivity
  have x3 : 0 ≤ errorConst d ρ S*(b*η) := by positivity
  change _ ≤ c*(a+b*I)+ε
  rw [ec] at q ⊢
  linarith

/-- The mean of the smoothed zeros of a nonnegative test function under the weight. -/
theorem mass_mean_bound (hz : ∀ n, ‖z n‖ = 1) (hρ : 0 ≤ ρ) (β0 : 0 < β) (D0 : 0 < D) (W0 : ∀ n A, 0 ≤ W n A)
    (W1 : ∀ n A, W n A ≤ 1) (k1 : 1 ≤ κ) (M : Moments d s (fun _ => κ) z ρ β D W) {f : ℂ → ℝ} (tf : Test f)
    (sf : tsupport f ⊆ closedBall 0 ρ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∫ A, W n A*(∫ w, f w ∂pencilMass κ (units d (s n) (z n) A) (slopeOf n)) ∂tiltedLaw d s n ≤ C := by
  have kp : 0 < κ := by linarith
  obtain ⟨S, hS⟩ := dbar_bound tf
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  obtain ⟨C, C0, h⟩ := first_moment_mass hz hρ D0.le W0 (fun _ => k1) M tf sf hS
  refine ⟨S*(area ρ*D)+(2*S/κ*(area ρ*(1+D))+C*2), ?_⟩
  filter_upwards [h, M.second, eventually_ge_atTop 1] with n h m n1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  let Y : ℂ → Sample n → ℝ := fun w A => height d (s n) κ (shiftAt (z n) w n) A
  have cY (A : Sample n) : Continuous fun w => Y w A := height_continuous kp d (s n) (z n) A
  let H : ℂ → ℝ := fun w => ∫ A, W n A*Y w A^2 ∂tiltedLaw d s n
  have H0 (w : ℂ) : 0 ≤ H w := integral_nonneg fun A => mul_nonneg (W0 n A) (sq_nonneg _)
  have a : ‖conj (z n)/π*∫ w, dbar f w*(H w : ℂ)‖ ≤ S*(area ρ*D) := by
    have b : ‖∫ w, dbar f w*(H w : ℂ)‖ ≤ S*∫ w in closedBall (0:ℂ) ρ, D :=
      ball_norm continuous_const (fun w hw => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (H0 w)]
        exact mul_le_mul (hS w) (m w (mem_closedBall_zero_iff.1 hw)) (H0 w) S0)
        fun w hw => by rw [dbar_support fun c => hw (sf c), zero_mul]
    rw [ball_const] at b
    rw [norm_mul, norm_div, RCLike.norm_conj, hz, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans b
    rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have c : ∫ w in closedBall 0 ρ, (∫ A, W n A*Y w A ∂tiltedLaw d s n) ≤ area ρ*(1+D) := by
    rw [← ball_const]
    refine setIntegral_mono_on (ball_on (mean_continuous fun A => (cY A).const_mul _)) (ball_on continuous_const)
      measurableSet_closedBall fun w hw => ?_
    have e : ∫ A, (1+W n A*Y w A^2) ∂tiltedLaw d s n = 1+H w := by
      rw [integral_add .of_finite .of_finite, FiniteMean.const]
    refine (FiniteMean.mono fun A => ?_).trans (e.trans_le (add_le_add le_rfl (m w (mem_closedBall_zero_iff.1 hw))))
    have := W0 n A; have := W1 n A
    nlinarith [mul_nonneg (W0 n A) (sq_nonneg (Y w A-1/2))]
  have r1 : (n:ℝ)^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have r2 : (√(n:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 n1)
  set X := ∫ A, W n A*(∫ w, f w ∂pencilMass κ (units d (s n) (z n) A) (slopeOf n)) ∂tiltedLaw d s n
  have t := norm_sub_norm_le (X : ℂ) (conj (z n)/π*∫ w, dbar f w*(H w : ℂ))
  rw [Complex.norm_real] at t
  have x := Real.le_norm_self X
  have y1 := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2*S/κ)
  have y2 : C*((n:ℝ)^(-β)+(√n)⁻¹) ≤ C*2 := mul_le_mul_of_nonneg_left (by linarith) C0
  have h : ‖(X : ℂ)-conj (z n)/π*∫ w, dbar f w*(H w : ℂ)‖ ≤
    2*S/κ*(∫ w in closedBall 0 ρ, (∫ A, W n A*Y w A ∂tiltedLaw d s n))+C*((n:ℝ)^(-β)+(√n)⁻¹) := h
  linarith
end single

end SparseEdge.Nearby.First
