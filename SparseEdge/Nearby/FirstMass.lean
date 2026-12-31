module

public import SparseEdge.Nearby.FirstMoment
public import SparseEdge.Nearby.FirstZeros

@[expose] public section


/-! # The first moment of the smoothed zeros

Let μ_κ be the smoothed zeros of the pencil P_w and let φ be a function of the matrix. Inserting the first moment of
Tr M₂₁ into ∫ f dμ_κ = π⁻¹ ∫ ∂̄f l Tr M₂₁ gives

    E φ ∫ f dμ_κ = π⁻¹ ∫ ∂̄f(w)/z_w E φ Y_w² dw + error

(`mass_moment`): the term of order √n does not contribute, since 1/z_w is analytic and φ does not depend on w. For the weight
itself the error is at most C_f (κ⁻¹ ∫ E W Y_w dw + n^(-β)) (`first_moment_mass`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

/-! ### The pencil -/

lemma units_pencil (d s : ℝ) (z w : ℂ) {n : ℕ} (A : Sample n) :
    units d s (shiftAt z w n) A = pencil (units d s z A) (slopeOf n) w := by
  ext i j
  by_cases h : i = j <;> simp [pencil, units, shiftAt, tiltedQ, shifted, slopeOf, h] <;> ring

lemma slope_eq {n : ℕ} (hn : 0 < n) : slopeOf n = (((n:ℝ)^(1/4:ℝ) : ℝ) : ℂ) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have e : (Closing.scale n)⁻¹*(√n)⁻¹ = (n:ℝ)^(1/4:ℝ) := by
    rw [Closing.scale, ite_eq_right hn.ne', Real.sqrt_eq_rpow]; scale []
  rw [slopeOf, ← e]; push_cast; rfl

section continuity
variable {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ)
include hκ

lemma inverse_continuous : Continuous fun w => K κ (pencil Q l w) := by
  have g : Continuous fun w => Resolvent.gram κ (pencil Q l w) := by unfold Resolvent.gram pencil; fun_prop
  have e (w : ℂ) : K κ (pencil Q l w) =
      (Resolvent.gram κ (pencil Q l w)).det⁻¹ • (Resolvent.gram κ (pencil Q l w)).adjugate := by
    unfold K; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [funext e]
  exact (g.matrix_det.inv₀ fun w => (gram_unit hκ _).ne_zero).smul g.matrix_adjugate

lemma cross_continuous : Continuous fun w => crossTrace κ (pencil Q l w) := by
  have p : Continuous (pencil Q l) := by unfold pencil; fun_prop
  simp only [cross_trace hκ]
  exact Complex.continuous_conj.comp ((inverse_continuous hκ Q l).matrix_mul p).matrix_trace

lemma reg_continuous : Continuous fun w => reg κ (pencil Q l w) := by
  simp only [reg_trace hκ]
  exact continuous_const.mul (Complex.continuous_re.comp (inverse_continuous hκ Q l).matrix_trace)

end continuity

section moments
variable {n : ℕ} {d s κ : ℝ} {z : ℂ}

lemma height_continuous (hκ : 0 < κ) (d s : ℝ) (z : ℂ) (A : Sample n) :
    Continuous fun w => height d s κ (shiftAt z w n) A := by
  simp only [height, units_pencil]
  exact (reg_continuous hκ _ _).div_const _

/-- A mean of functions which are continuous in the shift. -/
lemma mean_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure (Sample n)} [IsProbabilityMeasure P]
    {F : ℂ → Sample n → E} (h : ∀ A, Continuous fun w => F w A) : Continuous fun w => ∫ A, F w A ∂P := by
  have e (w : ℂ) : ∫ A, F w A ∂P = ∑ A, P.real {A} • F w A := integral_fintype .of_finite
  rw [funext e]
  exact continuous_finsetSum _ fun A _ => (h A).const_smul _

/-- The mean over the finite sample space and the integral over the shifts commute. -/
lemma mean_swap {P : Measure (Sample n)} [IsProbabilityMeasure P] {F : Sample n → ℂ → ℂ} (h : ∀ A, Integrable (F A)) :
    ∫ A, (∫ w, F A w) ∂P = ∫ w, (∫ A, F A w ∂P) := by
  have e (w : ℂ) : ∫ A, F A w ∂P = ∑ A, P.real {A} • F A w := integral_fintype .of_finite
  have s : ∫ w, ∑ A, P.real {A} • F A w = ∑ A, ∫ w, P.real {A} • F A w :=
    integral_finsetSum _ fun A _ => (h A).smul (P.real {A})
  rw [funext e, s, integral_fintype .of_finite]
  exact sum_congr rfl fun A _ => (integral_smul _ _).symm

lemma cross_shift (hκ : 0 < κ) (d s : ℝ) (z : ℂ) (A : Sample n) :
    Continuous fun w => crossTrace κ (units d s (shiftAt z w n) A) := by
  simp only [units_pencil]; exact cross_continuous hκ _ _

/-- A continuous function times ∂̄f is integrable. -/
lemma dbar_integrable {f : ℂ → ℝ} (tf : Test f) {h : ℂ → ℂ} (c : ContinuousOn h (tsupport f)) :
    Integrable fun w => dbar f w*h w :=
  (integrableOn_iff_integrable_of_support_subset fun w hw => by
    by_contra c; exact hw (by simp only [dbar_support c, zero_mul])).1
    (((dbar_continuous tf).continuousOn.mul c).integrableOn_compact tf.compact)

attribute [local irreducible] dbar crossTrace units shiftAt pencilMass height

/-- The mean of the smoothed zeros in terms of the mean of the trace. -/
lemma mass_mean (hκ : 0 < κ) {P : Measure (Sample n)} [IsProbabilityMeasure P] {f : ℂ → ℝ} (tf : Test f)
    (φ : Sample n → ℂ) : ∫ A, φ A*((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ) ∂P =
      (π:ℂ)⁻¹*∫ w, dbar f w*(slopeOf n*∫ A, φ A*crossTrace κ (units d s (shiftAt z w n) A) ∂P) := by
  let F := fun (A : Sample n) (w : ℂ) => dbar f w*(slopeOf n*(φ A*crossTrace κ (units d s (shiftAt z w n) A)))
  have a (A : Sample n) : φ A*((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ) =
      (π:ℂ)⁻¹*∫ w, F A w := by
    have h := mass_dbar (l := slopeOf n) tf hκ (units d s z A)
    have e : ∫ w, F A w = φ A*∫ w, dbar f w*(slopeOf n*crossTrace κ (pencil (units d s z A) (slopeOf n) w)) := by
      rw [← integral_const_mul (φ A)]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [F, units_pencil]; ring
    rw [h, e, mul_left_comm]
  have i (A : Sample n) : Integrable (F A) := dbar_integrable tf
    (continuous_const.mul (continuous_const.mul (cross_shift hκ d s z A))).continuousOn
  rw [funext a, integral_const_mul, mean_swap i]
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [F, integral_const_mul]

/-- Division by q = z_w in the first moment, and integration against ∂̄f. -/
lemma dbar_balance {f : ℂ → ℝ} (tf : Test f) {q T H : ℂ → ℂ} (cq : Continuous q) (cT : Continuous T) (cH : Continuous H)
    (q1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖q w‖) (zero : ∫ w, dbar f w*(q w)⁻¹ = 0) {N ν : ℝ} (Np : 0 < N)
    (Nν : N*ν = 1) {m : ℂ} {e : ℂ → ℝ} (ie : Integrable fun w => ‖dbar f w‖*e w)
    (h : ∀ w ∈ tsupport f, ‖q w*T w+(N:ℂ)*m-(ν:ℂ)*H w‖ ≤ ν*e w) :
    ‖(∫ w, dbar f w*((N:ℂ)*T w))-∫ w, dbar f w*((q w)⁻¹*H w)‖ ≤ 2*∫ w, ‖dbar f w‖*e w := by
  have z0 (w : ℂ) (hw : w ∈ tsupport f) : q w ≠ 0 := norm_pos_iff.1 (by linarith [q1 w hw])
  have cz : ContinuousOn (fun w => (q w)⁻¹) (tsupport f) := ContinuousOn.inv₀ cq.continuousOn z0
  have c1 : Continuous fun w => (N:ℂ)*T w := by fun_prop
  have c2 : ContinuousOn (fun w => (q w)⁻¹*H w) (tsupport f) := cz.mul cH.continuousOn
  have c3 : ContinuousOn (fun w => (N:ℂ)^2*m*(q w)⁻¹) (tsupport f) := by
    generalize (N:ℂ)^2*m = c
    exact continuousOn_const.mul cz
  have i1 := dbar_integrable tf c1.continuousOn
  have i2 := dbar_integrable tf c2
  have i3 := dbar_integrable tf c3
  have zero' : ∫ w, dbar f w*((N:ℂ)^2*m*(q w)⁻¹) = 0 := by
    have : (fun w => dbar f w*((N:ℂ)^2*m*(q w)⁻¹)) = fun w => (N:ℂ)^2*m*(dbar f w*(q w)⁻¹) := by funext w; ring
    rw [this, integral_const_mul, zero, mul_zero]
  have split : (∫ w, dbar f w*((N:ℂ)*T w))-∫ w, dbar f w*((q w)⁻¹*H w) =
      ∫ w, (dbar f w*((N:ℂ)*T w)-dbar f w*((q w)⁻¹*H w)+dbar f w*((N:ℂ)^2*m*(q w)⁻¹)) := by
    have := integral_add (i1.sub i2) i3
    simp only [Pi.sub_apply] at this
    rw [this, integral_sub i1 i2, zero', add_zero]
  rw [split, ← integral_const_mul (2:ℝ)]
  refine norm_integral_le_of_norm_le (ie.const_mul 2) (.of_forall fun w => ?_)
  by_cases hw : w ∈ tsupport f
  · have a : ‖(q w)⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by have := q1 w hw; linarith)
    have b : (N:ℂ)*(ν:ℂ) = 1 := by exact_mod_cast Nν
    have c := z0 w hw
    have k : dbar f w*((N:ℂ)*T w)-dbar f w*((q w)⁻¹*H w)+dbar f w*((N:ℂ)^2*m*(q w)⁻¹) =
        dbar f w*((N:ℂ)*((q w)⁻¹*(q w*T w+(N:ℂ)*m-(ν:ℂ)*H w))) := by
      field_simp
      linear_combination (dbar f w*H w)*b
    rw [k, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Np.le]
    calc _ ≤ ‖dbar f w‖*(N*(2*(ν*e w))) := by gcongr; exact h w hw
      _ = 2*(‖dbar f w‖*e w)*(N*ν) := by ring
      _ = _ := by rw [Nν, mul_one]
  · rw [dbar_support hw]; simp

/-- **The first moment of the smoothed zeros** at one n. If the first moment of Tr M₂₁ with the weight φ holds with the error
n^(-1/4) e(w), then the integral of f against the smoothed zeros has the mean with weight φ given by φ Y², up to the
integral of (2/π)|∂̄f| e. -/
theorem mass_moment (hn : 0 < n) (hκ : 0 < κ) {P : Measure (Sample n)} [IsProbabilityMeasure P] {f : ℂ → ℝ} (tf : Test f)
    {φ : Sample n → ℂ} {e : ℂ → ℝ} (ie : Integrable fun w => ‖dbar f w‖*e w)
    (z1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt z w n‖)
    (h : ∀ w ∈ tsupport f, ‖shiftAt z w n*∫ A, φ A*crossTrace κ (units d s (shiftAt z w n) A) ∂P
      +((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂P
      -((n:ℝ)^(-(1/4):ℝ) : ℝ)*∫ A, φ A*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ) ∂P‖ ≤ (n:ℝ)^(-(1/4):ℝ)*e w) :
    ‖∫ A, φ A*((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ) ∂P
      -(π:ℂ)⁻¹*∫ w, dbar f w*((shiftAt z w n)⁻¹*∫ A, φ A*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ) ∂P)‖ ≤
    2/π*∫ w, ‖dbar f w‖*e w := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have z0 (w : ℂ) (hw : w ∈ tsupport f) : shiftAt z w n ≠ 0 := norm_pos_iff.1 (by linarith [z1 w hw])
  have cq : Continuous fun w => shiftAt z w n := continuous_iff_continuousAt.2 fun w => (shift_deriv z n w).continuousAt
  have cT : Continuous fun w => ∫ A, φ A*crossTrace κ (units d s (shiftAt z w n) A) ∂P :=
    mean_continuous fun A => continuous_const.mul (cross_shift hκ d s z A)
  have cH : Continuous fun w => ∫ A, φ A*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ) ∂P :=
    mean_continuous fun A => continuous_const.mul (Complex.continuous_ofReal.comp ((height_continuous hκ d s z A).pow 2))
  have b := dbar_balance tf cq cT cH z1 (dbar_inverse tf z0) (by positivity : 0 < (n:ℝ)^(1/4:ℝ))
    (by scale [] : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(-(1/4):ℝ) = 1) ie h
  rw [mass_mean hκ tf, slope_eq hn, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc _ ≤ π⁻¹*(2*∫ w, ‖dbar f w‖*e w) := by gcongr
    _ = _ := by ring

end moments

/-- **The first moment of the smoothed zeros** for the weight W. The main term is the integral of (z̄/π) ∂̄f(w) E W Y_w², and
the error is at most 2 sup|∂̄f| κ⁻¹ ∫ E W Y_w dw, up to a power of 1/n. -/
theorem first_moment_mass {d : ℝ} {s κ : ℕ → ℝ} {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ β D : ℝ} (hρ : 0 ≤ ρ) (D0 : 0 ≤ D)
    {W : ∀ n, Sample n → ℝ} (W0 : ∀ n A, 0 ≤ W n A) (k1 : ∀ n, 1 ≤ κ n) (M : Moments d s κ z ρ β D W) {f : ℂ → ℝ}
    (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ) {S : ℝ} (hS : ∀ w, ‖dbar f w‖ ≤ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖((∫ A, W n A*(∫ w, f w ∂pencilMass (κ n) (units d (s n) (z n) A) (slopeOf n)) ∂tiltedLaw d s n : ℝ) : ℂ)
        -conj (z n)/π*∫ w, dbar f w*(∫ A, W n A*height d (s n) (κ n) (shiftAt (z n) w n) A^2 ∂tiltedLaw d s n : ℝ)‖ ≤
      2*S/κ n*(∫ w in closedBall 0 ρ, ∫ A, W n A*height d (s n) (κ n) (shiftAt (z n) w n) A ∂tiltedLaw d s n)
        +C*((n:ℝ)^(-β)+(√n)⁻¹) := by
  have cd := dbar_continuous tf
  have cs : HasCompactSupport (dbar f) := tf.compact.mono' fun w hw => by
    by_contra c; exact hw (dbar_support c)
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have id := cd.norm.integrable_of_hasCompactSupport (μ := volume) cs.norm
  let I := ∫ w, ‖dbar f w‖
  have I0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have big : Tendsto (fun n : ℕ => ρ/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨2*I*D+2*I*ρ*D, by positivity, ?_⟩
  filter_upwards [M.trace, M.second, eventually_gt_atTop 0, big.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n tr sec hn small
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have k0 : 0 < κ n := zero_lt_one.trans_le (k1 n)
  set P := tiltedLaw d s n
  let Y := fun (w : ℂ) (A : Sample n) => height d (s n) (κ n) (shiftAt (z n) w n) A
  have Y0 (w A) : 0 ≤ Y w A := div_nonneg (Resolvent.reg_nonneg k0 _) k0.le
  let y := fun w => ∫ A, W n A*Y w A ∂P
  have y0 (w) : 0 ≤ y w := integral_nonneg fun A => mul_nonneg (W0 n A) (Y0 w A)
  have cy : Continuous y := mean_continuous fun A => continuous_const.mul (height_continuous k0 d (s n) (z n) A)
  let h := fun w => ∫ A, W n A*Y w A^2 ∂P
  have h0 (w) : 0 ≤ h w := integral_nonneg fun A => mul_nonneg (W0 n A) (sq_nonneg _)
  have ch : Continuous h := mean_continuous fun A => continuous_const.mul ((height_continuous k0 d (s n) (z n) A).pow 2)
  let e := fun w => 2*y w/κ n+D*(n:ℝ)^(-β)
  have ce : Continuous e := ((continuous_const.mul cy).div_const _).add continuous_const
  have ie : Integrable fun w => ‖dbar f w‖*e w :=
    (cd.norm.mul ce).integrable_of_hasCompactSupport cs.norm.mul_right
  -- the shifts
  have near (w : ℂ) (hw : w ∈ tsupport f) : ‖shiftAt (z n) w n-z n‖ ≤ ρ/√n := by
    have a : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.1 (sf hw)
    have : shiftAt (z n) w n-z n = w/((√n : ℝ) : ℂ) := by unfold shiftAt; ring
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; gcongr
  have z1 (w : ℂ) (hw : w ∈ tsupport f) : 1/2 ≤ ‖shiftAt (z n) w n‖ := by
    have a := norm_sub_norm_le (z n) (shiftAt (z n) w n)
    rw [hz, norm_sub_rev] at a; linarith [near w hw]
  have m := mass_moment (P := P) (d := d) (s := s n) (z := z n) (φ := fun A => (W n A : ℂ)) hn k0 tf ie z1 fun w hw => by
    have := tr w (mem_closedBall_zero_iff.1 (sf hw)) (fun A => (W n A : ℂ))
      (fun A => by rw [Complex.norm_real, Real.norm_of_nonneg (W0 n A)]) _ changes_weight
    simpa only [extra_zero, integral_zero, mul_zero, add_zero] using this
  have r1 : ∫ A, (W n A : ℂ)*((∫ w, f w ∂pencilMass (κ n) (units d (s n) (z n) A) (slopeOf n) : ℝ) : ℂ) ∂P =
      ((∫ A, W n A*(∫ w, f w ∂pencilMass (κ n) (units d (s n) (z n) A) (slopeOf n)) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext A; push_cast; rfl
  have r2 (w : ℂ) : ∫ A, (W n A : ℂ)*((Y w A^2 : ℝ) : ℂ) ∂P = (h w : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext A; push_cast; rfl
  rw [r1] at m
  simp only [Y] at r2
  simp only [r2] at m
  -- the factor 1/z_w
  have cq : ContinuousOn (fun w => (shiftAt (z n) w n)⁻¹) (tsupport f) :=
    ContinuousOn.inv₀ (continuous_iff_continuousAt.2 fun w => (shift_deriv (z n) n w).continuousAt).continuousOn
      fun w hw => norm_pos_iff.1 (by linarith [z1 w hw])
  have chc : Continuous fun w => (h w : ℂ) := Complex.continuous_ofReal.comp ch
  have j1 : Integrable fun w => dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ)) := dbar_integrable tf (cq.mul chc.continuousOn)
  have j2 := (dbar_integrable tf chc.continuousOn).const_mul (conj (z n))
  have turn : ‖(∫ w, dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ)))-conj (z n)*∫ w, dbar f w*(h w : ℂ)‖ ≤ I*(2*(ρ/√n)*D) := by
    rw [← integral_const_mul (conj (z n)), ← integral_sub j1 j2, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (id.mul_const _) (.of_forall fun w => ?_)
    have eq : dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ))-conj (z n)*(dbar f w*(h w : ℂ)) =
        dbar f w*(((shiftAt (z n) w n)⁻¹-conj (z n))*(h w : ℂ)) := by ring
    rw [eq, norm_mul]
    by_cases hw : w ∈ tsupport f
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 w)]
      have c : conj (z n) = (z n)⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
      have zn : z n ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
      have qn : shiftAt (z n) w n ≠ 0 := norm_pos_iff.1 (by linarith [z1 w hw])
      have b : ‖(shiftAt (z n) w n)⁻¹-conj (z n)‖ ≤ 2*(ρ/√n) := by
        rw [c, inv_sub_inv qn zn, norm_div, norm_mul, hz, mul_one, norm_sub_rev, div_le_iff₀ (by linarith [z1 w hw])]
        have := near w hw; have := z1 w hw
        have : 0 ≤ ρ/√n := by positivity
        nlinarith
      exact mul_le_mul b (sec w (mem_closedBall_zero_iff.1 (sf hw))) (h0 w) (by positivity)
    · rw [dbar_support hw, norm_zero, zero_mul, zero_mul]
  -- the error
  have err : ∫ w, ‖dbar f w‖*e w ≤ 2*S/κ n*(∫ w in closedBall 0 ρ, y w)+I*(D*(n:ℝ)^(-β)) := by
    have iy : IntegrableOn y (closedBall 0 ρ) := cy.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have iy' := (integrable_indicator_iff measurableSet_closedBall).2 iy
    rw [← integral_indicator measurableSet_closedBall, ← integral_const_mul (2*S/κ n), ← integral_mul_const,
      ← integral_add (iy'.const_mul _) (id.mul_const _)]
    refine integral_mono ie ((iy'.const_mul _).add (id.mul_const _)) fun w => ?_
    simp only [e, mul_add]
    refine add_le_add ?_ le_rfl
    by_cases hw : w ∈ tsupport f
    · rw [Set.indicator_of_mem (sf hw)]
      calc _ ≤ S*(2*y w/κ n) := by gcongr; exact div_nonneg (mul_nonneg zero_le_two (y0 w)) k0.le; exact hS w
        _ = _ := by ring
    · rw [dbar_support hw, norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun w _ => y0 w) _)
  have yb : 0 ≤ ∫ w in closedBall 0 ρ, y w := integral_nonneg fun w => y0 w
  have πp := Real.pi_pos
  have π2 : 2 ≤ π := Real.two_le_pi
  have p1 : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have p2 : 2/π ≤ 1 := by rw [div_le_one πp]; exact π2
  have final : ((∫ A, W n A*(∫ w, f w ∂pencilMass (κ n) (units d (s n) (z n) A) (slopeOf n)) ∂P : ℝ) : ℂ)
      -conj (z n)/π*∫ w, dbar f w*(h w : ℂ) =
      (((∫ A, W n A*(∫ w, f w ∂pencilMass (κ n) (units d (s n) (z n) A) (slopeOf n)) ∂P : ℝ) : ℂ)
        -(π:ℂ)⁻¹*∫ w, dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ)))
      +(π:ℂ)⁻¹*((∫ w, dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ)))-conj (z n)*∫ w, dbar f w*(h w : ℂ)) := by ring
  change ‖_-conj (z n)/π*∫ w, dbar f w*(h w : ℂ)‖ ≤ _*(∫ w in closedBall 0 ρ, y w)+_
  rw [final]
  have q : ‖(π:ℂ)⁻¹*((∫ w, dbar f w*((shiftAt (z n) w n)⁻¹*(h w : ℂ)))-conj (z n)*∫ w, dbar f w*(h w : ℂ))‖ ≤
      I*(2*(ρ/√n)*D) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg πp.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) p1).trans turn
  have m' := m.trans (mul_le_of_le_one_left (integral_nonneg fun w => mul_nonneg (norm_nonneg _)
    (add_nonneg (div_nonneg (mul_nonneg zero_le_two (y0 w)) k0.le) (by positivity))) p2)
  refine (norm_add_le _ _).trans ((add_le_add (m'.trans err) q).trans ?_)
  have sp : 0 ≤ (√(n:ℝ))⁻¹ := by positivity
  have nb : 0 ≤ (n:ℝ)^(-β) := by positivity
  have a2 : I*(D*(n:ℝ)^(-β)) ≤ (2*I*D+2*I*ρ*D)*(n:ℝ)^(-β) := by
    rw [← mul_assoc]; gcongr
    have : 0 ≤ 2*I*ρ*D := by positivity
    have : 0 ≤ I*D := by positivity
    linarith
  have a3 : I*(2*(ρ/√n)*D) ≤ (2*I*D+2*I*ρ*D)*(√(n:ℝ))⁻¹ := by
    have : I*(2*(ρ/√n)*D) = 2*I*ρ*D*(√(n:ℝ))⁻¹ := by ring
    rw [this]; gcongr
    have : 0 ≤ 2*I*D := by positivity
    linarith
  rw [mul_add]; linarith

end SparseEdge.Nearby.First
