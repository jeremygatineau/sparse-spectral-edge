module

public import SparseEdge.Nearby.FirstMass
public import SparseEdge.Eigen.SplitWidth

@[expose] public section


/-! # The regularized error of the count, and its change by one bit

Let ξ = ∫ f dμ_κ - π⁻¹ ∫ ∂̄f/z_w Y_w² dw (`rawError`), and let ξ̂ be the same with min(Y_w,k)² in place of Y_w²
(`cappedError`). As ∫ f dμ_κ = (2π)⁻¹ ∫ Δf ½ log det(P_w*P_w+κ²) dw, setting one more bit changes ξ̂ at most by the integral
of `turn` over the disk (`error_step`). So for the function φ = W Φ(ξ̂) with a Lipschitz function Φ the last error of the first
moment is an integral over the second shift of the quantity bounded in `Moments.pair` (`extra_error`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real Laplacian
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

variable {n : ℕ} {d s κ k ρ S : ℝ} {z : ℂ} {f : ℂ → ℝ}

/-- The error ξ of the count. -/
def rawError (d s κ : ℝ) (z : ℂ) (f : ℂ → ℝ) (A : Sample n) : ℂ :=
  ((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ)
    -(π:ℂ)⁻¹*∫ w, dbar f w*((shiftAt z w n)⁻¹*((height d s κ (shiftAt z w n) A^2 : ℝ) : ℂ))

/-- The error ξ̂ with the capped count. -/
def cappedWith (u : ℂ → ℂ) (d s κ k : ℝ) (z : ℂ) (f : ℂ → ℝ) (A : Sample n) : ℂ :=
  ((∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ)
    -(π:ℂ)⁻¹*∫ w, dbar f w*(u w*((cap k (height d s κ (shiftAt z w n) A) : ℝ) : ℂ))

/-- The error ξ̂ with the capped count. -/
def cappedError (d s κ k : ℝ) (z : ℂ) (f : ℂ → ℝ) (A : Sample n) : ℂ :=
  cappedWith (fun w => (shiftAt z w n)⁻¹) d s κ k z f A

/-! ### Continuity in the shift -/

lemma cap_continuous (k : ℝ) : Continuous (cap k) := by unfold cap; fun_prop

lemma bump_pencil (Q : Matrix (Fin n) (Fin n) ℂ) (l w : ℂ) (i j : Fin n) (δ : ℝ) :
    bump (pencil Q l w) i j δ = pencil (bump Q i j δ) l w := by unfold bump pencil; abel

lemma turn_continuous (hκ : 0 < κ) (k δ d s : ℝ) (z : ℂ) (A : Sample n) (i j : Fin n) :
    Continuous fun w => turn κ k δ (units d s (shiftAt z w n) A) i j := by
  have a (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) : Continuous fun w => smoothLog κ (pencil Q l w) :=
    (smoothLog_smooth Q l hκ).continuous
  have b (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) : Continuous fun w => cap k (reg κ (pencil Q l w)/κ) :=
    (cap_continuous k).comp ((reg_continuous hκ Q l).div_const κ)
  simp only [turn, units_pencil, bump_pencil]
  exact ((a _ _).sub (a _ _)).abs.add ((b _ _).sub (b _ _)).abs

lemma smooth_continuous (hκ : 0 < κ) (d s : ℝ) (z : ℂ) (A : Sample n) :
    Continuous fun w => smoothLog κ (units d s (shiftAt z w n) A) := by
  simp only [units_pencil]; exact (smoothLog_smooth _ _ hκ).continuous

/-- An integral over the plane of a function which lives on a disk. -/
lemma ball_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E} {h : ℂ → ℝ} (ch : Continuous h)
    (b : ∀ w ∈ closedBall (0:ℂ) ρ, ‖g w‖ ≤ S*h w) (b0 : ∀ w ∉ closedBall (0:ℂ) ρ, g w = 0) :
    ‖∫ w, g w‖ ≤ S*∫ w in closedBall 0 ρ, h w := by
  have i : IntegrableOn (fun w => S*h w) (closedBall 0 ρ) :=
    (continuous_const.mul ch).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2 i) (.of_forall fun w => ?_)
  by_cases hw : w ∈ closedBall (0:ℂ) ρ
  · rw [Set.indicator_of_mem hw]; exact b w hw
  · rw [Set.indicator_of_notMem hw, b0 w hw, norm_zero]

/-- The factor 1/z_w on the support of f. -/
lemma inverse_shift (z1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt z w n‖) :
    ContinuousOn (fun w => (shiftAt z w n)⁻¹) (tsupport f) ∧ ∀ w ∈ tsupport f, ‖(shiftAt z w n)⁻¹‖ ≤ 2 := by
  refine ⟨ContinuousOn.inv₀ (continuous_iff_continuousAt.2 fun w => (shift_deriv z n w).continuousAt).continuousOn
    fun w hw => norm_pos_iff.1 (by linarith [z1 w hw]), fun w hw => ?_⟩
  rw [norm_inv, inv_le_comm₀ (by linarith [z1 w hw]) two_pos]
  linarith [z1 w hw]

/-! ### The change of the error -/

section change
variable (hκ : 0 < κ) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ) (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S)
  {u : ℂ → ℂ} (cu : ContinuousOn u (tsupport f)) (bu : ∀ w ∈ tsupport f, ‖u w‖ ≤ 2)
include hκ tf sf hS cu bu

omit hκ in
/-- The difference of the two integrals with 1/z_w. -/
lemma quotient_with {h h' g : ℂ → ℝ} (ch : Continuous h) (ch' : Continuous h') (cg : Continuous g)
    (b : ∀ w ∈ closedBall (0:ℂ) ρ, |h' w-h w| ≤ g w) :
    ‖(π:ℂ)⁻¹*(∫ w, dbar f w*(u w*(h' w : ℂ)))-(π:ℂ)⁻¹*∫ w, dbar f w*(u w*(h w : ℂ))‖ ≤
      S*∫ w in closedBall 0 ρ, g w := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have i := dbar_integrable tf (cu.mul (Complex.continuous_ofReal.comp ch).continuousOn)
  have i' := dbar_integrable tf (cu.mul (Complex.continuous_ofReal.comp ch').continuousOn)
  have e : (π:ℂ)⁻¹*(∫ w, dbar f w*(u w*(h' w : ℂ)))-(π:ℂ)⁻¹*∫ w, dbar f w*(u w*(h w : ℂ)) =
      (π:ℂ)⁻¹*∫ w, (dbar f w*(u w*(h' w : ℂ))-dbar f w*(u w*(h w : ℂ))) := by
    rw [← mul_sub]; exact congrArg _ (integral_sub i' i).symm
  have g0 : 0 ≤ ∫ w in closedBall 0 ρ, g w :=
    setIntegral_nonneg measurableSet_closedBall fun w hw => (abs_nonneg _).trans (b w hw)
  have m := ball_norm (S := S*2) (ρ := ρ) cg
    (g := fun w => dbar f w*(u w*(h' w : ℂ))-dbar f w*(u w*(h w : ℂ))) (fun w hw => by
      by_cases c : w ∈ tsupport f
      · rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, mul_assoc]
        exact mul_le_mul (hS w).1 (mul_le_mul (bu w c) (b w hw) (norm_nonneg _) zero_le_two) (by positivity) S0
      · rw [dbar_support c]; simp only [zero_mul, sub_zero, norm_zero]
        have := (abs_nonneg _).trans (b w hw); positivity)
    (fun w hw => by rw [dbar_support fun c => hw (sf c)]; simp)
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc _ ≤ (2:ℝ)⁻¹*(S*2*∫ w in closedBall 0 ρ, g w) :=
        mul_le_mul (inv_anti₀ two_pos Real.two_le_pi) m (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The change of the error** by one more bit. -/
theorem error_step_with (A : Sample n) {i j : Fin n} (h : ¬A i j = true) :
    ‖cappedWith u d s κ k z f (setBit A i j)-cappedWith u d s κ k z f A‖ ≤
      S*∫ w in closedBall 0 ρ, turn κ k (stepOf d n) (units d s (shiftAt z w n) A) i j := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have eu (w : ℂ) : units d s (shiftAt z w n) (setBit A i j) = bump (units d s (shiftAt z w n) A) i j (stepOf d n) := by
    rw [units_set, gap_false h, one_mul]
  let g₁ := fun w => |smoothLog κ (units d s (shiftAt z w n) (setBit A i j))-smoothLog κ (units d s (shiftAt z w n) A)|
  let g₂ := fun w => |cap k (height d s κ (shiftAt z w n) (setBit A i j))-cap k (height d s κ (shiftAt z w n) A)|
  have L (B : Sample n) := smooth_continuous hκ d s z B
  have H (B : Sample n) := (cap_continuous k).comp (height_continuous hκ d s z B)
  have c₁ : Continuous g₁ := ((L _).sub (L _)).abs
  have c₂ : Continuous g₂ := ((H _).sub (H _)).abs
  have et : (fun w => turn κ k (stepOf d n) (units d s (shiftAt z w n) A) i j) = fun w => g₁ w+g₂ w := by
    funext w; simp only [g₁, g₂, turn, height, eu]
  have io {g : ℂ → ℝ} (c : Continuous g) : IntegrableOn g (closedBall 0 ρ) :=
    c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have b := quotient_with tf sf hS cu bu (H A) (H (setBit A i j)) c₂ fun w _ => le_rfl
  have mass (B : Sample n) : ∫ w, f w ∂pencilMass κ (units d s z B) (slopeOf n) =
      (2*π)⁻¹*∫ w, smoothLog κ (units d s (shiftAt z w n) B)*(Δ f) w := by
    rw [integral_pencilMass tf hκ]
    exact congrArg _ (integral_congr_ae (.of_forall fun w => by simp only [units_pencil d s z w B]))
  have il (B : Sample n) : Integrable fun w => smoothLog κ (units d s (shiftAt z w n) B)*(Δ f) w :=
    (((L B).mul tf.laplacian_continuous).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact tf.compact fun x hx => by
        by_contra c; exact hx (by simp [Test.laplacian_zero c])))
  have a : |(∫ w, f w ∂pencilMass κ (units d s z (setBit A i j)) (slopeOf n))
      -∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n)| ≤ S*∫ w in closedBall 0 ρ, g₁ w := by
    rw [mass, mass, ← mul_sub, ← integral_sub (il _) (il _), abs_mul, abs_of_pos (by positivity)]
    have m := ball_norm (S := S) (ρ := ρ) c₁
      (g := fun w => smoothLog κ (units d s (shiftAt z w n) (setBit A i j))*(Δ f) w
        -smoothLog κ (units d s (shiftAt z w n) A)*(Δ f) w)
      (fun w _ => by
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS w).2 (norm_nonneg _))
      (fun w hw => by simp only [Test.laplacian_zero fun c => hw (sf c), mul_zero, sub_zero])
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans m
    linarith [Real.two_le_pi]
  have e : cappedWith u d s κ k z f (setBit A i j)-cappedWith u d s κ k z f A =
      (((∫ w, f w ∂pencilMass κ (units d s z (setBit A i j)) (slopeOf n))
        -∫ w, f w ∂pencilMass κ (units d s z A) (slopeOf n) : ℝ) : ℂ)
      -((π:ℂ)⁻¹*(∫ w, dbar f w*(u w*((cap k (height d s κ (shiftAt z w n) (setBit A i j)) : ℝ) : ℂ)))
        -(π:ℂ)⁻¹*∫ w, dbar f w*(u w*((cap k (height d s κ (shiftAt z w n) A) : ℝ) : ℂ))) := by
    unfold cappedWith; push_cast; ring
  rw [e, et, integral_add (io c₁) (io c₂), mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ b)
  rw [Complex.norm_real]; exact a
end change

section change
variable (hκ : 0 < κ) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ) (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S)
  (z1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt z w n‖)
include hκ tf sf hS z1

omit hκ in
/-- The difference of the two integrals with 1/z_w. -/
lemma quotient_step {h h' g : ℂ → ℝ} (ch : Continuous h) (ch' : Continuous h') (cg : Continuous g)
    (b : ∀ w ∈ closedBall (0:ℂ) ρ, |h' w-h w| ≤ g w) :
    ‖(π:ℂ)⁻¹*(∫ w, dbar f w*((shiftAt z w n)⁻¹*(h' w : ℂ)))-(π:ℂ)⁻¹*∫ w, dbar f w*((shiftAt z w n)⁻¹*(h w : ℂ))‖ ≤
      S*∫ w in closedBall 0 ρ, g w :=
  quotient_with tf sf hS (inverse_shift z1).1 (inverse_shift z1).2 ch ch' cg b

/-- **The change of the error** by one more bit. -/
theorem error_step (A : Sample n) {i j : Fin n} (h : ¬A i j = true) :
    ‖cappedError d s κ k z f (setBit A i j)-cappedError d s κ k z f A‖ ≤
      S*∫ w in closedBall 0 ρ, turn κ k (stepOf d n) (units d s (shiftAt z w n) A) i j :=
  error_step_with hκ tf sf hS (inverse_shift z1).1 (inverse_shift z1).2 A h
end change

/-! ### The last error of the first moment -/

/-- The change of W Φ(ξ̂) by one more bit. -/
def changeWith (u : ℂ → ℂ) (d s κ k : ℝ) (z : ℂ) (f : ℂ → ℝ) (W : Sample n → ℝ) (Φ : ℂ → ℂ) (A : Sample n) (i j : Fin n) : ℝ :=
  if A i j = true then 0 else W A*‖Φ (cappedWith u d s κ k z f (setBit A i j))-Φ (cappedWith u d s κ k z f A)‖

/-- The change of W Φ(ξ̂) by one more bit. -/
def errorChange (d s κ k : ℝ) (z : ℂ) (f : ℂ → ℝ) (W : Sample n → ℝ) (Φ : ℂ → ℂ) (A : Sample n) (i j : Fin n) : ℝ :=
  changeWith (fun w => (shiftAt z w n)⁻¹) d s κ k z f W Φ A i j

/-- The mean over the finite sample space and an integral over a disk commute. -/
lemma mean_ball {P : Measure (Sample n)} [IsProbabilityMeasure P] {F : Sample n → ℂ → ℝ} (h : ∀ A, Continuous (F A)) :
    ∫ A, (∫ w in closedBall 0 ρ, F A w) ∂P = ∫ w in closedBall 0 ρ, (∫ A, F A w ∂P) := by
  have io (A : Sample n) : IntegrableOn (F A) (closedBall 0 ρ) :=
    (h A).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have e (w : ℂ) : ∫ A, F A w ∂P = ∑ A, P.real {A} • F A w := integral_fintype .of_finite
  have s : ∫ w in closedBall 0 ρ, ∑ A, P.real {A} • F A w = ∑ A, ∫ w in closedBall 0 ρ, P.real {A} • F A w :=
    integral_finsetSum _ fun A _ => (io A).smul (P.real {A})
  rw [funext e, s, integral_fintype .of_finite]
  exact sum_congr rfl fun A _ => (integral_smul _ _).symm

lemma total_continuous (hκ : 0 < κ) (k δ d s : ℝ) (z : ℂ) (P : Matrix (Fin n) (Fin n) ℂ) (A : Sample n) :
    Continuous fun w => pairTotal κ k δ P (units d s (shiftAt z w n) A) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (turn_continuous hκ k δ d s z A i j).mul continuous_const

/-- **The last error** for φ = W Φ(ξ̂), as an integral over the second shift. -/
theorem extra_with (hκ : 0 < κ) (hd : 0 < d) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ)
    (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S) {u : ℂ → ℂ} (cu : ContinuousOn u (tsupport f)) (bu : ∀ w ∈ tsupport f, ‖u w‖ ≤ 2) {W : Sample n → ℝ}
    (W0 : ∀ A, 0 ≤ W A) {Φ : ℂ → ℂ} (Φ1 : ∀ a b, ‖Φ a-Φ b‖ ≤ ‖a-b‖) {P : Measure (Sample n)} [IsProbabilityMeasure P] (w : ℂ) :
    ∫ A, extra κ (stepOf d n) (units d s (shiftAt z w n) A) (changeWith u d s κ k z f W Φ A) ∂P ≤
      S*∫ w' in closedBall 0 ρ, (∫ A, W A*pairTotal κ k (stepOf d n) (units d s (shiftAt z w n) A)
        (units d s (shiftAt z w' n) A) ∂P) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have δ0 : 0 ≤ stepOf d n := by unfold stepOf; have := Closing.scale_pos n; positivity
  have ct (A : Sample n) := total_continuous hκ k (stepOf d n) d s z (units d s (shiftAt z w n) A) A
  rw [← mean_ball fun A => (ct A).const_mul (W A), ← integral_const_mul]
  refine FiniteMean.mono fun A => ?_
  have io {g : ℂ → ℝ} (c : Continuous g) : IntegrableOn g (closedBall 0 ρ) :=
    c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have r0 (i j : Fin n) : 0 ≤ reach κ (stepOf d n) (units d s (shiftAt z w n) A) i j :=
    add_nonneg (norm_nonneg _) (mul_nonneg δ0 (mul_nonneg (lo_pos hκ _ j).le (hi_pos hκ _ i).le))
  have one (i j : Fin n) : changeWith u d s κ k z f W Φ A i j ≤
      S*(W A*∫ w' in closedBall 0 ρ, turn κ k (stepOf d n) (units d s (shiftAt z w' n) A) i j) := by
    unfold changeWith
    split_ifs with h
    · exact mul_nonneg S0 (mul_nonneg (W0 A) (integral_nonneg fun _ => turn_nonneg _ _ _ _ _ _))
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((Φ1 _ _).trans (error_step_with hκ tf sf hS cu bu A h)) (W0 A)
  calc _ ≤ ∑ i, ∑ j, S*(W A*∫ w' in closedBall 0 ρ, turn κ k (stepOf d n) (units d s (shiftAt z w' n) A) i j)
          *reach κ (stepOf d n) (units d s (shiftAt z w n) A) i j :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (one i j) (r0 i j)
    _ = _ := by
        have swap : ∫ w' in closedBall 0 ρ, pairTotal κ k (stepOf d n) (units d s (shiftAt z w n) A)
            (units d s (shiftAt z w' n) A) = ∑ i, ∑ j, (∫ w' in closedBall 0 ρ,
              turn κ k (stepOf d n) (units d s (shiftAt z w' n) A) i j)
                *reach κ (stepOf d n) (units d s (shiftAt z w n) A) i j := by
          have t (i j : Fin n) := io ((turn_continuous hκ k (stepOf d n) d s z A i j).mul_const
            (reach κ (stepOf d n) (units d s (shiftAt z w n) A) i j))
          unfold pairTotal
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j]
          refine sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => t i j]
          exact sum_congr rfl fun j _ => integral_mul_const _ _
        rw [integral_const_mul, swap]
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The last error** for φ = W Φ(ξ̂), as an integral over the second shift. -/
theorem extra_error (hκ : 0 < κ) (hd : 0 < d) (tf : Test f) (sf : tsupport f ⊆ closedBall 0 ρ)
    (hS : ∀ w, ‖dbar f w‖ ≤ S ∧ |(Δ f) w| ≤ S) (z1 : ∀ w ∈ tsupport f, 1/2 ≤ ‖shiftAt z w n‖) {W : Sample n → ℝ}
    (W0 : ∀ A, 0 ≤ W A) {Φ : ℂ → ℂ} (Φ1 : ∀ a b, ‖Φ a-Φ b‖ ≤ ‖a-b‖) {P : Measure (Sample n)} [IsProbabilityMeasure P] (w : ℂ) :
    ∫ A, extra κ (stepOf d n) (units d s (shiftAt z w n) A) (errorChange d s κ k z f W Φ A) ∂P ≤
      S*∫ w' in closedBall 0 ρ, (∫ A, W A*pairTotal κ k (stepOf d n) (units d s (shiftAt z w n) A)
        (units d s (shiftAt z w' n) A) ∂P) :=
  extra_with hκ hd tf sf hS (inverse_shift z1).1 (inverse_shift z1).2 W0 Φ1 w

end SparseEdge.Nearby.First
