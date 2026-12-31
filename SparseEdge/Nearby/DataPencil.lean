module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import SparseEdge.Nearby.DataZeros

@[expose] public section


/-! # The traces of an inverse pencil on a disk

Let F(w) = T (Q - l w)⁻¹ be the scaled inverse of a pencil and suppose that it exists on a disk. Then the
traces of FF*FF* and of F'F'* have the sub-mean property (`quart_sub`, `slope_sub`). So a bound of
T⁴ Tr JJ*JJ* outside a set of small area holds everywhere on a smaller disk by iteration, and the mass of the
smoothed zeros at width T, which controls ∫ ‖F'‖², gives a small sup ‖F'‖ (`deriv_small`). Hence F is nearly
constant in the Hilbert–Schmidt norm. -/

open MeasureTheory Filter Topology Metric Set Matrix SparseEdge.Resolvent
open scoped Real ENNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby
open Eigen

/-- A function that dominates an analytic function with the same value at the centre has the sub-mean
property. -/
lemma sub_of_dom {h : ℂ → ℂ} {m : ℂ → ℝ} {w : ℂ} (hd : DifferentiableOn ℂ h (closedBall w 1))
    (cm : ContinuousOn m (closedBall w 1)) (e : m w ≤ ‖h w‖) (b : ∀ x ∈ closedBall w 1, ‖h x‖ ≤ (m x+m w)/2) :
    π*m w ≤ ∫ x in closedBall w 1, m x := by
  have K := isCompact_closedBall w 1
  have im := cm.integrableOn_compact (μ := volume) K
  have a : ‖∫ x in closedBall w 1, h x‖ ≤ ∫ x in closedBall w 1, (m x+m w)/2 :=
    norm_integral_le_of_norm_le ((im.add (integrableOn_const K.measure_lt_top.ne)).div_const 2)
      ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall b))
  rw [disk_mean hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, integral_div,
    integral_add im (integrableOn_const K.measure_lt_top.ne), setIntegral_const, disk_area, smul_eq_mul] at a
  nlinarith [Real.pi_pos]

section pencil
variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {T : ℝ} {D : Set ℂ}

/-- The scaled inverse F(w) = T (Q - l w)⁻¹. -/
def field (T : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (l w : ℂ) : Matrix (Fin n) (Fin n) ℂ := (T:ℂ) • (pencil Q l w)⁻¹

/-- Its derivative T l (Q - l w)⁻². -/
def slope (T : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (l w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (T*l) • ((pencil Q l w)⁻¹*(pencil Q l w)⁻¹)

lemma field_deriv {w : ℂ} (h : (pencil Q l w).det ≠ 0) : HasDerivAt (field T Q l) (slope T Q l w) w := by
  refine ((inverse_deriv h).const_smul (T:ℂ)).congr_deriv ?_
  rw [slope, smul_smul]

lemma field_diff (h : ∀ w ∈ D, (pencil Q l w).det ≠ 0) : DifferentiableOn ℂ (field T Q l) D :=
  fun w hw => (field_deriv (h w hw)).differentiableAt.differentiableWithinAt

lemma slope_diff (h : ∀ w ∈ D, (pencil Q l w).det ≠ 0) : DifferentiableOn ℂ (slope T Q l) D := fun w hw =>
  (((inverse_deriv (h w hw)).mul (inverse_deriv (h w hw))).const_smul (T*l)).differentiableAt.differentiableWithinAt

/-- The trace against a fixed matrix. -/
lemma trace_diff {G : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : DifferentiableOn ℂ G D) :
    DifferentiableOn ℂ (fun w => (G w).trace) D :=
  (LinearMap.toContinuousLinearMap (traceLinearMap (Fin n) ℂ ℂ)).differentiable.comp_differentiableOn h

/-- The square of T² ‖JJ*‖, that is T⁴ Tr JJ*JJ*. -/
def quart (T : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (l w : ℂ) : ℝ := ‖field T Q l w*(field T Q l w)ᴴ‖^2

lemma quart_cont (h : ∀ w ∈ D, (pencil Q l w).det ≠ 0) : ContinuousOn (quart T Q l) D := by
  have c := (field_diff (T := T) h).continuousOn
  have s : ContinuousOn (fun w => (field T Q l w)ᴴ) D := continuous_id.matrix_conjTranspose.comp_continuousOn c
  exact (c.mul s).norm.pow 2

/-- **The fourth moment has the sub-mean property.** -/
lemma quart_sub {w : ℂ} (h : ∀ x ∈ closedBall w 1, (pencil Q l x).det ≠ 0) :
    π*quart T Q l w ≤ ∫ x in closedBall w 1, quart T Q l x := by
  set F := field T Q l
  have d := field_diff (T := T) h
  refine sub_of_dom (h := fun x => (F x*(F w)ᴴ*(F x*(F w)ᴴ)).trace)
    (trace_diff ((d.mul_const _).mul (d.mul_const _))) (quart_cont h) ?_ fun x _ => ?_
  · have := trace_self (F w*(F w)ᴴ)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [this, Complex.norm_real]; exact le_abs_self _
  · have a := trace_le (F x*(F w)ᴴ) (F x*(F w)ᴴ)ᴴ
    rw [conjTranspose_conjTranspose, frobenius_norm_conjTranspose] at a
    have b := mixed_le (F x) (F w)
    have : quart T Q l x = ‖F x*(F x)ᴴ‖^2 := rfl
    have : quart T Q l w = ‖F w*(F w)ᴴ‖^2 := rfl
    nlinarith [sq_nonneg (‖F x*(F x)ᴴ‖-‖F w*(F w)ᴴ‖)]

/-- **The norm of the derivative has the sub-mean property.** -/
lemma slope_sub {w : ℂ} (h : ∀ x ∈ closedBall w 1, (pencil Q l x).det ≠ 0) :
    π*‖slope T Q l w‖^2 ≤ ∫ x in closedBall w 1, ‖slope T Q l x‖^2 := by
  have d := slope_diff (T := T) h
  refine sub_of_dom (h := fun x => (slope T Q l x*(slope T Q l w)ᴴ).trace) (trace_diff (d.mul_const _))
    (d.continuousOn.norm.pow 2) ?_ fun x _ => ?_
  · rw [trace_self, Complex.norm_real]; exact le_abs_self _
  · have := trace_le (slope T Q l x) (slope T Q l w)
    simp only [Pi.pow_apply]
    nlinarith [sq_nonneg (‖slope T Q l x‖-‖slope T Q l w‖)]

/-- The density of the smoothed zeros at width T bounds the derivative. -/
lemma slope_le {B : ℝ} (hT : 0 < T) (B0 : 0 ≤ B) {w : ℂ} (h : (pencil Q l w).det ≠ 0) (hB : quart T Q l w ≤ B^4) :
    ‖slope T Q l w‖^2 ≤ π*(1+B)^4*pencilDensity T l (pencil Q l w) := by
  have q : T^2*‖(pencil Q l w)⁻¹*((pencil Q l w)⁻¹)ᴴ‖ ≤ B^2 := by
    refine le_of_sq_le_sq (hB.trans_eq' ?_ |>.trans_eq (by ring)) (by positivity)
    rw [quart, field, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, norm_smul]
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hT.le]; ring
  have s := square_le_pairTrace hT B0 (isUnit_iff_ne_zero.2 h) q
  rw [slope, norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hT.le, pencilDensity,
    Complex.normSq_eq_norm_sq]
  calc _ = ‖l‖^2*(T^2*‖(pencil Q l w)⁻¹*(pencil Q l w)⁻¹‖^2) := by ring
    _ ≤ ‖l‖^2*((1+B)^4*pairTrace T (pencil Q l w)) := by gcongr
    _ = _ := by field_simp

/-- **The derivative is small at the centre of a disk with few smoothed zeros.** -/
theorem deriv_small {B δ : ℝ} (hT : 0 < T) (B0 : 0 ≤ B) (δ0 : 0 ≤ δ) {w : ℂ}
    (h : ∀ x ∈ closedBall w 1, (pencil Q l x).det ≠ 0) (hB : ∀ x ∈ closedBall w 1, quart T Q l x ≤ B^4)
    (hμ : pencilMass T Q l (closedBall w 1) ≤ .ofReal δ) : ‖slope T Q l w‖^2 ≤ (1+B)^4*δ := by
  have K := isCompact_closedBall w 1
  have c := pencil_density_continuous (l := l) hT Q
  have i := c.continuousOn.integrableOn_compact (μ := volume) K
  have m : ∫ x in closedBall w 1, pencilDensity T l (pencil Q l x) ≤ δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => density_nonneg hT _) c.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal δ0 ?_
    rwa [pencilMass, withDensity_apply _ measurableSet_closedBall] at hμ
  have s := slope_sub (T := T) h
  have b : ∫ x in closedBall w 1, ‖slope T Q l x‖^2 ≤ π*(1+B)^4*δ := by
    calc _ ≤ ∫ x in closedBall w 1, π*(1+B)^4*pencilDensity T l (pencil Q l x) :=
          setIntegral_mono_on (((slope_diff h).continuousOn.norm.pow 2).integrableOn_compact K) (i.const_mul _)
            measurableSet_closedBall fun x hx => slope_le hT B0 (h x hx) (hB x hx)
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  have := s.trans b
  rw [mul_assoc] at this
  exact le_of_mul_le_mul_left this Real.pi_pos

/-- The oscillation of F on a disk. -/
lemma field_osc {ρ s : ℝ} (h : ∀ x ∈ closedBall 0 ρ, (pencil Q l x).det ≠ 0)
    (hs : ∀ x ∈ closedBall (0:ℂ) ρ, ‖slope T Q l x‖ ≤ s) {w : ℂ} (hw : w ∈ closedBall 0 ρ) :
    ‖field T Q l w-field T Q l 0‖ ≤ s*ρ := by
  have ρ0 : 0 ≤ ρ := (norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw)
  have := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
    (fun x hx => (field_deriv (T := T) (h x hx)).hasDerivWithinAt) hs (mem_closedBall_self ρ0) hw
  rw [sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw)
    ((norm_nonneg _).trans (hs 0 (mem_closedBall_self ρ0))))

end pencil

end SparseEdge.Nearby
