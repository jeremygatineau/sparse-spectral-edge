module

public import SparseEdge.Assembly.Edge

@[expose] public section


/-! # The random displacement

Two elementary facts about the Gaussian pair (P, H) of the limit law, with Var P = 1/(d-1), Var H = 1 and Cov(P, H) =
1/√d.

* `pair_split`: P = H/√d+Z/√(d(d-1)) with a standard normal Z independent of H.
* `edge_density`: let a point process in the plane have the mean density erfc(√2 Re ξ)/(2π), as the edge process of
  complex Ginibre matrices does. Moved by P/(2√c), c = d/(d-1), it has the mean density erfc(√2 Re ξ/√(1+1/d))/(2π).

For the second, erfc(x/√(2v))/2 is the probability that a normal variable of variance v exceeds x (`gaussian_tail`).
The density erfc(√2x)/2 belongs to v = 1/4, and P/(2√c) has the variance 1/(4d). -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Further
open MicroLaw

/-- The complementary error function. -/
def erfc (x : ℝ) : ℝ := 2/√Real.pi*∫ t in Ioi x, Real.exp (-t^2)

/-- The tail of a normal variable. -/
lemma gaussian_tail {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianReal 0 v (Ioi x) = ENNReal.ofReal (erfc (x/√(2*v))/2) := by
  have v0 : (0:ℝ) < v := hv
  have w0 : 0 < √(2*(v:ℝ)) := by positivity
  have w2 : √(2*(v:ℝ))^2 = 2*v := Real.sq_sqrt (by positivity)
  rw [gaussianReal_apply_eq_integral 0 hv.ne']
  congr 1
  have e (t : ℝ) : gaussianPDFReal 0 v t = (√Real.pi)⁻¹*((√(2*(v:ℝ)))⁻¹*Real.exp (-((√(2*(v:ℝ)))⁻¹*t)^2)) := by
    rw [gaussianPDFReal, sub_zero, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul Real.pi_pos.le, mul_pow, inv_pow, w2]
    congr 2
    · ring_nf
    · field_simp
  simp only [e, integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun t => Real.exp (-t^2)) x (inv_pos.2 w0), erfc, inv_inv, smul_eq_mul,
    div_eq_inv_mul x]
  field_simp

/-- **P as a sum.** -/
theorem pair_split {d : ℝ} (hd : 1 < d) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun x => (x.1/√d+x.2/√(d*(d-1)), x.1))
      = gaussPair (1/(d-1)) (1/√d) := by
  have d1 : 0 < d-1 := sub_pos.2 hd
  have e : √(1/(d-1)-(1/√d)^2) = 1/√(d*(d-1)) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith), one_div (√(d*(d-1))), ← Real.sqrt_inv]
    congr 1; field_simp; ring
  rw [gaussPair, e]
  nth_rw 2 [← (Measure.measurePreserving_swap (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq]
  rw [Measure.map_map (by fun_prop) measurable_swap]
  congr 1; funext x
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq, and_true]; ring

/-- The mean density erfc(√2 Re ξ/√s)/(2π). -/
def edgeDensity (s : ℝ) (ξ : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1/(2*Real.pi)*erfc (√2*ξ.re/√s))

/-- **The mean density of the moved process.** -/
theorem edge_density {d : ℝ} (hd : 1 < d) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {E : Ω → Measure ℂ}
    (h : ∀ f : ℂ → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ ξ, f ξ ∂E ω ∂Q = ∫⁻ ξ, edgeDensity 1 ξ*f ξ) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, ∫⁻ ω, ∫⁻ ξ, f (ξ+(p/(2*√(d/(d-1))) : ℝ)) ∂E ω ∂Q ∂gaussianReal 0 (1/(d-1)).toNNReal
      = ∫⁻ ξ, edgeDensity (1+1/d) ξ*f ξ := by
  have d1 : 0 < d-1 := sub_pos.2 hd
  have d0 : 0 < d := by linarith
  set a := 1/(2*√(d/(d-1))) with ha
  -- the density is a tail probability
  have tail {s : ℝ} (hs : 0 < s) (ξ : ℂ) : edgeDensity s ξ =
      ENNReal.ofReal (1/Real.pi)*gaussianReal 0 (s/4).toNNReal (Ioi ξ.re) := by
    have : √(2*(s/4)) = √s/√2 := by rw [← Real.sqrt_div' _ zero_le_two]; congr 1; ring
    rw [gaussian_tail (Real.toNNReal_pos.2 (by positivity)), ← ENNReal.ofReal_mul (by positivity),
      Real.coe_toNNReal _ (by positivity), this, edgeDensity]
    congr 1; rw [div_div_eq_mul_div]; ring_nf
  have mt (s : ℝ) : Measurable fun x : ℝ => gaussianReal 0 (s/4).toNNReal (Ioi x) :=
    Antitone.measurable fun x y h => measure_mono (Ioi_subset_Ioi h)
  have m1 : Measurable (edgeDensity 1) := by
    simp only [funext (tail one_pos)]
    exact ((mt 1).comp Complex.measurable_re).const_mul _
  -- move the test function
  have inner (p : ℝ) : ∫⁻ ω, ∫⁻ ξ, f (ξ+(p/(2*√(d/(d-1))) : ℝ)) ∂E ω ∂Q = ∫⁻ ξ, edgeDensity 1 (ξ-(a*p : ℝ))*f ξ := by
    rw [h (fun ξ => f (ξ+(p/(2*√(d/(d-1))) : ℝ))) (hf.comp (by fun_prop)),
      ← lintegral_sub_right_eq_self (fun ξ => edgeDensity 1 ξ*_) ((p/(2*√(d/(d-1))) : ℝ):ℂ)]
    simp only [sub_add_cancel, ha, one_div_mul_eq_div]
  have joint : Measurable fun x : ℝ × ℂ => edgeDensity 1 (x.2-(a*x.1 : ℝ))*f x.2 :=
    (m1.comp (by fun_prop)).mul (hf.comp measurable_snd)
  simp only [inner]
  rw [lintegral_lintegral_swap joint.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  have mv : Measurable fun p : ℝ => edgeDensity 1 (ξ-(a*p : ℝ)) := m1.comp (by fun_prop)
  have mw : Measurable fun p : ℝ => gaussianReal 0 (1/4 : ℝ).toNNReal (Ioi (ξ-(a*p : ℝ)).re) := (mt 1).comp (by fun_prop)
  rw [lintegral_mul_const _ mv]
  congr 1
  simp only [tail one_pos, tail (by positivity : 0 < 1+1/d)]
  rw [lintegral_const_mul _ mw]
  congr 1
  -- the convolution of two normal laws
  have var : NNReal.mk (a^2) (sq_nonneg _)*(1/(d-1)).toNNReal+(1/4 : ℝ).toNNReal = ((1+1/d)/4).toNNReal := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      ha, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp; ring
  have conv := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := NNReal.mk (a^2) (sq_nonneg _)*(1/(d-1)).toNNReal) (v₂ := (1/4 : ℝ).toNNReal)
  have scale := gaussianReal_map_const_mul (μ := 0) (v := (1/(d-1)).toNNReal) a
  rw [mul_zero] at scale
  rw [var, add_zero, ← scale] at conv
  have mc : Measurable fun x : ℝ => gaussianReal 0 (1/4 : ℝ).toNNReal ((fun y => (x, y)) ⁻¹'
      ((fun z : ℝ × ℝ => z.1+z.2) ⁻¹' Ioi ξ.re)) := measurable_measure_prodMk_left (measurable_add measurableSet_Ioi)
  rw [← conv, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    Measure.prod_apply (measurable_add measurableSet_Ioi), lintegral_map mc (by fun_prop)]
  refine lintegral_congr fun p => congrArg _ ?_
  ext x; simp [sub_lt_iff_lt_add']

end SparseEdge.Further
