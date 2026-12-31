module

public import SparseEdge.Process.Sparse

@[expose] public section


/-! # Dilation of configurations

Multiplication of all points s_j by a factor l > 0 is a continuous map `Cloud.dilate l` of the space of configurations.
In the coordinate x = (1+s²)⁻¹ the point l s is x' = x w(x) with w(x) = κ²/(1-x+κ²x) and κ = 1/l. This is the function
`level κ`, and the new total mass Σ (1+l²s_j²)⁻¹ is the old count of width κ. A mass at s = ∞ is multiplied by κ².

`dilate_trace` computes the counts of the new configuration, `cloud_dilate` says that the configuration of the matrix
lQ is the dilated one of Q, and `dilate_first` that the first point is multiplied by l. -/
open Finset Filter Topology MeasureTheory
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues Resolvent

/-- The coordinate of the dilated point is monotone. -/
lemma level_mono (κ : ℝ) {x y : Interval} (h : x.1 ≤ y.1) : level κ x ≤ level κ y := by
  rcases eq_or_ne κ 0 with rfl | k
  · simp [level, weight]
  have pos (x : Interval) : 0 < 1-x.1+κ^2*x.1 := by
    rcases x.2.2.eq_or_lt with e | l
    · rw [e]; positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 l) (mul_nonneg (sq_nonneg κ) x.2.1)
  change x.1*(κ^2/_) ≤ y.1*(κ^2/_)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (pos x) (pos y)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg κ)]

namespace Cloud

/-- **Dilation.** All points s are multiplied by l > 0. -/
def dilate (l : ℝ) (w : Cloud) : Cloud :=
  ⟨(fun j => level l⁻¹ (w.ipt j), w.trace l⁻¹),
    fun j => ⟨level_nonneg _ _, level_le _ _⟩, fun _ _ h => level_mono _ (w.pt_anti h), fun N => by
      refine ((w.term_summable (weight l⁻¹)).sum_le_tsum (range N) fun j _ =>
        mul_nonneg (w.pt_nonneg j) (weight_nonneg _ _)).trans ?_
      rw [trace, integral_apply]
      exact le_add_of_nonneg_left (mul_nonneg w.loss_nonneg (weight_nonneg _ _))⟩

variable (l : ℝ) (w : Cloud)

lemma dilate_pt (j : ℕ) : (w.dilate l).pt j = w.pt j*weight l⁻¹ (w.ipt j) := rfl
lemma dilate_mass : (w.dilate l).mass = w.trace l⁻¹ := rfl

lemma dilate_loss : (w.dilate l).loss = w.loss*(l⁻¹)^2 := by
  rw [loss, dilate_mass, trace, integral_apply]
  simp [dilate_pt, weight, origin]

@[fun_prop] lemma continuous_dilate : Continuous (dilate l) := by
  refine .subtype_mk (.prodMk (continuous_pi fun j => (level l⁻¹).continuous.comp ?_) (continuous_trace _)) _
  exact (continuous_pt j).subtype_mk (p := (· ∈ Set.Icc (0:ℝ) 1)) fun w => (w.ipt j).2

variable {l}

/-- The count of width κ after the dilation is the count of width κ/l before. -/
theorem dilate_trace (hl : 0 < l) (κ : ℝ) : (w.dilate l).trace κ = w.trace (κ/l) := by
  rw [trace, trace, integral_apply, integral_apply, dilate_loss]
  congr 1
  · simp [weight, origin]; ring
  · refine tsum_congr fun j => ?_
    have x0 := w.pt_nonneg j
    have x1 := w.pt_le j
    change w.pt j*((l⁻¹)^2/(1-w.pt j+(l⁻¹)^2*w.pt j))*(κ^2/(1-w.pt j*((l⁻¹)^2/(1-w.pt j+(l⁻¹)^2*w.pt j))+
      κ^2*(w.pt j*((l⁻¹)^2/(1-w.pt j+(l⁻¹)^2*w.pt j))))) = w.pt j*((κ/l)^2/(1-w.pt j+(κ/l)^2*w.pt j))
    generalize w.pt j = x at *
    have m0 : 0 < (l⁻¹)^2 := by positivity
    rw [div_eq_mul_inv κ l, mul_pow]
    generalize (l⁻¹)^2 = m at *
    have D : 0 < 1-x+m*x := by
      rcases x1.eq_or_lt with rfl | h
      · linarith
      · have := mul_nonneg m0.le x0; linarith
    have e : 1-x*(m/(1-x+m*x))+κ^2*(x*(m/(1-x+m*x))) = (1-x+κ^2*m*x)/(1-x+m*x) := by
      rw [eq_div_iff D.ne']; linear_combination (κ^2*x-x)*div_mul_cancel₀ m D.ne'
    rw [e]
    rcases eq_or_ne (1-x+κ^2*m*x) 0 with z | z
    · simp [z]
    · generalize 1-x+m*x = A, 1-x+κ^2*m*x = B at *
      field_simp

/-- The dilation by 1/l undoes the dilation by l. -/
lemma dilate_inv (hl : 0 < l) : (w.dilate l).dilate l⁻¹ = w :=
  ext_trace fun k => by
    rw [dilate_trace _ (inv_pos.2 hl), dilate_trace _ hl]; congr 1; field_simp

/-- The first point is multiplied by l. -/
lemma dilate_first (hl : 0 < l) : (w.dilate l).first = l*w.first := by
  rw [first, first, dilate_pt]
  change radius (w.pt 0*((l⁻¹)^2/(1-w.pt 0+(l⁻¹)^2*w.pt 0))) = _
  have x0 := w.pt_nonneg 0
  have x1 := w.pt_le 0
  generalize w.pt 0 = x at *
  rcases x0.eq_or_lt with rfl | h
  · simp [radius, Real.sqrt_eq_zero_of_nonpos]
  · have m0 : 0 < (l⁻¹)^2 := by positivity
    have D : 0 < 1-x+(l⁻¹)^2*x := by have := mul_pos m0 h; linarith
    rw [radius, radius, ← Real.sqrt_sq hl.le, ← Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
    congr 1
    field_simp
    ring

end Cloud

/-- **The configuration of lQ** is the dilated configuration of Q. -/
theorem cloud_dilate {m : ℕ} {l : ℝ} (hl : 0 < l) (Q : Matrix (Fin m) (Fin m) ℂ) :
    cloud ((l:ℂ) • Q) = (cloud Q).dilate l := by
  refine Cloud.ext_trace fun k => ?_
  have k0 := scale_pos k
  rw [Cloud.dilate_trace _ hl, cloud_trace _ k0, cloud_trace _ (by positivity),
    ← (scale_res (by positivity : 0 < scale k/l) Q hl).2, mul_div_cancel₀ _ hl.ne']

end SparseEdge.MicroLaw.Process
