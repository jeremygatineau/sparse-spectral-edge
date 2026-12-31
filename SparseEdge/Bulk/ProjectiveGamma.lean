module

public import SparseEdge.Bulk.Projective
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gamma

@[expose] public section


/-! # Independence of the Gaussian line and squared column length -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace SparseEdge.Bulk

/-- Disk areas determine the pushforward on the entire half-line. -/
theorem map_volume_norm_sq_complex :
    Measure.map (fun z : ℂ => ‖z‖ ^ 2) volume =
      ENNReal.ofReal π • volume.restrict (Ici (0 : ℝ)) := by
  let μ : Measure ℝ := ENNReal.ofReal π • volume.restrict (Ici (0 : ℝ))
  let ν := Measure.map (fun z : ℂ => ‖z‖ ^ 2) volume
  have hm (b : ℝ) : μ (Iic b) = ENNReal.ofReal π * ENNReal.ofReal b := by
    unfold μ
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iic, inter_comm, Ici_inter_Iic,
      Real.volume_Icc, sub_zero]
  have hf (b : ℝ) : μ (Iic b) ≠ ⊤ := by rw [hm]; finiteness
  have he (b : ℝ) : ν (Iic b) = μ (Iic b) := by
    unfold ν
    rw [hm, Measure.map_apply (by fun_prop) measurableSet_Iic]
    by_cases hb : 0 ≤ b
    · have h : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic b = Metric.closedBall 0 (√b) := by
        ext z
        simp [Metric.mem_closedBall, Real.le_sqrt (norm_nonneg z) hb]
      rw [h, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hb, mul_comm]
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    · have h : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic b = ∅ := by
        ext z
        simp [lt_of_lt_of_le (lt_of_not_ge hb) (sq_nonneg ‖z‖) |>.not_ge]
      rw [h, measure_empty, ENNReal.ofReal_of_nonpos (lt_of_not_ge hb).le, mul_zero]
  symm
  refine Measure.ext_of_Ioc' μ ν (fun a b _ =>
    (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (lt_top_iff_ne_top.mpr (hf b))).ne) ?_
  intro a b hab
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hf a),
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by rw [he]; exact hf a),
    he, he]

theorem lintegral_norm_sq_complex {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : ℂ, F (‖z‖ ^ 2)) = ENNReal.ofReal π * ∫⁻ s in Ici (0 : ℝ), F s := by
  rw [← lintegral_map hF (by fun_prop : Measurable (fun z : ℂ => ‖z‖ ^ 2)),
    map_volume_norm_sq_complex, lintegral_smul_measure, smul_eq_mul]

theorem lintegral_chart_scalar_gamma (k : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : ℂ, ENNReal.ofReal (weight z ^ 2 * ‖z‖ ^ (2*k) / k.factorial) * F (‖z‖ ^ 2)) =
      ∫⁻ s, F s ∂gammaMeasure (k + 1) 1 := by
  simp_rw [weight_sq, pow_mul]
  rw [lintegral_norm_sq_complex (F := fun s =>
      ENNReal.ofReal (Real.exp (-s) / π * s ^ k / k.factorial) * F s) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (gammaPDF (k + 1) 1) from (measurable_gammaPDFReal _ _).ennreal_ofReal) hF]
  symm
  refine (setLIntegral_eq_of_support_subset (s := Ici (0 : ℝ)) ?_).symm.trans ?_
  · intro s hs
    by_contra h
    exact hs (by simp [gammaPDF_of_neg (lt_of_not_ge (show ¬0 ≤ s from h))])
  · apply setLIntegral_congr_fun measurableSet_Ici
    intro s hs
    simp only [Pi.mul_apply, gammaPDF_of_nonneg (show 0 ≤ s from hs), Real.one_rpow,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast, one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 2
    ring_nf
    field_simp

variable {ι : Type} [Fintype ι]

theorem lintegral_gaussVec_ratio_norm_sq {F : (ι → ℂ) × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ g, F ((fun i => g (.inr i) / g (.inl ())), ∑ i, ‖g i‖ ^ 2)
      ∂gaussVec (Unit ⊕ ι)) =
      ∫⁻ x, (∫⁻ s, F (x, s) ∂gammaMeasure (Fintype.card ι + 1) 1) ∂chartLaw ι := by
  classical
  rw [lintegral_gaussVec_chart (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [← lintegral_chart_scalar_gamma _ (F := fun s => F (x, s)) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff]] with z hz
  rw [ratio_smul_chartVec x hz, sum_norm_sq_smul_chartVec]

/-- The squared length is independent of the line and has shape equal to
the complex dimension and unit rate. -/
theorem measurePreserving_gaussVec_ratio_norm_sq (ι : Type) [Fintype ι] :
    MeasurePreserving (fun g : Unit ⊕ ι → ℂ =>
      ((fun i => g (.inr i) / g (.inl ())), ∑ i, ‖g i‖ ^ 2))
      (gaussVec (Unit ⊕ ι)) ((chartLaw ι).prod (gammaMeasure (Fintype.card ι + 1) 1)) := by
  have : IsProbabilityMeasure (gammaMeasure (Fintype.card ι + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (by fun_prop), lintegral_prod F hF.aemeasurable]
  exact lintegral_gaussVec_ratio_norm_sq hF

/-- For tests insensitive to phase, use squared column length as the radial
variable. The factor of π per coordinate converts normalized to ordinary area. -/
theorem lintegral_volume_ratio_norm_sq {F : (ι → ℂ) × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ g : Unit ⊕ ι → ℂ, F ((fun i => g (.inr i) / g (.inl ())), ∑ i, ‖g i‖ ^ 2)) =
      ∫⁻ x, (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal
        (π ^ (Fintype.card ι + 1) / (Fintype.card ι).factorial * s ^ Fintype.card ι) *
          F (x, s)) ∂chartLaw ι := by
  classical
  rw [lintegral_volume_chart (by fun_prop)]
  apply lintegral_congr
  intro x
  let f (s : ℝ) := ENNReal.ofReal
    (π ^ Fintype.card ι / (Fintype.card ι).factorial * s ^ Fintype.card ι) * F (x, s)
  refine Eq.trans (b := ∫⁻ z : ℂ, f (‖z‖ ^ 2)) ?_ ?_
  · apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff]] with z hz
    rw [ratio_smul_chartVec x hz, sum_norm_sq_smul_chartVec, pow_mul]
  · rw [lintegral_norm_sq_complex (F := f) (by unfold f; fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro s
    unfold f
    rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, pow_succ]
    congr 2
    ring

end SparseEdge.Bulk
