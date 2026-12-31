module

public import SparseEdge.Bulk.Chart
public import SparseEdge.Bulk.GaussianLawDensity
public import SparseEdge.Bulk.ScalarSchurBlocks
public import SparseEdge.Bulk.Volume

@[expose] public section


/-! # Projective coordinates of a circular Gaussian column

Split off the first complex coordinate, divide the tail by it, and finally
rescale the first coordinate to retain the phase and length of the column.
All densities here use ordinary product area.
-/

noncomputable section
open MeasureTheory Matrix
open scoped Real ENNReal ComplexConjugate

namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι]
local notation "n" => Fintype.card ι
local notation "J" => Unit ⊕ ι

def chartDensity (x : ι → ℂ) : ℝ :=
  (Fintype.card ι).factorial / π ^ n * ((1 + ∑ i, ‖x i‖ ^ 2)⁻¹) ^ (n + 1)

def chartLaw (ι : Type) [Fintype ι] : Measure (ι → ℂ) :=
  volume.withDensity fun x => ENNReal.ofReal (chartDensity x)

theorem continuous_chartDensity : Continuous (chartDensity (ι := ι)) := by
  simp_rw [show chartDensity = fun x : ι → ℂ =>
    (n).factorial / π ^ n * (chartScale x ^ 2) ^ (n + 1) by
      funext x; rw [chartDensity, chartScale_sq]]
  have := continuous_chartScale (ι := ι)
  fun_prop

theorem chartDensity_pos (x : ι → ℂ) : 0 < chartDensity x := by
  unfold chartDensity
  positivity

theorem lintegral_chartLaw {F : (ι → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂chartLaw ι) = ∫⁻ x, ENNReal.ofReal (chartDensity x) * F x :=
  lintegral_withDensity_eq_lintegral_mul volume
    continuous_chartDensity.measurable.ennreal_ofReal hF

private theorem scale_area {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z) = ENNReal.ofReal (r ^ 2) * ∫⁻ z : ℂ, f (r • z) := by
  have hp := pow_pos hr 2
  rw [← lintegral_map hf (by fun_prop : Measurable (fun z : ℂ => r • z)),
    Measure.map_addHaar_smul volume hr.ne', Complex.finrank_real_complex,
    abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp, lintegral_smul_measure,
    smul_eq_mul, ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top]

private theorem ratio_area {F : (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, F g) = ∫⁻ x : ι → ℂ, ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2*n)) *
      F (z • Sum.elim (1 : Unit → ℂ) x) := by
  classical
  have hs := volume_sumUnit ι ℂ
  rw [← hs.lintegral_comp hF]
  refine (lintegral_prod (μ := volume) (ν := volume) _
    (hF.comp hs.measurable).aemeasurable).trans ?_
  have hm : Measurable (fun p : ℂ × (ι → ℂ) =>
      p.1 • Sum.elim (1 : Unit → ℂ) p.2) := by
    apply Measurable.of_eval
    intro i
    cases i <;> simp <;> fun_prop
  conv_rhs => rw [lintegral_lintegral_swap (by
    apply Measurable.aemeasurable
    unfold Function.uncurry
    exact (by fun_prop : Measurable (fun p : (ι → ℂ) × ℂ =>
      ENNReal.ofReal (‖p.2‖ ^ (2*n)))).mul (hF.comp (hm.comp measurable_swap)))]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff]] with z hz
  have h := lintegral_mulVec_add (z • (1 : Matrix ι ι ℂ)) 0
    (by simp [hz]) ((hF.comp hs.measurable).comp
      (measurable_prodMk_left (x := z)))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [det_smul, det_one, mul_one, norm_pow, ← pow_mul, mul_comm n 2,
    smul_mulVec, one_mulVec, add_zero, Function.comp_apply] at h
  refine h.trans ?_
  congr 1
  apply lintegral_congr
  intro x
  congr 1
  funext i
  cases i <;> simp

private theorem chart_factor (x : ι → ℂ) (z : ℂ) :
    chartScale x ^ 2 * ‖chartScale x • z‖ ^ (2*n) =
      chartDensity x * (π ^ n / (n).factorial * ‖z‖ ^ (2*n)) := by
  have h : (n).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (chartScale_pos x), mul_pow,
    pow_mul (chartScale x), chartDensity, ← chartScale_sq, pow_succ]
  field_simp
  ring

/-- Product area in line coordinates. The complex scalar retains the phase. -/
theorem lintegral_volume_chart [DecidableEq ι] {F : (J → ℂ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ g, F g) = ∫⁻ x, (∫⁻ z : ℂ,
      ENNReal.ofReal (π ^ n / (n).factorial * ‖z‖ ^ (2*n)) * F (z • chartVec x))
        ∂chartLaw ι := by
  have hc := continuous_chartVec (ι := ι)
  rw [ratio_area hF, lintegral_chartLaw (by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop)]
  apply lintegral_congr
  intro x
  rw [scale_area (chartScale_pos x) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    chart_factor, ENNReal.ofReal_mul (chartDensity_pos x).le,
    chartVec_eq, smul_smul, Complex.real_smul, mul_comm (chartScale x : ℂ) z]

theorem sum_norm_sq_smul_chartVec [DecidableEq ι] (x : ι → ℂ) (z : ℂ) :
    ∑ i, ‖(z • chartVec x) i‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [chartVec_eq, Fintype.sum_sum_type, Fintype.sum_unique, Pi.smul_apply,
    smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [← Finset.mul_sum]
  rw [← mul_add, ← mul_add, norm_one, one_pow, chartScale_sq]
  field_simp

private theorem gaussian_chart_factor [DecidableEq ι] (x : ι → ℂ) (z : ℂ) :
    π ^ n / (n).factorial * ‖z‖ ^ (2*n) *
      (∏ i, weight ((z • chartVec x) i) ^ 2) =
      weight z ^ 2 * ‖z‖ ^ (2*n) / (n).factorial := by
  simp_rw [weight_sq, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    sum_norm_sq_smul_chartVec, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_unit, add_comm 1 n, pow_succ π]
  field_simp

theorem lintegral_gaussVec_chart [DecidableEq ι] {F : (J → ℂ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ g, F g ∂gaussVec (J)) = ∫⁻ x, (∫⁻ z : ℂ,
      ENNReal.ofReal (weight z ^ 2 * ‖z‖ ^ (2*n) / (n).factorial) * F (z • chartVec x))
        ∂chartLaw ι := by
  rw [gaussVec_density, lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop)
    hF, lintegral_volume_chart (by unfold weight; fun_prop)]
  refine lintegral_congr fun x => lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), gaussian_chart_factor]

theorem lintegral_chart_scalar (k : ℕ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (weight z ^ 2 * ‖z‖ ^ (2*k) / k.factorial)) = 1 := by
  have hi : (∫ z : ℂ, weight z ^ 2 * ‖z‖ ^ (2*k)) = k.factorial := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have h := integral_gaussian_moment k k
    simp only [mul_assoc, ← mul_pow, Complex.mul_conj', ite_true] at h
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      pow_mul] using h
  have hj : (∫ z : ℂ, weight z ^ 2 * ‖z‖ ^ (2*k) / k.factorial) = 1 := by
    rw [integral_div, hi, div_self (by positivity)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (hj.trans_ne one_ne_zero))
    (.of_forall fun z => by positivity), hj, ENNReal.ofReal_one]

theorem ratio_smul_chartVec [DecidableEq ι] (x : ι → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (fun i => (z • chartVec x) (.inr i) / (z • chartVec x) (.inl ())) = x := by
  have hs : (chartScale x : ℂ) ≠ 0 := by exact_mod_cast (chartScale_pos x).ne'
  funext i
  simp [chartVec_eq]
  field_simp

theorem lintegral_gaussVec_ratio {F : (ι → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, F (fun i => g (.inr i) / g (.inl ())) ∂gaussVec (J)) =
      ∫⁻ x, F x ∂chartLaw ι := by
  classical
  rw [lintegral_gaussVec_chart (by fun_prop)]
  apply lintegral_congr
  intro x
  conv_rhs => rw [← one_mul (F x), ← lintegral_chart_scalar n,
    ← lintegral_mul_const _ (by unfold weight; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff]] with z hz
  rw [ratio_smul_chartVec x hz]

theorem measurePreserving_gaussVec_ratio (ι : Type) [Fintype ι] :
    MeasurePreserving (fun g : Unit ⊕ ι → ℂ => fun i => g (.inr i) / g (.inl ()))
      (gaussVec (Unit ⊕ ι)) (chartLaw ι) := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (by fun_prop)]
  exact lintegral_gaussVec_ratio hF

instance : IsProbabilityMeasure (chartLaw ι) where
  measure_univ := by
    rw [← (measurePreserving_gaussVec_ratio ι).map_eq,
      Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

end SparseEdge.Bulk
