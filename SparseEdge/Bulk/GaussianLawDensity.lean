module

public import SparseEdge.Bulk.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-! # Densities of circular vectors and rectangular arrays in product area -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace SparseEdge.Bulk

lemma pi_density_of_integrable (ι : Type*) [Fintype ι] {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {μ : Measure E} [SigmaFinite μ]
    {p : E → ℝ} (hp : Integrable p) (hn : ∀ x, 0 ≤ p x)
    (hμ : μ = volume.withDensity fun x => ENNReal.ofReal (p x)) :
    (Measure.pi fun _ : ι => μ) = volume.withDensity
      (fun x : ι → E => ENNReal.ofReal (∏ i, p (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change ∫⁻ x, _ ∂((Measure.pi fun _ : ι => (volume : Measure E)).restrict _) = _
  rw [Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal,
    integral_fintype_prod_eq_prod (fun _ : ι => p), ENNReal.ofReal_prod_of_nonneg]
  · refine prod_congr rfl fun i _ => ?_
    rw [hμ, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal hp.restrict (.of_forall hn)]
  · exact fun i _ => integral_nonneg hn
  · exact Integrable.fintype_prod (f := fun _ : ι => p) fun _ => hp.restrict
  · exact .of_forall fun x => prod_nonneg fun _ _ => hn _

private lemma integrable_weight_sq : Integrable (fun z : ℂ => weight z ^ 2) :=
  Integrable.of_integral_ne_zero (weight_integral.trans_ne one_ne_zero)

lemma gaussVec_density (ι : Type*) [Fintype ι] : gaussVec ι = volume.withDensity
    (fun x : ι → ℂ => ENNReal.ofReal (∏ i, weight (x i) ^ 2)) :=
  pi_density_of_integrable ι (μ := circular) (p := fun z => weight z ^ 2) integrable_weight_sq (fun _ => sq_nonneg _) rfl

lemma gaussMat_density (ι κ : Type*) [Fintype ι] [Fintype κ] :
    gaussMat ι κ = volume.withDensity
      (fun A : ι → κ → ℂ => ENNReal.ofReal (∏ i, ∏ j, weight (A i j) ^ 2)) :=
  pi_density_of_integrable ι (μ := gaussVec κ) (p := fun x => ∏ j, weight (x j) ^ 2)
    (Integrable.fintype_prod (f := fun _ : κ => fun z => weight z ^ 2)
      (μ := fun _ => volume) fun _ => integrable_weight_sq)
    (fun _ => prod_nonneg fun _ _ => sq_nonneg _) (gaussVec_density κ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma lintegral_gaussVec_shift (M : ι → ℂ) {F : (ι → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ G, F (M + G) ∂gaussVec ι) =
      ∫⁻ A, ENNReal.ofReal (∏ i, weight (A i - M i) ^ 2) * F A := by
  rw [gaussVec_density, lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop)
    (by fun_prop)]
  conv_rhs => rw [← lintegral_add_left_eq_self _ M]
  simp only [Pi.mul_apply, Pi.add_apply, add_sub_cancel_left]

lemma lintegral_gaussMat_shift (M : ι → κ → ℂ) {F : (ι → κ → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ G, F (M + G) ∂gaussMat ι κ) =
      ∫⁻ A, ENNReal.ofReal (∏ i, ∏ j, weight (A i j - M i j) ^ 2) * F A := by
  rw [gaussMat_density, lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop)
    (by fun_prop)]
  conv_rhs => rw [← lintegral_add_left_eq_self _ M]
  simp only [Pi.mul_apply, Pi.add_apply, add_sub_cancel_left]

end SparseEdge.Bulk
