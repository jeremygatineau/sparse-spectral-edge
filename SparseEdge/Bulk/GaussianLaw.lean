module

public import SparseEdge.Bulk.GaussianLawDensity
public import SparseEdge.Gauss.Moment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section


/-! # Circular Gaussian matrices from independent real coordinates -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal
namespace SparseEdge.Bulk
open MicroLaw

private lemma half_pdf (z : ℂ) :
    (∏ i, gaussianPDFReal 0 (1/2) (Complex.measurableEquivPi z i)) = weight z ^ 2 := by
  simp only [Fin.prod_univ_two, Complex.measurableEquivPi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, gaussianPDFReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    sub_zero, weight_sq, Complex.sq_norm, Complex.normSq_apply]
  rw [show 2 * π * (1 / 2) = π by ring, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    div_one, div_one, mul_mul_mul_comm, ← Real.exp_add, ← sq, inv_pow,
    Real.sq_sqrt Real.pi_pos.le]
  rw [show -z.re ^ 2 + -z.im ^ 2 = -(z.re * z.re + z.im * z.im) by ring]
  ring

private lemma circular_to_real : MeasurePreserving Complex.measurableEquivPi circular
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 (1/2)) := by
  refine ⟨Complex.measurableEquivPi.measurable, ?_⟩
  rw [pi_density_of_integrable (Fin 2) (μ := gaussianReal 0 (1/2))
    (integrable_gaussianPDFReal 0 (1/2)) (gaussianPDFReal_nonneg _ _)
    (gaussianReal_of_var_ne_zero _ (by norm_num))]
  ext s hs
  rw [Complex.measurableEquivPi.map_apply, circular, withDensity_apply _
    (Complex.measurableEquivPi.measurable hs), withDensity_apply _ hs,
    (Complex.volume_preserving_equiv_pi.restrict_preimage hs).lintegral_map_equiv]
  simp_rw [half_pdf]

private lemma std_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) (std (ι × κ))
      (Measure.pi fun _ : ι => std κ) := by
  apply MeasurePreserving.symm (e := (MeasurableEquiv.curry ι κ ℝ).symm)
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  rw [MeasurableEquiv.map_apply, Fintype.prod_prod_type]
  have pre : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i,j) := by
    ext x
    simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [pre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Each real coordinate has variance one half after rescaling. -/
private lemma half_scale : MeasurePreserving (fun x : ℝ => x * (√2)⁻¹)
    (gaussianReal 0 1) (gaussianReal 0 (1/2)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_mul_const, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  simp [inv_pow, Real.sq_sqrt, one_div]

private lemma entry_law :
    MeasurePreserving (fun g : Fin complexNoise.c → ℝ => ∑ a, (g a : ℂ) * complexNoise.e a)
      (std (Fin complexNoise.c)) circular := by
  have h := circular_to_real.symm.comp
    (measurePreserving_pi (fun _ : Fin 2 => gaussianReal 0 1)
      (fun _ => gaussianReal 0 (1/2)) (f := fun _ x => x * (√2)⁻¹) fun _ => half_scale)
  have e : (fun g : Fin complexNoise.c → ℝ => ∑ a, (g a : ℂ) * complexNoise.e a) =
      Complex.measurableEquivPi.symm ∘ (fun (g : Fin 2 → ℝ) a => g a * (√2)⁻¹) := by
    funext g
    change (∑ a : Fin 2, (g a : ℂ) * ![(((√2)⁻¹ : ℝ) : ℂ), ((√2)⁻¹ : ℝ)*Complex.I] a) =
      Complex.measurableEquivPi.symm (fun a => g a * (√2)⁻¹)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.measurableEquivPi_symm_apply, Complex.ofReal_mul, mul_assoc]
  rw [e]
  exact h

private lemma row_law (κ : Type*) [Fintype κ] :
    MeasurePreserving (fun (g : κ × Fin complexNoise.c → ℝ) j =>
      ∑ a, (g (j,a) : ℂ) * complexNoise.e a) (std (κ × Fin complexNoise.c)) (gaussVec κ) :=
  (measurePreserving_pi (fun _ : κ => std (Fin complexNoise.c)) (fun _ => circular)
    (f := fun _ g => ∑ a, (g a : ℂ) * complexNoise.e a) fun _ => entry_law).comp
      (std_curry κ (Fin complexNoise.c))

/-- The real-coordinate noise used for replacement has the product area law. -/
lemma measurePreserving_complexNoise_mat (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun g i j => complexNoise.mat g i j)
      (std (ι × κ × Fin complexNoise.c)) (gaussMat ι κ) :=
  (measurePreserving_pi (fun _ : ι => std (κ × Fin complexNoise.c)) (fun _ => gaussVec κ)
    (f := fun _ g j => ∑ a, (g (j,a) : ℂ) * complexNoise.e a) fun _ => row_law κ).comp
      (std_curry ι (κ × Fin complexNoise.c))

end SparseEdge.Bulk
