module

public import SparseEdge.Bulk.ProjectiveGamma
public import SparseEdge.Bulk.Volume
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


noncomputable section
open MeasureTheory Matrix Set
open scoped Real ENNReal ComplexConjugate
namespace SparseEdge.Bulk

/-- The scalar factor obtained by integrating one eigenmode. -/
theorem integral_circular_exp_norm_sq (t : ℝ) :
    (∫ z, Complex.exp (Complex.I * t * (‖z‖ ^ 2 : ℝ)) ∂circular) =
      (1 - Complex.I * t)⁻¹ := by
  let a : ℂ := -(1 - Complex.I * t)
  have ha : a.re < 0 := by simp [a]
  rw [circular, integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z : ℂ, Complex.exp (a * (‖z‖ ^ 2 : ℝ)) / (π : ℂ) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (sq_nonneg _), weight_sq, Complex.real_smul,
        Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, div_mul_eq_mul_div,
        ← Complex.exp_add]
      unfold a
      ring_nf
    _ = _ := by
      rw [integral_div, ← integral_map (by fun_prop :
        AEMeasurable (fun z : ℂ => ‖z‖ ^ 2) volume)
        (f := fun s : ℝ => Complex.exp (a * s)) (by fun_prop),
        map_volume_norm_sq_complex, integral_smul_measure,
        ENNReal.toReal_ofReal Real.pi_pos.le, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_complex_Ioi ha, Complex.real_smul, mul_comm,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a, neg_div_neg_eq, one_div]

variable {ι : Type} [Fintype ι]

/-- Hermitian quadratic form in complex coordinates. -/
def qform (H : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ := star z ⬝ᵥ (H *ᵥ z)

lemma qform_mulVec (H A : Matrix ι ι ℂ) (z : ι → ℂ) :
    qform H (A *ᵥ z) = qform (Aᴴ * H * A) z := by
  rw [qform, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, qform]

variable [DecidableEq ι]

private lemma gauss_density_unitary (U : Matrix.unitaryGroup ι ℂ) (z : ι → ℂ) :
    (∏ i, weight ((U.val *ᵥ z) i) ^ 2) = ∏ i, weight (z i) ^ 2 := by
  have hs (x : ι → ℂ) : qform 1 x = ↑(∑ i, ‖x i‖ ^ 2) := by
    simp only [qform, one_mulVec, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have he := hs (U.val *ᵥ z)
  rw [qform_mulVec, mul_one, hu, hs] at he
  simp only [weight_sq, Finset.prod_div_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib, Complex.ofReal_injective he]

/-- A unitary change of basis preserves the joint standard circular law. -/
theorem measurePreserving_gaussVec_unitary (U : Matrix.unitaryGroup ι ℂ) :
    MeasurePreserving (fun z => U.val *ᵥ z) (gaussVec ι) (gaussVec ι) := by
  have hm : Measurable (fun z => U.val *ᵥ z) := by unfold mulVec dotProduct; fun_prop
  have hd : ‖U.val.det‖ ^ 2 = 1 := by
    have he : U.val.det * conj U.val.det = 1 := (det_of_mem_unitary U.property).2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm, gaussVec_density,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold weight; fun_prop) hF]
  symm
  have hn : U.val.det ≠ 0 := by intro h; simp [h] at hd
  rw [lintegral_mulVec_add U.val 0 hn (by unfold weight; fun_prop), hd]
  simp only [Pi.mul_apply, add_zero, gauss_density_unitary, ENNReal.ofReal_one, one_mul]

private lemma det_shift_eigenvalues (H : Matrix ι ι ℂ) (h : H.IsHermitian) :
    (1 - Complex.I • H).det = ∏ i, (1 - Complex.I * h.eigenvalues i) := by
  let U := h.eigenvectorUnitary
  have hd (A : Matrix ι ι ℂ) : (Unitary.conjStarAlgAut ℂ _ (star U) A).det = A.det := by
    rw [Unitary.conjStarAlgAut_star_apply, det_mul, det_mul, mul_right_comm,
      ← det_mul, U.property.1, det_one, one_mul]
  rw [← hd, map_sub, map_one, map_smul]
  unfold U
  rw [h.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_smul,
    ← diagonal_one, diagonal_sub, det_diagonal]
  rfl

theorem det_one_sub_I_smul_ne_zero (H : Matrix ι ι ℂ) (h : H.IsHermitian) :
    (1 - Complex.I • H).det ≠ 0 := by
  rw [det_shift_eigenvalues H h]
  refine Finset.prod_ne_zero_iff.mpr fun i _ he => ?_
  simpa using congrArg Complex.re he

private lemma exp_qform_eigenbasis (H : Matrix ι ι ℂ) (h : H.IsHermitian) (z : ι → ℂ) :
    Complex.exp (Complex.I * qform H (h.eigenvectorUnitary.val *ᵥ z)) =
      ∏ i, Complex.exp (Complex.I * h.eigenvalues i * (‖z i‖ ^ 2 : ℝ)) := by
  have hd := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hd
  rw [qform_mulVec, hd, qform, dotProduct, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  change Complex.exp (Complex.I * (conj (z i) * ((h.eigenvalues i : ℂ) * z i))) = _
  ring_nf

theorem integral_qform_exp (H : Matrix ι ι ℂ) (h : H.IsHermitian) :
    (∫ z, Complex.exp (Complex.I * qform H z) ∂gaussVec ι) =
      ((1 - Complex.I • H).det)⁻¹ := by
  have hp := measurePreserving_gaussVec_unitary h.eigenvectorUnitary
  conv_lhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by unfold qform mulVec dotProduct; fun_prop)]
  simp_rw [exp_qform_eigenbasis H h]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℂ) =>
    Complex.exp (Complex.I * h.eigenvalues i * (‖x‖ ^ 2 : ℝ))),
    det_shift_eigenvalues H h, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => integral_circular_exp_norm_sq _

theorem integrable_qform_exp (H : Matrix ι ι ℂ) (h : H.IsHermitian) :
    Integrable (fun z => Complex.exp (Complex.I * qform H z)) (gaussVec ι) :=
  Integrable.of_integral_ne_zero ((integral_qform_exp H h).trans_ne
    (inv_ne_zero (det_one_sub_I_smul_ne_zero H h)))

theorem norm_integral_qform_exp_sq (H : Matrix ι ι ℂ) (h : H.IsHermitian) :
    ‖∫ z, Complex.exp (Complex.I * qform H z) ∂gaussVec ι‖ ^ 2 =
      ((1 + H * H).det.re)⁻¹ := by
  have he : 1 + H * H = (1 - Complex.I • H) * (1 - Complex.I • H)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, h.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, sub_mul, one_mul, mul_add,
      mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul]
    abel
  rw [integral_qform_exp H h, norm_inv, inv_pow, he, det_mul, det_conjTranspose,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end SparseEdge.Bulk
