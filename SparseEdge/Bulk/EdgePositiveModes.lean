module

public import SparseEdge.Bulk.EdgePositiveAngle

@[expose] public section


open MeasureTheory Real
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

def smooth (a x : ℂ) := (1 + ‖x-a‖^2)⁻¹

lemma smooth_le (a x : ℂ) : smooth a x ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

lemma smooth_cont (a : ℂ) : Continuous (smooth a) := by
  have c : Continuous (fun x : ℂ => 1 + ‖x-a‖^2) := by fun_prop
  exact c.inv₀ fun x => by positivity

lemma rotated (a : ℂ) {f : ℂ → ℝ} (hi : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (hr : ∀ u : ℂ, ‖u‖ = 1 → ∀ x, f (u*x) = f x) :
    (∫ x, smooth a x * f x) = ∫ x, (√(disc a x))⁻¹ * f x := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2*π))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let F (θ : ℝ) (x : ℂ) := smooth a (circleMap 0 1 θ * x) * f x
  have i : Integrable (Function.uncurry F) (μ.prod volume) := by
    have c : Continuous (fun p : ℝ × ℂ => smooth a (circleMap 0 1 p.1 * p.2)) :=
      (smooth_cont a).comp (by fun_prop)
    refine (hi.comp_snd μ).mono' (c.aestronglyMeasurable.mul
      (hi.comp_snd μ).aestronglyMeasurable) (.of_forall fun p => ?_)
    change ‖smooth a _ * f p.2‖ ≤ f p.2
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold smooth; positivity) (hp _))]
    exact mul_le_of_le_one_left (hp _) (smooth_le _ _)
  have l (θ : ℝ) : (∫ x, F θ x) = ∫ x, smooth a x*f x := by
    let u := circleMap 0 1 θ
    have hu : ‖u‖ = 1 := by simp [u,norm_circleMap_zero]
    let e := rotation (⟨u,mem_sphere_zero_iff_norm.mpr hu⟩ : Circle)
    have t := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => smooth a x*f x)
    change (∫ x, smooth a (u*x)*f (u*x)) = _ at t
    simp_rw [hr u hu] at t
    exact t
  have r (x : ℂ) : (∫ θ, F θ x ∂μ) = (2*π)*((√(disc a x))⁻¹ * f x) := by
    have t := angular a x
    rw [circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le,smul_eq_mul,
      inv_mul_eq_div,div_eq_iff Real.two_pi_pos.ne',mul_comm _ (2*π)] at t
    unfold F
    rw [integral_mul_const,← mul_assoc]
    exact congrArg (· * f x) t
  have e := integral_integral_swap (f := F) i
  simp_rw [l,r] at e
  rw [integral_const,integral_const_mul,smul_eq_mul] at e
  have hμ : μ.real Set.univ = 2*π := by simp [μ,measureReal_def,Real.volume_Ioc,Real.pi_pos.le]
  rw [hμ] at e
  exact mul_left_cancel₀ Real.two_pi_pos.ne' e

def density (k : ℕ) (z : ℂ) := weight z ^ 2 * (‖z‖^2)^k / k.factorial

lemma density_pos (k : ℕ) (z : ℂ) : 0 ≤ density k z := by unfold density; positivity

lemma weighted (k j : ℕ) :
    (∫ z, density k z * (‖z‖^2)^j) = ((k+j).factorial : ℝ) / k.factorial := by
  have h := moment (k+j)
  rw [circular, integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] at h
  rw [← h,← integral_div]
  exact integral_congr_ae (.of_forall fun z => by simp only [density,pow_add]; ring)

lemma weighted_int (k j : ℕ) : Integrable (fun z => density k z * (‖z‖^2)^j) :=
  .of_integral_ne_zero ((weighted k j).trans_ne (by positivity))

lemma mass (k : ℕ) : (∫ z, density k z) = 1 := by
  simpa [div_self (by positivity : (k.factorial:ℝ) ≠ 0)] using weighted k 0

lemma density_int (k : ℕ) : Integrable (density k) := .of_integral_ne_zero ((mass k).trans_ne one_ne_zero)
end SparseEdge.Bulk.EdgePositive
