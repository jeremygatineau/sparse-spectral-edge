module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import SparseEdge.Coarse.PowerIntegral
public import SparseEdge.Coarse.RandomCount

@[expose] public section


/-! # The limiting measure of the logarithmic count

The one-third law of the transforms belongs to the density C x^(1/3)/(1+x²) on x > 0, with the weight 1/(1+x²)
of `Coarse/RandomCount`. Its image under the compact variable y = 1/(1+x²) is `candidate C`. It has no mass at the
threshold y = 1/2, its transforms are C t^(1/3) π/√3 (`candidate_test`), and the count of x ≤ 1 is
C ∫₀¹ x^(1/3) dx = 3C/4 (`candidate_window`). So `count_in_probability` turns the one-third law of the
transforms into the count, `power_count_in_probability`. -/
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace SparseEdge.SingularValues

/-- The weighted power law on the positive half-line in the compact variable. -/
def candidate (C : ℝ) : Measure Interval :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x => ENNReal.ofReal (C * (x ^ (1/3:ℝ) / (1+x^2))))).map compactify

instance candidate_finite (C : ℝ) : IsFiniteMeasure (candidate C) := by
  have hi : Integrable (fun x : ℝ => x ^ (1/3:ℝ) / (1+x^2)) (volume.restrict (Ioi 0)) :=
    .of_integral_ne_zero (by rw [power_integral]; positivity)
  have := isFiniteMeasure_withDensity_ofReal (hi.const_mul C).hasFiniteIntegral
  unfold candidate
  infer_instance

private lemma compactify_measurable : Measurable compactify := by
  unfold compactify
  apply Measurable.subtype_mk
  fun_prop

private lemma candidate_threshold (C : ℝ) : candidate C {y | y.val = 1/2} = 0 := by
  have m : MeasurableSet {y : Interval | y.val = 1/2} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [candidate, Measure.map_apply compactify_measurable m]
  refine (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous ?_
  refine measure_mono_null (t := {1, -1}) (fun x hx => ?_) (((finite_singleton (-1:ℝ)).insert 1).measure_zero _)
  have e : 1 / (1+x^2) = (1:ℝ)/2 := hx
  rw [div_eq_div_iff (by positivity) (by norm_num)] at e
  exact sq_eq_one_iff.mp (by linarith)

private lemma candidate_integral {C : ℝ} (hC : 0 ≤ C) {f : Interval → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂candidate C = C * ∫ x in Ioi (0:ℝ), x ^ (1/3:ℝ) / (1+x^2) * f (compactify x) := by
  rw [candidate, integral_map compactify_measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

private lemma candidate_test {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    scale k * (∫ y, test k y ∂candidate C) = C * (scale k ^ (1/3:ℝ) * (π / √3)) := by
  rw [candidate_integral hC (test k).continuous.measurable, mul_left_comm,
    ← power_integral_scaled (show 0 < scale k by unfold scale; positivity), ← integral_const_mul]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_)
  rw [← test_formula]
  ring

private lemma candidate_window {C : ℝ} (hC : 0 ≤ C) : ∫ y, countWindow y ∂candidate C = 3*C/4 := by
  have hm : Measurable countWindow := .ite (measurableSet_le measurable_const measurable_subtype_coe)
    measurable_subtype_coe.inv measurable_const
  have e : ∫ x in Ioi (0:ℝ), x ^ (1/3:ℝ) / (1+x^2) * countWindow (compactify x) =
      ∫ x in Ioi (0:ℝ), (Iic (1:ℝ)).indicator (fun u => u ^ (1/3:ℝ)) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [div_eq_mul_one_div, mul_assoc, countWindow, window_identity x (mem_Ioi.mp hx).le]
    simp [Set.indicator, mul_ite]
  rw [candidate_integral hC hm, e, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_rpow (.inl (by norm_num)),
    one_rpow, Real.zero_rpow (by norm_num)]
  ring

/-- The inversion: the limits of the transform at scale one and at the countable family of scales give the limit of the
number of points up to one. -/
theorem power_count_in_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {C : ℝ} (hC : 0 ≤ C)
    (x : (n : ℕ) → Ω → Fin n → ℝ) (hx : ∀ n ω j, 0 ≤ x n ω j)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (mass : TendstoInMeasure P (fun n ω => w n * ∑ j, 1 / (1 + x n ω j ^ 2))
      atTop (fun _ => C * (π / √3)))
    (ht : ∀ k, TendstoInMeasure P
      (fun n ω => w n * ∑ j, scale k / (x n ω j ^ 2 + scale k ^ 2))
      atTop (fun _ => C * (scale k ^ (1/3:ℝ) * (π / √3)))) :
    TendstoInMeasure P (fun n ω => w n * ∑ j, if x n ω j ≤ 1 then (1 : ℝ) else 0)
      atTop (fun _ => 3*C/4) := by
  let G : C(Interval, ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 (candidate C) ℝ)
  have hG (f : C(Interval, ℝ)) : G f = ∫ y, f y ∂candidate C :=
    (L1.integral_eq _).symm.trans <| (L1.integral_eq_integral _).trans (integral_congr_ae (ContinuousMap.coeFn_toLp _ f))
  rw [← candidate_window hC]
  refine count_in_probability x hx w hw (candidate C) (candidate_threshold C) G hG ?_ fun k => ?_
  · have e : G 1 = C * (π / √3) := by
      rw [hG, ← power_integral]
      simpa using candidate_integral hC (f := fun _ => 1) measurable_const
    rwa [e]
  · rw [hG, candidate_test hC]
    exact ht k

end SparseEdge.SingularValues
