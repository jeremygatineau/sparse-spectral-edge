module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section


/-! # Means over disks and small exceptional sets

An analytic function is the mean of its values over a disk (`disk_mean`). Let m ≥ 0 have the sub-mean value
property over disks of radius one, let m ≤ A outside of a set of area at most q π, and let m ≤ M everywhere.
One mean gives m ≤ A+q M in a disk with the radius smaller by one, so after k steps m ≤ 2A+q^k M
(`iterate_mean`). If q is a negative power of a large number T and M is a power of T, a fixed number of steps
removes M. -/

open MeasureTheory Metric Set
open scoped Real
noncomputable section
namespace SparseEdge.Nearby

/-- The area of the unit disks. -/
lemma disk_area (w : ℂ) : volume.real (closedBall w 1) = π := by
  rw [measureReal_def, Complex.volume_closedBall]; simp

/-- **The mean value property for the unit disk.** -/
theorem disk_mean {f : ℂ → ℂ} {w : ℂ} (h : DifferentiableOn ℂ f (closedBall w 1)) :
    ∫ x in closedBall w 1, f x = π*f w := by
  let g (x : ℂ) : ℂ := (closedBall (0:ℂ) 1).indicator (fun x => f (w+x)) x
  have e : ∫ x in closedBall w 1, f x = ∫ x, g x := by
    rw [← integral_indicator measurableSet_closedBall, ← integral_add_left_eq_self _ w]
    congr 1; funext x
    simp only [g, indicator, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  rw [e, ← Complex.integral_comp_polarCoord_symm]
  have c (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap, Complex.exp_mul_I]
  have t : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  let F (p : ℝ × ℝ) : ℂ := p.1 • f (w+circleMap 0 p.1 p.2)
  have s : ∫ p in polarCoord.target, p.1 • g (Complex.polarCoord.symm p) = ∫ p in Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π, F p := by
    rw [t, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1; funext p
    by_cases h0 : 0 < p.1
    · by_cases h1 : p.1 ≤ 1 <;> by_cases h2 : p.2 ∈ Ioo (-π) π <;>
        simp [indicator, mem_prod, g, F, c, h0, h1, h2, abs_of_pos h0, -mem_Ioo]
    · simp [indicator, mem_prod, h0]
  have cF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (-π) π) := by
    refine continuousOn_fst.smul (h.continuousOn.comp (by unfold circleMap; fun_prop) fun p hp => ?_)
    simp [abs_of_nonneg hp.1.1, hp.1.2]
  have iF : IntegrableOn F (Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π) :=
    (cF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [s, Measure.volume_eq_prod, setIntegral_prod _ iF]
  have inner (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : ∫ θ in Ioo (-π) π, F (r, θ) = r*(2*π*f w) := by
    have a : Real.circleAverage f w r = f w := by
      refine DiffContOnCl.circleAverage ?_
      rw [abs_of_pos hr.1]
      exact (h.mono (closedBall_subset_closedBall hr.2)).diffContOnCl_ball (by exact subset_rfl)
    rw [Real.circleAverage_eq_integral_add (-π),
        intervalIntegral.integral_comp_add_right (fun θ => f (circleMap w r θ)),
      zero_add, show 2*π+-π = π by ring, Complex.real_smul] at a
    have b : ∫ θ in (-π)..π, f (w+circleMap 0 r θ) = 2*π*f w := by
      have p : (2*π:ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [← a]
      simp only [circleMap, zero_add]
      push_cast
      rw [mul_inv_cancel_left₀ p]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp only [F]
    rw [intervalIntegral.integral_smul, b, Complex.real_smul]
  rw [setIntegral_congr_fun measurableSet_Ioc inner, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const]
  have : ∫ x in (0:ℝ)..1, (x:ℂ) = 1/2 := by
    rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
  rw [this]; ring

/-- **Removing a small exceptional set.** -/
theorem iterate_mean {m : ℂ → ℝ} {R A M q : ℝ} {E : Set ℂ} (mE : MeasurableSet E) (A0 : 0 ≤ A) (M0 : 0 ≤ M)
    (q0 : 0 ≤ q) (q1 : q ≤ 1/2) (hE : volume E ≤ .ofReal (π*q)) (cm : ContinuousOn m (closedBall 0 R))
    (off : ∀ x ∈ closedBall 0 R, x ∉ E → m x ≤ A) (top : ∀ x ∈ closedBall 0 R, m x ≤ M)
    (sub : ∀ w, closedBall w 1 ⊆ closedBall 0 R → π*m w ≤ ∫ x in closedBall w 1, m x) (k : ℕ) :
    ∀ w ∈ closedBall (0:ℂ) (R-k), m w ≤ 2*A+q^k*M := by
  induction k with
  | zero => intro w hw; simpa using (top w (by simpa using hw)).trans (by linarith : M ≤ 2*A+M)
  | succ k ih =>
    intro w hw
    set S := 2*A+q^k*M
    have S0 : 0 ≤ S := by positivity
    have inn : closedBall w 1 ⊆ closedBall 0 (R-k) := by
      refine closedBall_subset_closedBall' ?_
      have := mem_closedBall.1 hw
      push_cast at this; linarith
    have inR : closedBall w 1 ⊆ closedBall 0 R :=
      inn.trans (closedBall_subset_closedBall (by linarith [k.cast_nonneg (α := ℝ)]))
    have fin : volume (closedBall w 1) ≠ ⊤ := measure_closedBall_lt_top.ne
    have fE : volume.restrict (closedBall w 1) E ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Measure.restrict_apply_le _ _).trans hE)
    have iE : IntegrableOn (E.indicator fun _ => S) (closedBall w 1) :=
      (integrable_indicator_iff mE).2 (integrableOn_const fE)
    have b : ∫ x in closedBall w 1, m x ≤ ∫ x in closedBall w 1, (A+E.indicator (fun _ => S) x) := by
      refine setIntegral_mono_on ((cm.mono inR).integrableOn_compact (isCompact_closedBall w 1))
        ((integrableOn_const fin).add iE) measurableSet_closedBall fun x hx => ?_
      by_cases h : x ∈ E
      · rw [indicator_of_mem h]; linarith [ih x (inn hx)]
      · rw [indicator_of_notMem h, add_zero]; exact off x (inR hx) h
    rw [integral_add (integrableOn_const fin) iE, setIntegral_const, disk_area, integral_indicator_const _ mE] at b
    have v : (volume.restrict (closedBall w 1)).real E ≤ π*q :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((Measure.restrict_apply_le _ _).trans hE)
    have s := (sub w inR).trans b
    simp only [smul_eq_mul] at s
    have t : π*m w ≤ π*(A+q*S) := by nlinarith [mul_le_mul_of_nonneg_right v S0]
    have t := le_of_mul_le_mul_left t Real.pi_pos
    have u : q*(2*A) ≤ A := by nlinarith
    calc m w ≤ A+q*S := t
      _ = A+q*(2*A)+q^(k+1)*M := by simp only [S]; ring
      _ ≤ _ := by linarith

end SparseEdge.Nearby
