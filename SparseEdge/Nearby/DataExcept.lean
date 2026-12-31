module

public import SparseEdge.Nearby.DataDisk
public import SparseEdge.Nearby.DataMass

@[expose] public section


/-! # One direction, with high probability

The points w of a disk at which the one-shift estimate fails form a random set. By Fubini its mean area is at
most a constant times T^(-1/8), so the area is at most π T^(-1/9) with high probability (`area_small`).
Together with the small mass of the smoothed zeros this gives the hypotheses of `disk_data`, and so the data
of the pencil on every disk with high probability (`direction_data`). -/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal ENNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen

/-- The points of the disk at which the estimate of the one-shift theorem holds for the second and the fourth
moment. -/
def regular (d δ : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : Set ℂ :=
  {w | (nearby d v w n A).det ≠ 0 ∧ |‖inverse d v w n A‖^2-‖inverse d v 0 n A‖^2+2*(conj v*w).re| ≤ δ ∧
    |‖inverse d v w n A*(inverse d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ}

/-- The exceptional set in the disk of radius R. -/
def except (d δ R : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : Set ℂ := closedBall 0 R \ regular d δ v n A

lemma measurable_le {U : Set ℂ} (oU : IsOpen U) {f : ℂ → ℝ} (cf : ContinuousOn f U) (δ : ℝ) :
    MeasurableSet {w | w ∈ U ∧ f w ≤ δ} := by
  have e : {w | w ∈ U ∧ f w ≤ δ} = U \ (U ∩ f ⁻¹' Ioi δ) :=
    Set.ext fun w => ⟨fun h => ⟨h.1, fun c => not_lt.2 h.2 c.2⟩, fun h => ⟨h.1, not_lt.1 fun c => h.2 ⟨h.1, c⟩⟩⟩
  rw [e]
  exact oU.measurableSet.diff (cf.isOpen_inter_preimage oU isOpen_Ioi).measurableSet

lemma measurable_except (d δ R : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : MeasurableSet (except d δ R v n A) := by
  refine measurableSet_closedBall.diff ?_
  let U := {w : ℂ | (nearby d v w n A).det ≠ 0}
  have p : Continuous fun w => (pencil (nearby d v 0 n A) (slopeOf n) w).det := by
    refine Continuous.matrix_det ?_
    unfold pencil
    exact continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
  simp only [nearby_pencil] at p
  have oU : IsOpen U := isOpen_ne_fun p continuous_const
  have det (w) (hw : w ∈ U) : (pencil (nearby d v 0 n A) (slopeOf n) w).det ≠ 0 := by rw [nearby_pencil]; exact hw
  have c1 : ContinuousOn (fun w => ‖inverse d v w n A‖^2) U := (field_diff (T := time n) det).continuousOn.norm.pow 2
  have c2 : ContinuousOn (fun w => ‖inverse d v w n A*(inverse d v w n A)ᴴ‖^2) U := quart_cont (T := time n) det
  have c3 : Continuous fun w : ℂ => 2*(conj v*w).re :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have a := measurable_le oU ((c1.sub (continuousOn_const (c := ‖inverse d v 0 n A‖^2))).add c3.continuousOn).abs δ
  have b := measurable_le oU (c2.sub (continuousOn_const (c := d/(d-1)))).abs δ
  have e : regular d δ v n A = {w | w ∈ U ∧ |‖inverse d v w n A‖^2-‖inverse d v 0 n A‖^2+2*(conj v*w).re| ≤ δ} ∩
      {w | w ∈ U ∧ |‖inverse d v w n A*(inverse d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ} :=
    Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [e]; exact a.inter b

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
include hd hv

/-- **The exceptional set has a small area.** -/
theorem area_small {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) : ∀ᶠ x in inProbability (tiltedLaw d time) atTop,
    volume (except d δ R (v x.1) x.1 x.2) ≤ .ofReal (π*time x.1^(-(1/9):ℝ)) := by
  refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/72)).comp time_large).const_mul (R^2)))
  filter_upwards [good_uniform hd hv hv hR hδ] with n h
  set P := tiltedLaw d time n
  have T0 := time_pos n
  have q0 : 0 < time n^(-(1/9):ℝ) := Real.rpow_pos_of_pos T0 _
  have mE := measurable_except d δ R (v n) n
  -- Fubini on a finite space
  have fub : ∫⁻ A, volume (except d δ R (v n) n A) ∂P ≤ .ofReal (R^2*π*time n^(-(1/8):ℝ)) := by
    calc ∫⁻ A, volume (except d δ R (v n) n A) ∂P = ∑ A, volume (except d δ R (v n) n A)*P {A} := lintegral_fintype _
      _ = ∫⁻ w, ∑ A, (except d δ R (v n) n A).indicator 1 w*P {A} := by
          rw [lintegral_finsetSum _ fun A _ => (measurable_one.indicator (mE A)).mul_const _]
          exact Finset.sum_congr rfl fun A _ => by
            rw [lintegral_mul_const _ (measurable_one.indicator (mE A)), lintegral_indicator_one (mE A)]
      _ ≤ ∫⁻ w, (closedBall (0:ℂ) R).indicator (fun _ => .ofReal (time n^(-(1/8):ℝ))) w := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ closedBall (0:ℂ) R
          · rw [indicator_of_mem hw]
            have e : ∑ A, (except d δ R (v n) n A).indicator 1 w*P {A} = P {A | w ∈ except d δ R (v n) n A} := by
              rw [← lintegral_indicator_one (Set.toFinite _).measurableSet, lintegral_fintype]
              exact Finset.sum_congr rfl fun A _ => rfl
            rw [e, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
            refine ENNReal.ofReal_le_ofReal ((measureReal_mono (s₂ := {A | ¬ Good d δ (v n) (v n) w n A})
                fun A hA g => ?_).trans
              (h w hw))
            exact hA.2 ⟨g.det, g.two, g.four⟩
          · rw [indicator_of_notMem hw]
            refine (Finset.sum_eq_zero fun A _ => ?_).le
            rw [indicator_of_notMem fun c : w ∈ except d δ R (v n) n A => hw c.1, zero_mul]
      _ = _ := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, Complex.volume_closedBall,
            ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have m := meas_ge_le_lintegral_div (μ := P) (f := fun A => volume (except d δ R (v n) n A))
    (measurable_of_finite _).aemeasurable (ε := .ofReal (π*time n^(-(1/9):ℝ)))
    (by simpa using by positivity) ENNReal.ofReal_ne_top
  have m := (measure_mono (μ := P) (s := {A | ¬ volume (except d δ R (v n) n A) ≤ .ofReal (π*time n^(-(1/9):ℝ))})
    fun A hA => (not_le.1 hA).le).trans (m.trans (ENNReal.div_le_div_right fub _))
  rw [← ENNReal.ofReal_div_of_pos (by positivity)] at m
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) m).trans (le_of_eq ?_)
  have e : time n^(-(1/8):ℝ) = time n^(-(1/72):ℝ)*time n^(-(1/9):ℝ) := by rw [← Real.rpow_add T0]; norm_num
  rw [e]; field_simp

/-- **The data of one direction on a disk**, with high probability. -/
theorem direction_data (inp : ∀ ρ, 0 ≤ ρ → ∃ W, Inputs d v ρ W) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ x in inProbability (tiltedLaw d time) atTop,
      (∀ w ∈ closedBall 0 ρ, (nearby d (v x.1) w x.1 x.2).det ≠ 0) ∧
      (∀ w ∈ closedBall 0 ρ, ∀ w' ∈ closedBall 0 ρ, ‖(inverse d (v x.1) w x.1 x.2*(inverse d (v x.1) w' x.1 x.2)ᴴ).trace-
        (((‖inverse d (v x.1) 0 x.1 x.2‖^2 : ℝ) : ℂ)-conj (v x.1)*w-v x.1*conj w')‖ ≤ ε) ∧
      ∀ w : Fin 4 → ℂ, (∀ i, w i ∈ closedBall 0 ρ) → ‖(inverse d (v x.1) (w 0) x.1 x.2*(inverse d (v x.1) (w 1) x.1 x.2)ᴴ*
        inverse d (v x.1) (w 2) x.1 x.2*(inverse d (v x.1) (w 3) x.1 x.2)ᴴ).trace-(((d:ℝ)/(d-1) : ℝ) : ℂ)‖ ≤ ε := by
  obtain ⟨R, δ, hR, δ0, h⟩ := disk_data (c := (d:ℝ)/(d-1)) (div_nonneg d.2 (by linarith)) hρ hε
  have R0 := hρ.trans hR
  obtain ⟨W, iW⟩ := inp (R+2) (by positivity)
  have pw (a : ℝ) (ha : 0 < a) : ∀ᶠ x in inProbability (tiltedLaw d time) atTop, time x.1^(-a) ≤ δ :=
    tendsto_index.eventually (((tendsto_rpow_neg_atTop ha).comp time_large).eventually_le_const δ0)
  have zero : ∀ᶠ x in inProbability (tiltedLaw d time) atTop, Good d δ (v x.1) (v x.1) 0 x.1 x.2 :=
    eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
      ((good_uniform hd hv hv le_rfl δ0).mono fun n h => h 0 (mem_closedBall_self le_rfl))
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp time_large))
  filter_upwards [area_small hd hv R0 δ0, zero, trace_tight hd hv one_pos, mass_small hd hv R0 .one iW δ0,
    mass_small hd hv R0 .time iW δ0, pw (1/9) (by norm_num), pw (4/9) (by norm_num),
    tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually (time_large.eventually_ge_atTop (1/δ))] with ⟨n, A⟩ area z t m1 mT q1 q2 hn hT
  have T0 := time_pos n
  have T1 : 1 ≤ time n := le_max_left _ _
  have s : √(time n) ≤ time n := Real.sqrt_le_iff.2 ⟨T0.le, by nlinarith⟩
  have r := h n (nearby d (v n) 0 n A) (slopeOf n) (v n) (time n) (time n^(-(1/9):ℝ)) (except d δ R (v n) n A) (slope_ne hn) (hv n).le
    ((div_le_iff₀ δ0).1 hT) (Real.rpow_nonneg T0.le _) q1 ?_ (measurable_except _ _ _ _ _ _) area
    (by have := (abs_le.1 t).2; change ‖inverse d (v n) 0 n A‖^2 ≤ _; simp only at this; linarith)
    z.four (fun w hw hE => ?_) m1 mT
  · simp only [nearby_pencil] at r; exact r
  · refine (le_of_eq ?_).trans q2
    rw [← Real.rpow_mul_natCast T0.le, ← Real.rpow_natCast (time n) 4, ← Real.rpow_add T0]; norm_num
  · have : w ∈ regular d δ (v n) n A := by by_contra c; exact hE ⟨hw, c⟩
    rw [nearby_pencil]; exact this

end SparseEdge.Nearby
