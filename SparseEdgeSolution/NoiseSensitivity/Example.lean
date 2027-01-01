module

public import SparseEdgeSolution.NoiseSensitivity.ConditionalMeans
public import SparseEdge.Further.EdgeIntensity

@[expose] public section


/-! # A local statistic which the known graph determines in part

At a nonreal direction a smoothed number of points near the origin is not constant. The mean number of points in a small
disk is positive and less than one, so the disk contains points with a probability in (0,1). -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw SparseEdge.Limit SparseEdge.Eigen
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

/-! ### The number of points in a small disk -/

/-- A smoothed number of points has the same law in the joint limit and in the edge process. -/
lemma joint_statistic {N : Noise} (kind : N = complexNoise ∨ N = realNoise) (D : Disks) {f : ℂ → ℝ} (tf : Test f) :
    (joint kind D : Measure Stored).map (fun x => ∫ z, f z ∂points x.2.1) =
      (edgeLaw N : Measure Configuration).map fun x => ∫ z, f z ∂points x := by
  obtain ⟨s, hs, t, _⟩ := (extract kind D).choose_spec
  have c : Continuous fun x : Stored => ∫ z, f z ∂points x.2.1 := by
    simpa [View.read, shift] using View.continuous 0 0 (.zero f tf true)
  have x := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t c
  have T := (edge_process kind (k := 1) (f := fun _ => f) fun _ => tf).continuous_comp (g := fun y => y 0) (by fun_prop)
  have h := T.tendsto.comp hs.tendsto_atTop
  have e := tendsto_nhds_unique x (h.congr fun n => Subtype.ext ?_)
  · exact congrArg Subtype.val e
  · change (std (Fin (s n) × Fin (s n) × Fin N.c)).map (fun g => statistic f (ginibrePoints N g)) =
      ((std (Fin (s n) × Fin (s n) × Fin N.c)).map (sample N D (s n))).map fun x => ∫ z, f z ∂points x.2.1
    rw [Measure.map_map c.measurable (sample_meas _ _ _)]
    have m : Measurable fun g : Bulk.EdgeMixed.space N (s n) => statistic f (ginibrePoints N g) := measurable_ginibre N tf
    conv_lhs => rw [← (std_neg _).map_eq]
    rw [Measure.map_map m measurable_neg]
    congr 1
    funext g
    exact (integral_store tf.smooth.continuous tf.compact _).symm

lemma density_pos (z : ℂ) : 0 < Further.edgeDensity 1 z := by
  have i (x : ℝ) : 0 < ∫ t in Ioi x, Real.exp (-t ^ 2) := by
    have : NeZero (volume.restrict (Ioi x)) := ⟨by simp [Measure.restrict_eq_zero]⟩
    refine integral_exp_pos (f := fun t => -t ^ 2) (Integrable.integrableOn ?_)
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  rw [Further.edgeDensity, ENNReal.ofReal_pos, Further.erfc]
  have := i (√2 * z.re / √1)
  positivity

lemma density_le (z : ℂ) : Further.edgeDensity 1 z ≤ ENNReal.ofReal (1 / Real.pi) := by
  rw [← ENNReal.ofReal_toReal (show Further.edgeDensity 1 z ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact ENNReal.ofReal_le_ofReal (Further.Edge.density_bound z)

/-- The mean number of points in a disk. -/
lemma mean_ball (a : ℂ) (ρ : ℝ) : ∫⁻ x, points x (ball a ρ) ∂(edgeLaw complexNoise : Measure Configuration) =
    ∫⁻ z in ball a ρ, Further.edgeDensity 1 z := by
  have := Further.circular_intensity ((ball a ρ).indicator 1) ((_root_.measurable_one).indicator measurableSet_ball)
  simp only [lintegral_indicator_one measurableSet_ball] at this
  rw [← lintegral_indicator measurableSet_ball]
  refine this.trans (lintegral_congr fun z => ?_)
  by_cases h : z ∈ ball a ρ <;> simp [h]

lemma points_ge {x : Configuration} {B : Set ℂ} (hB : MeasurableSet B) (h : points x B ≠ 0) : 1 ≤ points x B := by
  rw [points_apply x hB] at h ⊢
  obtain ⟨n, hn⟩ := not_forall.1 (mt tsum_eq_zero_iff.2 h)
  obtain ⟨j, hj, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine le_trans ?_ (le_tsum _ n)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hj)
  by_cases c : ((x n).2 j : ℂ) ∈ B
  · simp [c]
  · simp [c] at ne

/-- A bump function at the origin. -/
def bump : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma bump_test (t : ℂ) : Test fun z => bump (z + t) :=
  ⟨bump.contDiff.comp (contDiff_id.add contDiff_const), bump.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t)⟩

/-- The smoothed number of points, at most one. -/
def few (u : Window) : ℝ := min 1 (∫ z, bump z ∂u.1.1)

/-- It is not constant. -/
theorem few_not_constant (D : Disks) (t : ℂ) (c : ℝ) :
    ¬ ∀ᵐ x ∂(joint Field.complex.kind D : Measure Stored), min 1 (∫ z, bump (z + t) ∂points x.2.1) = c := by
  intro h
  have tf := bump_test t
  have cont : Continuous fun x : Stored => ∫ z, bump (z + t) ∂points x.2.1 := by
    simpa [View.read, shift] using View.continuous 0 0 (.zero _ tf true)
  have cl : MeasurableSet {y : ℝ | min 1 y = c} := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h := (ae_map_iff cont.measurable.aemeasurable cl).2 h
  rw [joint_statistic Field.complex.kind D tf] at h
  have h : ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration), min 1 (∫ z, bump (z + t) ∂points x) = c := ae_of_ae_map
    (((edge_process Field.complex.kind (k := 1) (f := fun _ => _) fun _ => tf).aemeasurable_limit).eval 0) h
  have fin (x : Configuration) : IsLocallyFiniteMeasure (points x) := by have := points_finite x; infer_instance
  have int (x : Configuration) : Integrable (fun z => bump (z + t)) (points x) :=
    tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact
  have zero (x : Configuration) (h0 : ∫ z, bump (z + t) ∂points x = 0) : points x (ball (-t) (1 / 4)) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun z => bump.nonneg) (int x)).1 h0
    refine measure_mono_null (fun z hz => ?_) this
    have : z + t ∈ closedBall (0 : ℂ) bump.rIn := by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
      exact mem_closedBall_zero_iff.2 hz.le
    change ¬ bump (z + t) = 0
    rw [bump.one_of_mem_closedBall this]; exact one_ne_zero
  by_cases hc : c = 0
  · have a : ∫⁻ x, points x (ball (-t) (1 / 4)) ∂(edgeLaw complexNoise : Measure Configuration) = 0 := by
      rw [lintegral_eq_zero_of_ae_eq_zero]
      filter_upwards [h] with x hx
      refine zero x ?_
      rw [hc] at hx
      rcases min_choice 1 (∫ z, bump (z + t) ∂points x) with e | e <;> rw [e] at hx
      · exact (one_ne_zero hx).elim
      · exact hx
    rw [mean_ball, lintegral_eq_zero_iff Further.Edge.density_meas] at a
    have := (ae_iff.1 a)
    simp only [Pi.zero_apply, (density_pos _).ne', not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at this
    exact (measure_ball_pos volume (-t) (by norm_num : (0 : ℝ) < 1 / 4)).ne' this
  · have a : ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration), 1 ≤ points x (ball (-t) (1 / 2)) := by
      filter_upwards [h] with x hx
      refine points_ge measurableSet_ball fun k => hc ?_
      rw [← hx, integral_eq_zero_of_ae]
      · simp
      · refine measure_mono_null (fun z hz => ?_) k
        have : z + t ∈ Function.support bump := hz
        rw [bump.support_eq, mem_ball_zero_iff] at this
        rwa [mem_ball, dist_eq_norm, sub_neg_eq_add]
    have b := lintegral_mono_ae a
    rw [lintegral_one, measure_univ, mean_ball] at b
    have c := b.trans (lintegral_mono (μ := volume.restrict (ball (-t) (1 / 2))) density_le)
    rw [lintegral_const, Measure.restrict_apply_univ, Complex.volume_ball] at c
    refine c.not_gt ?_
    have e : ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (1 / 2) ^ 2 * NNReal.pi) = ENNReal.ofReal (1 / 4) := by
      have : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
      rw [this, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      norm_num
    rw [e, ENNReal.ofReal_lt_one]
    norm_num

/-! ### The statistic -/

variable {𝓔 : Family}
variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ}

lemma few_continuous : Continuous few := by
  have := (continuous_window ⟨⟨bump, bump.continuous⟩, bump.hasCompactSupport⟩ 0).fst
  exact continuous_const.min this

lemma few_nonneg (u : Window) : 0 ≤ few u := le_min zero_le_one (integral_nonneg fun _ => bump.nonneg)

lemma few_statistic (C : Circle) (s : Γ) : IsLocalStatistic 𝓔 d v C fun w => few (w s) where
  measurable := (few_continuous.comp (continuous_apply s)).measurable
  bounded := ⟨1, fun w => by rw [abs_of_nonneg (few_nonneg _)]; exact min_le_left _ _⟩
  continuous := .of_forall fun _ => (few_continuous.comp (continuous_apply s)).continuousWithinAt

/-- The translation of the limiting windows. -/
def offset (d : ℝ≥0) (C : Circle) (p : ℝ) : ℂ :=
  match C with
  | .effective => 0
  | .unit => ((p / (2 * √((d : ℝ) / (d - 1))) : ℝ) : ℂ)

omit [Fintype Γ] in
lemma few_limit (C : Circle) {k : ℕ} (x : ℝ × (Γ → Fin k → Window)) (i : Fin k) (s : Γ) :
    few (limitWindows d C x i s) = min 1 (∫ z, bump (z + offset d C x.1) ∂(x.2 s i).1.1) := by
  cases C with
  | effective => simp [few, limitWindows, offset]
  | unit => rw [few, limitWindows]; exact congrArg (min 1) (move_fst _ _ _)

theorem exists_covariance_pos (C : Circle) (h𝓔 : IsCriticalFamily 𝓔)
    (nonreal : ∃ s, (v s).im ≠ 0) : ∃ Y, IsLocalStatistic 𝓔 d v C Y ∧ 0 < covariance 𝓔 d v C Y 0 := by
  obtain ⟨s, hs⟩ := nonreal
  obtain ⟨D⟩ := disks_exist
  have K : fieldAt (v s) = .complex := ite_eq_right hs
  have O := few_statistic (𝓔 := 𝓔) (d := d) (v := v) C s
  refine ⟨_, O, ?_⟩
  let Y (w : Γ → Window) : ℝ := few (w s)
  let Q := limitMean 𝓔 d v C Y
  have mY : Measurable Y := O.measurable
  have y1 (w) : |Y w| ≤ 1 := by rw [abs_of_nonneg (few_nonneg _)]; exact min_le_left _ _
  have prob (k : ℕ) : IsProbabilityMeasure (limitLaw 𝓔 d v k 0) := by unfold limitLaw; infer_instance
  have q1 (p) : |Q p| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := limitLaw 𝓔 d v 1 0) (C := 1)
      (f := fun x => Y (limitWindows d C (p, x.2) 0)) (.of_forall fun x => y1 _)
    rw [probReal_univ, mul_one] at this
    exact this
  have mQ : Measurable Q := by
    have m : Measurable fun x : ℝ × ℝ × (Γ → Fin 1 → Window) => Y (limitWindows d C (x.1, x.2.2) 0) :=
      (measurable_one d C mY 0).comp (measurable_fst.prodMk measurable_snd.snd)
    exact (m.stronglyMeasurable.integral_prod_right (ν := limitLaw 𝓔 d v 1 0)).measurable
  let κ (s : Γ) : ProbabilityMeasure (Fin 2 → Window) := 𝓔 2 (fieldAt (v s)) (0 / ENNReal.ofReal √((d : ℝ) / (d - 1)))
  have law : limitLaw 𝓔 d v 2 0 = (gaussianReal 0 (1 / (d - 1))).prod (.pi fun s => (κ s : Measure (Fin 2 → Window))) := rfl
  have eval (P : (Fin 2 → Window) → Prop) (hP : ∀ᵐ w ∂(κ s : Measure (Fin 2 → Window)), P w) :
      ∀ᵐ x ∂limitLaw 𝓔 d v 2 0, P (x.2 s) := by
    rw [law]
    exact Measure.quasiMeasurePreserving_snd.ae ((measurePreserving_eval _ s).quasiMeasurePreserving.ae hP)
  have κs : (κ s : Measure (Fin 2 → Window)) = critLaw .complex D (Fin 2) 0 := by
    simp only [κ, ENNReal.zero_div, K, family_eq h𝓔 D]
  have same : ∀ᵐ x ∂limitLaw 𝓔 d v 2 0, x.2 s 0 = x.2 s 1 :=
    eval (fun w => w 0 = w 1) (by rw [κs]; exact (critLaw_zero _ D _).mono fun w h => h 0 1)
  by_contra c
  let G (x : ℝ × (Γ → Fin 2 → Window)) : ℝ := (Y (limitWindows d C x 0) - Q x.1) ^ 2
  have mG : Measurable G := ((measurable_one d C mY 0).sub (mQ.comp measurable_fst)).pow_const 2
  have eG : covariance 𝓔 d v C Y 0 = ∫ x, G x ∂limitLaw 𝓔 d v 2 0 := by
    refine integral_congr_ae (same.mono fun x hx => ?_)
    have : Y (limitWindows d C x 1) = Y (limitWindows d C x 0) := by
      simp only [Y, few_limit, hx]
    change ∏ i, (Y (limitWindows d C x i) - Q x.1) = _
    rw [Fin.prod_univ_two, this, ← sq]
  have iG : Integrable G (limitLaw 𝓔 d v 2 0) := by
    refine .of_bound mG.aestronglyMeasurable 4 (.of_forall fun x => ?_)
    have a := abs_le.1 (y1 (limitWindows d C x 0))
    have b := abs_le.1 (q1 x.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) iG).1
    (le_antisymm (eG ▸ not_lt.1 c) (integral_nonneg fun x => sq_nonneg _))
  rw [law] at z
  obtain ⟨p, hp⟩ := (Measure.ae_ae_of_ae_prod z).exists
  have hp : ∀ᵐ y ∂(Measure.pi fun s => (κ s : Measure (Fin 2 → Window))),
      min 1 (∫ z, bump (z + offset d C p) ∂(y s 0).1.1) = Q p := hp.mono fun y hy => by
    rw [← few_limit C (p, y) 0 s]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)
  have me : Measurable fun y : Γ → Fin 2 → Window => y s 0 := (measurable_pi_apply 0).comp (measurable_pi_apply s)
  have marg : (Measure.pi fun s => (κ s : Measure (Fin 2 → Window))).map (fun y => y s 0) = single .complex D := by
    have e := (measurePreserving_eval (fun s => (κ s : Measure (Fin 2 → Window))) s).map_eq
    rw [← critLaw_marginal .complex D (Fin 2) 0 0, ← κs, ← e,
      Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply s)]
    rfl
  let T : C_c(ℂ, ℝ) := ⟨⟨fun z => bump (z + offset d C p), (bump_test _).smooth.continuous⟩, (bump_test _).compact⟩
  have cT : Continuous fun u : Window => min 1 (∫ z, bump (z + offset d C p) ∂u.1.1) :=
    continuous_const.min (continuous_window T 0).fst
  have cl : MeasurableSet {u : Window | min 1 (∫ z, bump (z + offset d C p) ∂u.1.1) = Q p} :=
    (isClosed_eq cT continuous_const).measurableSet
  have h := (ae_map_iff me.aemeasurable cl).2 hp
  rw [marg, single] at h
  refine few_not_constant D (offset d C p) (Q p) ?_
  filter_upwards [ae_of_ae_map (toWindow_measurable _ measurable_id (joint_good _ D)) h, joint_good .complex D] with x hx g
  have hx : min 1 (∫ z, bump (z + offset d C p) ∂(toWindow .complex x).1.1) = Q p := hx
  rwa [toWindow_fst g] at hx

end SparseEdge.NoiseSensitivity
