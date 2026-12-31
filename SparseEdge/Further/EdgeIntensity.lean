module

public import SparseEdge.Further.EdgeMoment

@[expose] public section


/-! # The mean measure of the circular edge process and its random displacement -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped Real ENNReal NNReal
noncomputable section
namespace SparseEdge.Further
open Bulk Bulk.EdgePositive MicroLaw Eigen Assembly Limit
namespace Edge

lemma measurable_density : Measurable (fun z => (edgeDensity 1 z).toReal) :=
  measurable_of_tendsto_metrizable (f := fun m z => rho m (z+√m))
    (fun m => ((crho m).comp (continuous_id.add continuous_const)).measurable)
    (tendsto_pi_nhds.mpr profile)

lemma density_bound (z : ℂ) : (edgeDensity 1 z).toReal ≤ 1/π :=
  le_of_tendsto (profile z) (.of_forall fun _ => rho_le _ _)

lemma density_meas : Measurable (edgeDensity 1) := by
  unfold edgeDensity
  simpa only [edgeDensity,ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] using
    measurable_density.ennreal_ofReal

lemma smooth {f : ℂ → ℝ} (tf : Test f) (hf : ∀ z, 0 ≤ f z) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂Q.bind points =
      ∫⁻ z, ENNReal.ofReal (f z) ∂volume.withDensity (edgeDensity 1) := by
  have m := tf.smooth.continuous.measurable
  have y : Measurable (Y f) := by
    have e : Y f = fun x => (∫⁻ z, ENNReal.ofReal (f z) ∂points x).toReal :=
      funext fun _ => integral_eq_lintegral_of_nonneg_ae (.of_forall hf) m.aestronglyMeasurable
    rw [e]
    exact ((Measure.measurable_lintegral m.ennreal_ofReal).comp Limit.measurable_points).ennreal_toReal
  have h (x) : ∫⁻ z, ENNReal.ofReal (f z) ∂points x = ⨆ k, ENNReal.ofReal (cap k (Y f x)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact) (.of_forall hf)]
    have p : 0 ≤ Y f x := integral_nonneg hf
    change ENNReal.ofReal (Y f x) = ⨆ k : ℕ, ENNReal.ofReal (min (max (Y f x) 0) k)
    rw [max_eq_left p]
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨k,hk⟩ := exists_nat_ge (Y f x)
    exact le_iSup_of_le k (by rw [min_eq_left hk])
  have mono : Monotone (fun k x => ENNReal.ofReal (cap k (Y f x))) :=
    fun _ _ h _ => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have t := tendsto_atTop_iSup (show Monotone (fun k => ∫⁻ x, ENNReal.ofReal (cap k (Y f x)) ∂Q)
    from fun _ _ h => lintegral_mono (mono h))
  have c := (ENNReal.continuous_ofReal.tendsto _).comp (cap_limit tf hf)
  have e (k) : ENNReal.ofReal (∫ x, cap k (Y f x) ∂Q) = ∫⁻ x, ENNReal.ofReal (cap k (Y f x)) ∂Q :=
    ofReal_integral_eq_lintegral_ofReal ((cap k).integrable (μ := Q.map (Y f)) |>.comp_measurable y)
      (.of_forall fun _ => cap_pos _ _)
  simp only [Function.comp_def,e] at c
  rw [Measure.lintegral_bind Limit.measurable_points.aemeasurable m.ennreal_ofReal.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ density_meas m.ennreal_ofReal]
  simp only [h]
  rw [lintegral_iSup (f := fun k x => ENNReal.ofReal (cap k (Y f x))) (fun k => ((cap k).continuous.measurable.comp y).ennreal_ofReal) mono,
    tendsto_nhds_unique t c]
  have i : Integrable (fun z => f z * (edgeDensity 1 z).toReal) := by
    refine ((tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact).norm.mul_const (1/π)).mono'
      (m.mul measurable_density).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (density_bound z) (norm_nonneg _)
  unfold goal
  rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun z => mul_nonneg (hf z) ENNReal.toReal_nonneg)]
  exact lintegral_congr fun z => by
    rw [Pi.mul_apply,ENNReal.ofReal_mul (hf z),ENNReal.ofReal_toReal (by simp [edgeDensity]),mul_comm]

lemma bounded_open {U : Set ℂ} (hu : IsOpen U) (hb : Bornology.IsBounded U) :
    (volume.withDensity (edgeDensity 1)) U = Q.bind points U := by
  obtain ⟨h, sh, ch, rh⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  let g (k : ℕ) (z : ℂ) := Real.smoothTransition (k * h z)
  have zero (k : ℕ) (z : ℂ) (hz : z ∉ U) : g k z = 0 := by
    have e : h z = 0 := by rw [← Function.notMem_support, sh]; exact hz
    simp [g,e]
  have tg (k : ℕ) : Test (g k) :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul ch),
      HasCompactSupport.intro hb.isCompact_closure fun z hz => zero k z (fun h => hz (subset_closure h))⟩
  have e (μ : Measure ℂ) : μ U = ⨆ k, ∫⁻ z, ENNReal.ofReal (g k z) ∂μ := by
    rw [← lintegral_iSup (fun k => (tg k).smooth.continuous.measurable.ennreal_ofReal)
      (fun _ _ hk z => ENNReal.ofReal_le_ofReal (Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (rh ⟨z,rfl⟩).1))),
      ← setLIntegral_one,← lintegral_indicator hu.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ U
    · have pos : 0 < h z := (rh ⟨z,rfl⟩).1.lt_of_ne' (by rw [← Function.mem_support,sh]; exact hz)
      rw [indicator_of_mem hz]
      refine le_antisymm (le_iSup_of_le ⌈1/h z⌉₊ ?_) (iSup_le fun _ => by
        simpa using ENNReal.ofReal_le_ofReal (Real.smoothTransition.le_one _))
      unfold g
      rw [Real.smoothTransition.one_of_one_le ((div_le_iff₀ pos).mp (Nat.le_ceil (1/h z))),ENNReal.ofReal_one]
    · simp [fun k => zero k z hz,hz]
  rw [e,e]
  exact iSup_congr fun k => (smooth (tg k) (fun _ => Real.smoothTransition.nonneg _)).symm

theorem measure_eq : volume.withDensity (edgeDensity 1) = Q.bind points := by
  have e (U : Set ℂ) (hu : IsOpen U) : (volume.withDensity (edgeDensity 1)) U = Q.bind points U := by
    have mono : Monotone fun n : ℕ => ball (0:ℂ) n ∩ U :=
      fun _ _ h => inter_subset_inter (ball_subset_ball (Nat.cast_le.mpr h)) Subset.rfl
    have l (μ : Measure ℂ) : μ U = ⨆ n : ℕ, μ (ball 0 n ∩ U) := by
      rw [← mono.measure_iUnion,← iUnion_inter,iUnion_ball_nat,univ_inter]
    rw [l,l]
    exact iSup_congr fun _ => bounded_open (isOpen_ball.inter hu) (isBounded_ball.subset inter_subset_left)
  refine Measure.ext_of_generateFrom_of_iUnion {U | IsOpen U} (fun n => ball 0 n)
    BorelSpace.measurable_eq isPiSystem_isOpen (iUnion_ball_nat _) (fun n => show IsOpen (ball (0:ℂ) n) from isOpen_ball) (fun n => ?_) e
  rw [withDensity_apply _ measurableSet_ball]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (1/π)) ?_) ?_)
  · intro z
    simpa only [edgeDensity,ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] using
      ENNReal.ofReal_le_ofReal (density_bound z)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end Edge

theorem circular_intensity (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ z, f z ∂points x ∂Edge.Q = ∫⁻ z, edgeDensity 1 z * f z := by
  rw [← Measure.lintegral_bind Limit.measurable_points.aemeasurable hf.aemeasurable,
    ← Edge.measure_eq,lintegral_withDensity_eq_lintegral_mul _ Edge.density_meas hf]
  rfl

theorem circular_mean_profile {d : ℝ} (hd : 1 < d) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ x, ∫⁻ z, f (z+(p/(2*√(d/(d-1))) : ℝ)) ∂points x ∂Edge.Q
      ∂gaussianReal 0 (1/(d-1)).toNNReal = ∫⁻ z, edgeDensity (1+1/d) z * f z :=
  edge_density hd circular_intensity hf

end SparseEdge.Further
