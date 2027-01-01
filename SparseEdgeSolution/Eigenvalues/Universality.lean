module

public import SparseEdgeSolution.Eigenvalues.GraphLimit

@[expose] public section

/-!
# The mean density of the limits, and the failure of edge universality

The points of an ordered window have the same sums as the lists on disks, and these have the law of the edge
process of the library. So the mean densities of the library hold for the windows. Two edge laws with
different densities cannot be equal after a rescaling.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Bulk.JointEdge Limit Limit.WindowPencil MicroLaw Eigen Assembly
open Further (edgeDensity)
open scoped ComplexConjugate BoundedContinuousFunction NNReal ENNReal
set_option synthInstance.maxSize 1024

/-! ### The mean of a sum over the points -/

/-- Two measures on the plane are equal if they have the same integrals of smooth nonnegative functions. -/
lemma ext_test {μ ν : Measure ℂ} (fin : ∀ n : ℕ, μ (ball 0 n) ≠ ⊤)
    (h : ∀ g : ℂ → ℝ, Eigen.Test g → (∀ z, 0 ≤ g z) → ∫⁻ z, .ofReal (g z) ∂μ = ∫⁻ z, .ofReal (g z) ∂ν) : μ = ν := by
  have bounded {U : Set ℂ} (hu : IsOpen U) (hb : Bornology.IsBounded U) : μ U = ν U := by
    obtain ⟨h', sh, ch, rh⟩ := hu.exists_contDiff_support_eq (n := ⊤)
    let g (k : ℕ) (z : ℂ) := Real.smoothTransition (k * h' z)
    have zero (k : ℕ) (z : ℂ) (hz : z ∉ U) : g k z = 0 := by
      have e : h' z = 0 := by rw [← Function.notMem_support, sh]; exact hz
      simp [g, e]
    have tg (k : ℕ) : Eigen.Test (g k) :=
      ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul ch),
        HasCompactSupport.intro hb.isCompact_closure fun z hz => zero k z (fun h => hz (subset_closure h))⟩
    have e (μ : Measure ℂ) : μ U = ⨆ k, ∫⁻ z, ENNReal.ofReal (g k z) ∂μ := by
      rw [← lintegral_iSup (fun k => (tg k).smooth.continuous.measurable.ennreal_ofReal)
        (fun _ _ hk z => ENNReal.ofReal_le_ofReal (Real.smoothTransition.monotone
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (rh ⟨z, rfl⟩).1))),
        ← setLIntegral_one, ← lintegral_indicator hu.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ U
      · have pos : 0 < h' z := (rh ⟨z, rfl⟩).1.lt_of_ne' (by rw [← Function.mem_support, sh]; exact hz)
        rw [indicator_of_mem hz]
        refine le_antisymm (le_iSup_of_le ⌈1 / h' z⌉₊ ?_) (iSup_le fun _ => by
          simpa using ENNReal.ofReal_le_ofReal (Real.smoothTransition.le_one _))
        unfold g
        rw [Real.smoothTransition.one_of_one_le ((div_le_iff₀ pos).mp (Nat.le_ceil (1 / h' z))), ENNReal.ofReal_one]
      · simp [fun k => zero k z hz, hz]
    rw [e, e]
    exact iSup_congr fun k => h _ (tg k) fun _ => Real.smoothTransition.nonneg _
  have e (U : Set ℂ) (hu : IsOpen U) : μ U = ν U := by
    have mono : Monotone fun n : ℕ => ball (0 : ℂ) n ∩ U :=
      fun _ _ h => inter_subset_inter (ball_subset_ball (Nat.cast_le.mpr h)) Subset.rfl
    have l (μ : Measure ℂ) : μ U = ⨆ n : ℕ, μ (ball 0 n ∩ U) := by
      rw [← mono.measure_iUnion, ← iUnion_inter, iUnion_ball_nat, univ_inter]
    rw [l, l]
    exact iSup_congr fun _ => bounded (isOpen_ball.inter hu) (isBounded_ball.subset inter_subset_left)
  exact Measure.ext_of_generateFrom_of_iUnion {U | IsOpen U} (fun n => ball 0 n)
    BorelSpace.measurable_eq isPiSystem_isOpen (iUnion_ball_nat _) (fun n => show IsOpen (ball (0 : ℂ) n) from isOpen_ball) fin e

/-- The sum over a list has the law of the integral over the edge process. -/
lemma list_mean {f : ℂ → ℝ} (tf : Eigen.Test f) {R : ℕ} (supp : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) :
    ∫⁻ L, .ofReal (∑ i, f ((L R).2.1 i)) ∂(circularLaw disks : Measure Lists) =
      ∫⁻ x, .ofReal (∫ z, f z ∂points x) ∂Further.Edge.Q := by
  have cf := tf.smooth.continuous
  let T (_ : Fin 1) : EdgeCanonical.TestData := {
    R := disks.R R
    pos := disks.pos _
    clear := disks.clear _
    g := fun l y => Real.arctan (∑ i, f (y.1 i))
    cont := fun l => Real.continuous_arctan.comp (continuous_finsetSum _ fun i _ =>
      cf.comp ((continuous_apply i).comp continuous_fst))
    sym := fun l e u H => congrArg Real.arctan (Equiv.sum_comp e fun i => f (u i))
    bound := Real.pi / 2
    bd := fun l y => abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩ }
  have h := EdgeCanonical.converge T
  have e : (circularLaw disks).map (EdgeLists.observe T fun _ => R) = EdgeCanonical.limitLaw T :=
    EdgeLists.test_law disks.R disks.pos disks.clear T (fun _ => R) fun _ => rfl
  have h2 := (EdgeCanonical.zero_limit (fun _ : Fin 1 => f) fun _ => tf).continuous_comp
    (g := fun (y : Fin 1 → ℝ) j => Real.arctan (y j)) (by fun_prop)
  have ev : (fun m => (fun (y : Fin 1 → ℝ) j => Real.arctan (y j)) ∘ fun g (_ : Fin 1) =>
      statistic f (EdgeCanonical.window m g).roots) = EdgeCanonical.vector T := by
    funext m g j
    exact congrArg Real.arctan (sum_read_eq (R := disks.R R) (EdgeCanonical.window m g)
      fun z hz => (supp z hz).trans (disks.margin R).le).symm
  have h2' : TendstoInDistribution (EdgeCanonical.vector T) atTop
      ((fun (y : Fin 1 → ℝ) j => Real.arctan (y j)) ∘ fun x _ => ∫ z, f z ∂points x) EdgeCanonical.law Further.Edge.Q :=
    ev ▸ h2
  have eq := congrArg (fun μ : ProbabilityMeasure (Fin 1 → ℝ) => (μ : Measure (Fin 1 → ℝ)))
    (tendsto_nhds_unique h.tendsto h2'.tendsto)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at eq
  rw [← e, ProbabilityMeasure.toMeasure_map] at eq
  have mt : Measurable fun y : Fin 1 → ℝ => ENNReal.ofReal (Real.tan (y 0)) := by
    simp only [Real.tan_eq_sin_div_cos]; fun_prop
  have a := congrArg (fun μ => ∫⁻ y, ENNReal.ofReal (Real.tan (y 0)) ∂μ) eq
  rw [lintegral_map mt (EdgeLists.continuous_observe T _).measurable,
    lintegral_map' mt.aemeasurable h2'.aemeasurable_limit] at a
  simpa only [EdgeLists.observe, T, Function.comp_apply, Real.tan_arctan] using a

/-- The sum over the ordered points is the sum over a list. -/
lemma ordered_sum {κ : ℝ × ℂ} {w : Window} {x : ℕ → ListSpace} {y : ℕ → ℂ} (o : Ordered κ w x ⊤ y) {f : ℂ → ℝ}
    (h0 : ∀ z, 0 ≤ f z) {R : ℕ} (supp : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) :
    ∑' j, ENNReal.ofReal (f (y j)) = .ofReal (∑ p, f ((x R).2.1 p)) := by
  classical
  obtain ⟨e, be, pe⟩ := o.list R
  let S : Finset (Fin (x R).1) := {p | ‖(x R).2.1 p‖ ≤ R}
  have mS {p} : p ∈ S ↔ ‖(x R).2.1 p‖ ≤ R := by simp [S]
  rw [tsum_eq_sum (s := S.image e), Finset.sum_image fun p hp q hq h => be.injOn (mS.1 hp) (mS.1 hq) h,
    ENNReal.ofReal_sum_of_nonneg fun p _ => h0 _, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun p hp => by rw [(pe p (mS.1 hp)).1]
  · intro p _ hp
    rw [show f _ = 0 by by_contra c; exact hp (mS.2 (supp _ c)), ENNReal.ofReal_zero]
  · intro j hj
    rw [show f (y j) = 0 by
      by_contra c
      obtain ⟨p, hp, rfl⟩ := be.surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < ⊤ ∧ ‖y j‖ ≤ R} from ⟨WithTop.coe_lt_top j, supp _ c⟩)
      exact hj (Finset.mem_image_of_mem e (mS.2 hp)), ENNReal.ofReal_zero]

lemma measurable_sum {f : ℂ → ℝ≥0∞} (hf : Measurable f) : Measurable fun y : ℕ → ℂ => ∑' j, f (y j) := by
  simp only [ENNReal.tsum_eq_iSup_nat]
  exact .iSup fun n => Finset.measurable_fun_sum _ fun j _ => hf.comp (measurable_pi_apply j)

/-- **The mean of a sum over the points of an edge law.** -/
theorem edge_points (p : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑' j, f (x.1 j) ∂(edge p : Measure Window) =
      ∫⁻ x, ∫⁻ z, f (z + (p / 2 : ℝ)) ∂points x ∂Further.Edge.Q := by
  let b : ℂ := (p / 2 : ℝ)
  have mp (j : ℕ) : Measurable fun x : Window => x.1 j - b := by fun_prop
  let ν : Measure ℂ := Measure.sum fun j => (edge p : Measure Window).map fun x => x.1 j - b
  have sum {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ z, g z ∂ν = ∫⁻ x, ∑' j, g (x.1 j - b) ∂(edge p : Measure Window) := by
    rw [lintegral_sum_measure]
    refine Eq.trans ?_ (lintegral_tsum fun j => (hg.comp (mp j)).aemeasurable).symm
    exact tsum_congr fun j => lintegral_map hg (mp j)
  have key : volume.withDensity (edgeDensity 1) = ν := by
    refine ext_test (fun n => ?_) fun g tg g0 => ?_
    · rw [withDensity_apply _ measurableSet_ball]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (1 / Real.pi)) fun z => ?_) ?_)
      · simpa only [edgeDensity, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] using
          ENNReal.ofReal_le_ofReal (Further.Edge.density_bound z)
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    · have mg := tg.smooth.continuous.measurable.ennreal_ofReal
      obtain ⟨r, hr⟩ := tg.compact.isCompact.isBounded.exists_norm_le
      obtain ⟨R, hR⟩ := exists_nat_ge r
      have supp (z) (hz : g z ≠ 0) : ‖z‖ ≤ R := (hr z (subset_tsupport g hz)).trans hR
      rw [sum mg, ← Further.Edge.smooth tg g0, Measure.lintegral_bind Limit.measurable_points.aemeasurable mg.aemeasurable]
      have a (x : Configuration) : ∫⁻ z, ENNReal.ofReal (g z) ∂points x = .ofReal (∫ z, g z ∂points x) :=
        (ofReal_integral_eq_lintegral_ofReal
          (tg.smooth.continuous.integrable_of_hasCompactSupport tg.compact) (.of_forall g0)).symm
      simp only [a]
      have m : Measurable fun x : Window => ∑' j, ENNReal.ofReal (g (x.1 j - b)) :=
        (measurable_sum (f := fun z => ENNReal.ofReal (g (z - b))) (mg.comp (by fun_prop))).comp measurable_fst
      rw [← list_mean tg supp, edge, ProbabilityMeasure.toMeasure_map, lintegral_map m (measurable_order_fixed _)]
      refine lintegral_congr_ae ?_
      filter_upwards [order_ae (κ := (1, b)) one_pos] with L h
      obtain ⟨y, o, -⟩ := h.1.ordered
      rw [← ordered_sum o g0 supp]
      refine tsum_congr fun j => ?_
      have := o.point j (WithTop.coe_lt_top j)
      change _ = ENNReal.ofReal (g ((order (1, b) L).1 j - b))
      rw [this]; simp
  have ms : Measurable fun z : ℂ => f (z + b) := hf.comp (by fun_prop)
  refine Eq.trans ?_ (Eq.trans (sum ms).symm ?_)
  · simp only [sub_add_cancel]
  · rw [← key, Further.Edge.measure_eq, Measure.lintegral_bind Limit.measurable_points.aemeasurable ms.aemeasurable]

/-- The density of an edge law. -/
theorem edge_points_density (p : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑' j, f (x.1 j) ∂(edge p : Measure Window) = ∫⁻ z, edgeDensity 1 (z - (p / 2 : ℝ)) * f z := by
  rw [edge_points p hf, Further.circular_intensity (fun z => f (z + (p / 2 : ℝ))) (hf.comp (by fun_prop)),
    ← lintegral_sub_right_eq_self (fun ξ => edgeDensity 1 ξ * _) ((p / 2 : ℝ) : ℂ)]
  simp only [sub_add_cancel]

/-- **The density of the limit of the graph.** -/
theorem graph_points_density {d : ℝ≥0} (hd : 1 < (d : ℝ)) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, ∫⁻ x, ∑' j, f (x.1 j) ∂(edge (g.1 / √(edgeConst d)) : Measure Window) ∂gaussianPair d =
      ∫⁻ z, edgeDensity (1 + 1 / d) z * f z := by
  rw [← Further.circular_mean_profile hd hf, ← MicroLaw.Closing.gaussPair_fst hd, gaussianPair_eq hd]
  have e (p : ℝ) : ∫⁻ x, ∑' j, f (x.1 j) ∂(edge (p / √(edgeConst d)) : Measure Window) =
      ∫⁻ z, edgeDensity 1 z * f (z + (p / (2 * √((d : ℝ) / (d - 1))) : ℝ)) := by
    rw [edge_points _ hf, Further.circular_intensity (fun z => f (z + (p / √(edgeConst d) / 2 : ℝ))) (hf.comp (by fun_prop))]
    rw [edgeConst, div_div, mul_comm (√_) 2]
  have e' (p : ℝ) : ∫⁻ x, ∫⁻ z, f (z + (p / (2 * √((d : ℝ) / (d - 1))) : ℝ)) ∂points x ∂Further.Edge.Q =
      ∫⁻ z, edgeDensity 1 z * f (z + (p / (2 * √((d : ℝ) / (d - 1))) : ℝ)) :=
    Further.circular_intensity _ (hf.comp (by fun_prop))
  simp only [e, e']
  refine (lintegral_map (f := fun p : ℝ => ∫⁻ z, edgeDensity 1 z * f (z + (p / (2 * √((d : ℝ) / (d - 1))) : ℝ)))
    ?_ measurable_fst).symm
  exact Measurable.lintegral_prod_right'
    (f := fun x : ℝ × ℂ => edgeDensity 1 x.2 * f (x.2 + (x.1 / (2 * √((d : ℝ) / (d - 1))) : ℝ)))
    ((Further.Edge.density_meas.comp measurable_snd).mul (hf.comp (by fun_prop)))

/-! ### Different densities -/

lemma density_tail {s : ℝ} (hs : 0 < s) (ξ : ℂ) : edgeDensity s ξ =
    .ofReal (1 / Real.pi) * gaussianReal 0 (s / 4).toNNReal (Ioi ξ.re) := by
  have : √(2 * (s / 4)) = √s / √2 := by rw [← Real.sqrt_div' _ zero_le_two]; congr 1; ring
  rw [Further.gaussian_tail (Real.toNNReal_pos.2 (by positivity)), ← ENNReal.ofReal_mul (by positivity),
    Real.coe_toNNReal _ (by positivity), this, edgeDensity]
  congr 1; rw [div_div_eq_mul_div]; ring_nf

lemma continuous_density (s : ℝ) : Continuous (edgeDensity s) := by
  have i : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by simpa using integrable_exp_neg_mul_sq one_pos
  have c : Continuous Further.erfc := by
    have e : Further.erfc = fun x => 2 / √Real.pi * ((∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) -
        ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) := by
      funext x
      rw [Further.erfc, ← intervalIntegral.integral_Ioi_sub_Ioi' i.integrableOn i.integrableOn, sub_sub_cancel]
    rw [e]
    exact continuous_const.mul (continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b => i.intervalIntegrable) 0))
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul (c.comp (by fun_prop)))

/-- Two laws on the line with proportional tails are equal. -/
lemma tails_eq {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (h : ∀ x, k * P (Ioi x) = Q (Ioi x)) : k = 1 ∧ P = Q := by
  have t (μ : Measure ℝ) [IsProbabilityMeasure μ] : Tendsto (fun n : ℕ => μ (Ioi (-(n : ℝ)))) atTop (𝓝 1) := by
    have m : Monotone fun n : ℕ => Ioi (-(n : ℝ)) :=
      fun a b h => Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.2 h))
    have u : ⋃ n : ℕ, Ioi (-(n : ℝ)) = univ := eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact mem_iUnion.2 ⟨n, by simp only [mem_Ioi]; linarith⟩
    simpa [u, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) m
  have k1 : k = 1 := by
    have a := ENNReal.Tendsto.const_mul (a := k) (t P) (.inr hk)
    simp only [h, mul_one] at a
    exact tendsto_nhds_unique a (t Q)
  refine ⟨k1, Measure.ext_of_Iic _ _ fun x => ?_⟩
  simp only [k1, one_mul] at h
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h]

/-- A rescaling and a displacement do not change the width of the profile at the edge. -/
lemma density_ne {s a b : ℝ} (hs : 1 < s) (ha : 0 < a) (h : ∀ f : ℂ → ℝ≥0∞, Measurable f →
    ∫⁻ z, edgeDensity s z * f (a * z) = ∫⁻ z, edgeDensity 1 (z - b) * f z) : False := by
  have s0 : 0 < s := by linarith
  let k : ℝ≥0∞ := .ofReal |(a ^ 2)⁻¹|
  have c1 : Continuous fun z : ℂ => k * edgeDensity s ((a : ℂ)⁻¹ * z) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp ((continuous_density s).comp (by fun_prop))
  have c2 : Continuous fun z : ℂ => edgeDensity 1 (z - b) := (continuous_density 1).comp (by fun_prop)
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have scale {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ z, edgeDensity s z * f (a * z) = ∫⁻ z, k * edgeDensity s ((a : ℂ)⁻¹ * z) * f z := by
    have m : Measurable fun z : ℂ => edgeDensity s ((a : ℂ)⁻¹ * z) * f z :=
      ((continuous_density s).measurable.comp (by fun_prop)).mul hf
    have v := Measure.map_addHaar_smul (volume : Measure ℂ) ha.ne'
    rw [Complex.finrank_real_complex] at v
    have := lintegral_map (μ := volume) m (show Measurable fun z : ℂ => a • z by fun_prop)
    rw [v, lintegral_smul_measure] at this
    simp only [Complex.real_smul, inv_mul_cancel_left₀ a0] at this
    rw [← this, smul_eq_mul, ← lintegral_const_mul _ m]
    simp only [k, mul_assoc]
  have ae : (fun z : ℂ => k * edgeDensity s ((a : ℂ)⁻¹ * z)) =ᵐ[volume] fun z => edgeDensity 1 (z - b) := by
    refine (withDensity_eq_iff_of_sigmaFinite c1.measurable.aemeasurable c2.measurable.aemeasurable).1 ?_
    ext S hS
    have e := (scale (measurable_one.indicator hS)).symm.trans (h _ (measurable_one.indicator hS))
    rw [withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_indicator hS]
    refine Eq.trans (lintegral_congr fun z => ?_) (e.trans (lintegral_congr fun z => ?_)) <;>
      by_cases hz : z ∈ S <;> simp [hz]
  have eq := (Continuous.ae_eq_iff_eq volume c1 c2).1 ae
  let P : Measure ℝ := (gaussianReal 0 (s / 4).toNNReal).map (a * ·)
  let Q : Measure ℝ := (gaussianReal 0 (1 / 4 : ℝ).toNNReal).map (· + b)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have t := tails_eq (P := P) (Q := Q) (k := k) ENNReal.ofReal_ne_top fun x => by
    have e := congrFun eq (x : ℂ)
    simp only [density_tail s0, density_tail one_pos] at e
    rw [mul_left_comm] at e
    have e := (ENNReal.mul_right_inj (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 e
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    convert e using 3
    · ext y
      simp only [mem_preimage, mem_Ioi, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [inv_mul_lt_iff₀ ha]
    · ext y; simp [sub_lt_iff_lt_add]
  have a1 : a = 1 := by
    have := (ENNReal.ofReal_eq_one).1 t.1
    rw [abs_of_nonneg (by positivity), inv_eq_one, pow_eq_one_iff_of_nonneg ha.le two_ne_zero] at this
    exact this
  have v := congrArg (fun μ : Measure ℝ => Var[id; μ]) t.2
  simp only [P, Q, gaussianReal_map_const_mul, gaussianReal_map_add_const, variance_id_gaussianReal] at v
  subst a1
  have : (s / 4 : ℝ) = 1 / 4 := by
    have := v
    simp only [one_pow, NNReal.coe_mul, NNReal.coe_mk, one_mul] at this
    rwa [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at this
  linarith

/-! ### The theorem -/

/-- The points of a rescaled window. -/
lemma window_scale {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a s b b' : ℝ) (u w : ℂ) :
    (window M (a * s) b' u w).1 = fun j => (a : ℂ) * (window M s b u w).1 j := by
  funext j
  simp only [window]
  split_ifs
  · push_cast; ring
  · simp

/-- The points of the limit of the graph, multiplied by `a`. -/
def mixture (d : ℝ≥0) (a : ℝ) (q : (ℝ × ℝ) × Lists) (j : ℕ) : ℂ :=
  a * (order (1, ((q.1.1 / √(edgeConst d) / 2 : ℝ) : ℂ)) q.2).1 j

lemma measurable_mixture (d : ℝ≥0) (a : ℝ) : Measurable (mixture d a) := by
  have mκ : Measurable fun q : (ℝ × ℝ) × Lists => (((1, ((q.1.1 / √(edgeConst d) / 2 : ℝ) : ℂ)) : ℝ × ℂ), q.2) := by fun_prop
  have mo := measurable_order.comp mκ
  exact measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp (measurable_fst.comp mo)).const_mul _

/-- The rescaled points of the graph converge in law. -/
lemma mixture_limit {d : ℝ≥0} (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) (nonreal : z.im ≠ 0) (a : ℝ) (b : ℕ → ℝ)
    (F : (ℕ → ℂ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (window (scaled d A) (a * √(n / edgeConst d)) (b n) z z).1 ∂graphLaw d n) atTop
      (𝓝 (∫ q, F (mixture d a q) ∂(gaussianPair d).prod (circularLaw disks : Measure Lists))) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have : IsProbabilityMeasure (gaussianPair d) := by rw [gaussianPair_eq hd']; infer_instance
  have cs : Continuous fun (x : Window) j => (a : ℂ) * x.1 j := by fun_prop
  let G : ((ℝ × ℝ) × (Unit → Window)) →ᵇ ℝ := F.compContinuous
    ⟨fun x => fun j => (a : ℂ) * (x.2 ()).1 j, cs.comp ((continuous_apply ()).comp continuous_snd)⟩
  have t := deterministic_shift (Γ := Unit) (v := fun _ => z) (z := fun _ _ => z) (Δ := fun _ => 0) hd
    (fun p => isEdgeLaw_edge p) ⟨fun _ => hz, fun _ _ h => absurd (Subsingleton.elim _ _) h,
      fun _ => tendsto_const_nhds, fun _ h => absurd h nonreal⟩ (fun _ => nonreal) (fun _ => by simp [hz]) G
  refine (t.congr fun n => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · refine integral_congr_ae (.of_forall fun A => congrArg F ?_)
    exact (window_scale _ a _ _ (b n) z z).symm
  · have mF : Measurable fun q => F (mixture d a q) := F.continuous.measurable.comp (measurable_mixture d a)
    have int : Integrable (fun q => F (mixture d a q)) ((gaussianPair d).prod (circularLaw disks : Measure Lists)) :=
      Integrable.of_bound mF.aestronglyMeasurable ‖F‖ (.of_forall fun x => F.norm_coe_le_norm _)
    refine Eq.trans ?_ (integral_prod _ int).symm
    refine integral_congr_ae (.of_forall fun g => ?_)
    have cG : Continuous fun x : Window => F fun j => (a : ℂ) * x.1 j := F.continuous.comp cs
    refine Eq.trans (integral_comp_eval (μ := fun _ : Unit => (edge ((g.1 - 0) / √(edgeConst d)) : Measure Window)) (i := ())
      cG.aestronglyMeasurable) ?_
    rw [sub_zero, edge, ProbabilityMeasure.toMeasure_map]
    exact integral_map (measurable_order_fixed _).aemeasurable cG.aestronglyMeasurable

/-- The mean of a sum over these points. -/
lemma mixture_density {d : ℝ≥0} (hd : 1 < (d : ℝ)) (a : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, ∑' j, f (mixture d a q j) ∂(gaussianPair d).prod (circularLaw disks : Measure Lists) =
      ∫⁻ z, edgeDensity (1 + 1 / d) z * f (a * z) := by
  have : IsProbabilityMeasure (gaussianPair d) := by rw [gaussianPair_eq hd]; infer_instance
  have m : Measurable fun q => ∑' j, f (mixture d a q j) :=
    (measurable_sum hf).comp (measurable_mixture d a)
  rw [← graph_points_density hd (f := fun z => f (a * z)) (hf.comp (by fun_prop))]
  rw [lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun g => ?_
  rw [edge, ProbabilityMeasure.toMeasure_map]
  have m' : Measurable fun x : Window => ∑' j, f (a * x.1 j) :=
    (measurable_sum (f := fun z => f (a * z)) (hf.comp (by fun_prop))).comp measurable_fst
  rw [lintegral_map m' (measurable_order_fixed _)]
  rfl

/-- **Edge universality fails for the eigenvalues.** -/
theorem universality_fails {d : ℝ≥0} (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) (nonreal : z.im ≠ 0) {a : ℝ} (ha : 0 < a)
    {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) (b : ℕ → ℝ) :
    ¬ ∀ F : (ℕ → ℂ) →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ A, F (window (scaled d A) (a * √(n / edgeConst d)) (b n) z z).1 ∂graphLaw d n)
      atTop (𝓝 (∫ x, F x.1 ∂(μ : Measure Window))) := by
  intro conv
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have : IsProbabilityMeasure (gaussianPair d) := by rw [gaussianPair_eq hd']; infer_instance
  have mY := measurable_mixture d a
  let ρ := (gaussianPair d).prod (circularLaw disks : Measure Lists)
  have : IsProbabilityMeasure (ρ.map (mixture d a)) := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μ : Measure Window).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have same : ρ.map (mixture d a) = (μ : Measure Window).map Prod.fst := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_map mY.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable F.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (mixture_limit hd hz nonreal a b F) (conv F)
  have d1 : (0 : ℝ) < 1 / d := one_div_pos.2 (by linarith)
  refine density_ne (s := 1 + 1 / d) (a := a) (b := p / 2) (by linarith) ha fun f hf => ?_
  have mf : Measurable fun y : ℕ → ℂ => ∑' j, f (y j) := measurable_sum hf
  have e := congrArg (fun ν => ∫⁻ y, ∑' j, f (y j) ∂ν) same
  rw [lintegral_map mf mY, lintegral_map mf measurable_fst, h.eq, edge_points_density p hf, mixture_density hd' a hf] at e
  exact e

end SparseEdge.EigenvalueLimits
