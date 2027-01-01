module

public import SparseEdgeSolution.Eigenvalues.EdgeLaw

@[expose] public section

/-!
# The edge process as a random measure

The library has the edge process as a law on a space of configurations. Here it becomes the law of a random
measure. Its values on bounded sets are integers: this is a property of countably many sets, and so it passes
to the image law.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Limit Eigen Assembly MicroLaw
open scoped ComplexConjugate Matrix BoundedContinuousFunction ENNReal ContDiff

/-! ### Integer values -/

/-- Rectangles with rational corners. -/
def corner (q : ℚ × ℚ) : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Iio (q.1 : ℝ) ×ˢ Iio (q.2 : ℝ))

lemma corner_generates : (inferInstance : MeasurableSpace ℂ) = .generateFrom (range corner) := by
  have e : range corner = (fun s => Complex.measurableEquivRealProd ⁻¹' s) ''
      image2 (· ×ˢ ·) (⋃ a : ℚ, {Iio (a : ℝ)}) (⋃ a : ℚ, {Iio (a : ℝ)}) := by
    ext s
    simp only [mem_range, corner, Prod.exists, mem_image, mem_image2, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, b, rfl⟩
  have sp : IsCountablySpanning (⋃ a : ℚ, {Iio (a : ℝ)}) := by
    refine ⟨fun n => Iio ((n : ℚ) : ℝ), fun n => mem_iUnion.2 ⟨n, rfl⟩, ?_⟩
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, by simpa using hn⟩
  have g : .generateFrom (⋃ a : ℚ, {Iio (a : ℝ)}) = (inferInstance : MeasurableSpace ℝ) := by
    rw [← Real.borel_eq_generateFrom_Iio_rat]; exact (BorelSpace.measurable_eq (α := ℝ)).symm
  rw [e, ← MeasurableSpace.comap_generateFrom, generateFrom_eq_prod g g sp sp]
  exact Complex.measurableEquivRealProd.measurableEmbedding.comap_eq.symm

lemma corner_pi : IsPiSystem (range corner) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ -
  refine ⟨(min q.1 q'.1, min q.2 q'.2), ?_⟩
  ext x
  simp only [corner, mem_preimage, mem_prod, mem_Iio, mem_inter_iff, Rat.cast_min, lt_min_iff]
  tauto

lemma measurableSet_corner (q : ℚ × ℚ) : MeasurableSet (corner q) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Iio.prod measurableSet_Iio)

/-- Countably many conditions for integer values. -/
def Counts (x : Measure ℂ) : Prop :=
  ∀ R : ℕ, x (ball 0 R) ∈ range ((↑) : ℕ → ℝ≥0∞) ∧ ∀ q, x (corner q ∩ ball 0 R) ∈ range ((↑) : ℕ → ℝ≥0∞)

lemma measurableSet_counts : MeasurableSet {x | Counts x} := by
  have c : MeasurableSet (range ((↑) : ℕ → ℝ≥0∞)) := (countable_range _).measurableSet
  simp only [Counts, ofPred_forall, ofPred_and]
  exact .iInter fun R => (Measure.measurable_coe measurableSet_ball c).inter
    (.iInter fun q => Measure.measurable_coe ((measurableSet_corner q).inter measurableSet_ball) c)

/-- The countably many conditions suffice. -/
lemma Counts.integer {x : Measure ℂ} (h : Counts x) {B : Set ℂ} (hB : MeasurableSet B) (b : Bornology.IsBounded B) :
    ∃ k : ℕ, x B = (k : ℝ≥0∞) := by
  obtain ⟨r, hr⟩ := b.subset_ball 0
  obtain ⟨R, hR⟩ := exists_nat_gt r
  have sub : B ⊆ ball 0 R := hr.trans (ball_subset_ball hR.le)
  obtain ⟨N, hN⟩ := (h R).1
  have key : ∀ t, MeasurableSet t → ∃ k : ℕ, x (t ∩ ball 0 R) = (k : ℝ≥0∞) := by
    refine MeasurableSpace.induction_on_inter corner_generates corner_pi ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨k, hk⟩ := (h R).2 q
      exact ⟨k, hk.symm⟩
    · rintro t mt ⟨k, hk⟩
      refine ⟨N - k, ?_⟩
      have a : x (t ∩ ball 0 R) + x (tᶜ ∩ ball 0 R) = N := by
        rw [hN, inter_comm t, inter_comm tᶜ, ← sdiff_eq]
        exact measure_inter_add_sdiff _ mt
      rw [hk] at a
      rw [ENNReal.natCast_sub, ← a, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top k)]
    · intro f dis mf hf
      choose k hk using hf
      have s : x ((⋃ i, f i) ∩ ball 0 R) = ∑' i, (k i : ℝ≥0∞) := by
        rw [iUnion_inter, measure_iUnion (fun i j hij => (dis hij).mono inter_subset_left inter_subset_left)
          fun i => (mf i).inter measurableSet_ball]
        exact tsum_congr hk
      have fin : ∑' i, (k i : ℝ≥0∞) ≠ ⊤ := by
        rw [← s]
        exact ((measure_mono inter_subset_right).trans_lt (by rw [← hN]; exact ENNReal.natCast_lt_top N)).ne
      have sup : (Function.support k).Finite := by
        have t := ENNReal.finite_const_le_of_tsum_ne_top fin one_ne_zero
        refine t.subset fun i hi => ?_
        change (1 : ℝ≥0∞) ≤ k i
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      refine ⟨∑ i ∈ sup.toFinset, k i, ?_⟩
      rw [s, tsum_eq_sum (s := sup.toFinset) fun i hi => by simpa using hi]
      push_cast; rfl
  obtain ⟨k, hk⟩ := key B hB
  exact ⟨k, by rwa [inter_eq_left.2 sub] at hk⟩

/-! ### Integrals of test functions -/

lemma measurable_integral {f : ℂ → ℝ} (cf : Continuous f) : Measurable fun x : Measure ℂ => ∫ y, f y ∂x := by
  classical
  have e : (fun x : Measure ℂ => ∫ y, f y ∂x) = fun x => if ∫⁻ y, ‖f y‖ₑ ∂x < ⊤ then
      (∫⁻ y, .ofReal (f y) ∂x).toReal - (∫⁻ y, .ofReal (-f y) ∂x).toReal else 0 := by
    funext x
    split_ifs with h
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨cf.aestronglyMeasurable, h⟩
    · exact integral_undef fun i => h i.2
  rw [e]
  have m := cf.measurable
  exact Measurable.ite (measurableSet_lt (Measure.measurable_lintegral m.eNorm) measurable_const)
    ((Measure.measurable_lintegral m.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral m.neg.ennreal_ofReal).ennreal_toReal) measurable_const

lemma measurable_integrals {I : Type*} {f : I → ℂ → ℝ} (cf : ∀ i, Continuous (f i)) :
    Measurable fun (x : Measure ℂ) i => ∫ y, f i y ∂x := measurable_pi_iff.2 fun i => measurable_integral (cf i)

/-! ### The process -/

lemma noise_cases (K : Field) : K.noise = complexNoise ∨ K.noise = realNoise := by
  cases K
  · right; rw [Field.noise]
  · left; rw [Field.noise]

/-- The law of the edge process as a random measure. -/
def process (K : Field) : ProbabilityMeasure (Measure ℂ) := (edgeLaw K.noise).map points

lemma statistic_ginibre (K : Field) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) (f : ℂ → ℝ) :
    linearStatistic (ginibre K g) √m 1 1 f = statistic f (ginibrePoints K.noise (rearrange K g)) := by
  rw [ginibrePoints, mat_rearrange, statistic, Multiset.map_map, linearStatistic, ginibre, eigenvalues]
  simp

/-- The statistics of the Gaussian matrices converge to those of the library process. -/
lemma ginibre_limit (K : Field) {k : ℕ} {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ g, F (fun i => linearStatistic (ginibre K g) √m 1 1 (f i)) ∂gaussians m) atTop
      (𝓝 (∫ x, F (fun i => ∫ y, f i y ∂points x) ∂(edgeLaw K.noise : Measure Configuration))) := by
  have h := edge_process (noise_cases K) tf
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto F
  simp only [ProbabilityMeasure.coe_mk] at t
  rw [integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at t
  refine t.congr fun m => ?_
  rw [integral_map (h.forall_aemeasurable m) F.continuous.aestronglyMeasurable, ← gaussians_rearrange K m]
  refine (integral_map (measurable_rearrange K m).aemeasurable ?_).trans ?_
  · rw [gaussians_rearrange]
    exact (F.continuous.measurable.comp_aemeasurable (h.forall_aemeasurable m)).aestronglyMeasurable
  · simp only [statistic_ginibre]

/-- **The edge processes of Gaussian matrices exist.** -/
theorem isEdgeProcess_process (K : Field) : IsEdgeProcess K (process K) := by
  constructor
  · have h : ∀ᵐ x ∂(process K : Measure (Measure ℂ)), Counts x := by
      rw [process, ProbabilityMeasure.toMeasure_map]
      refine (ae_map_iff measurable_points.aemeasurable measurableSet_counts).2 (.of_forall fun x R => ?_)
      refine ⟨(points_integer x measurableSet_ball isBounded_ball).imp fun _ h => h.symm, fun q => ?_⟩
      exact (points_integer x ((measurableSet_corner q).inter measurableSet_ball)
        (isBounded_ball.subset inter_subset_right)).imp fun _ h => h.symm
    exact h.mono fun x hx B hB b => hx.integer hB b
  · intro k f hf F
    have t := ginibre_limit K (fun i => ⟨(hf i).1, (hf i).2⟩) F
    have m : Measurable fun x : Measure ℂ => F fun i => ∫ y, f i y ∂x :=
      F.continuous.measurable.comp (measurable_integrals fun i => (hf i).1.continuous)
    have e : ∫ x, F (fun i => ∫ y, f i y ∂x) ∂(process K : Measure (Measure ℂ)) =
        ∫ x, F (fun i => ∫ y, f i y ∂points x) ∂(edgeLaw K.noise : Measure Configuration) := by
      rw [process, ProbabilityMeasure.toMeasure_map]
      exact integral_map measurable_points.aemeasurable m.aestronglyMeasurable
    rw [e]
    exact t

/-- All edge processes have the same integrals of test functions in law. -/
lemma IsEdgeProcess.law {K : Field} {ξ : ProbabilityMeasure (Measure ℂ)} (h : IsEdgeProcess K ξ) {k : ℕ}
    {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) :
    (ξ : Measure (Measure ℂ)).map (fun x i => ∫ y, f i y ∂x) =
      (edgeLaw K.noise : Measure Configuration).map fun x i => ∫ y, f i y ∂points x := by
  have m := measurable_integrals fun i => (tf i).smooth.continuous
  have m' := m.comp measurable_points
  have := (Measure.isProbabilityMeasure_map_iff (μ := (ξ : Measure (Measure ℂ))) m.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := (edgeLaw K.noise : Measure Configuration)) m'.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map m.aemeasurable F.continuous.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_map m'.aemeasurable F.continuous.aestronglyMeasurable).symm
  exact tendsto_nhds_unique (h.2 k f (fun i => ⟨(tf i).smooth, (tf i).compact⟩) F) (ginibre_limit K tf F)

end SparseEdge.EigenvalueLimits
