module

public import SparseEdge.Bulk.RealizationTight
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


/-! # Realizing a limiting Laplace functional on the space of point configurations -/

noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal
namespace SparseEdge.Bulk
open Eigen Assembly Limit

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Z : ∀ n, Ω n → Multiset ℂ}

/-- Tight annular counts give a weak limit along the natural hyperfilter. -/
private lemma configuration_limit
    (mZ : ∀ n f, Test f → Measurable fun ω => statistic f (Z n ω))
    (tight : ∀ k (ε : ℝ), 0 < ε → ∃ C : ℕ, ∀ n,
      (μ n).real {ω | C < number (annulus k) (Z n ω)} ≤ ε) :
    ∃ P : ProbabilityMeasure Configuration, ∀ F : Configuration →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, F (store (Z n ω)) ∂μ n) (hyperfilter ℕ)
        (𝓝 (∫ x, F x ∂(P : Measure Configuration))) := by
  let Q (n : ℕ) : ProbabilityMeasure Configuration :=
    ⟨(μ n).map fun ω => store (Z n ω), (Measure.isProbabilityMeasure_map_iff
      (measurable_store (mZ n)).aemeasurable).2 inferInstance⟩
  have t : IsTightMeasureSet {((ν : ProbabilityMeasure Configuration) : Measure Configuration) |
      ν ∈ range Q} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
    choose C hC using fun k => tight k (δ k) (δ0 k)
    refine ⟨_, compact_box C, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    simp only [Q, ProbabilityMeasure.coe_mk, Measure.map_apply (measurable_store (mZ n))
      (compact_box C).isClosed.measurableSet.compl]
    refine ((measure_mono (t := ⋃ k, {ω | C k < number (annulus k) (Z n ω)}) fun ω hω => ?_).trans
      (measure_iUnion_le _)).trans ((tsum_le_tsum fun k => ?_).trans hδ.le)
    · by_contra c
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at c
      exact hω fun k => ⟨c k, fun j => (pick_mem (center_mem k) j _).2.le⟩
    · have h := ENNReal.ofReal_le_ofReal (hC k n)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal] at h
  obtain ⟨P, -, hP⟩ := (isCompact_closure_of_isTightMeasureSet t).ultrafilter_le_nhds
    ((hyperfilter ℕ).map Q) (le_principal_iff.mpr (univ_mem' fun n => subset_closure ⟨n, rfl⟩ :
      Q ⁻¹' closure (range Q) ∈ hyperfilter ℕ))
  have hP : Tendsto Q (hyperfilter ℕ) (𝓝 P) := hP
  refine ⟨P, fun F => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP F).congr
    fun n => ?_⟩
  exact integral_map (measurable_store (mZ n)).aemeasurable F.continuous.aestronglyMeasurable

/-- A pointwise limit of Laplace functionals continuous at zero along each
nonnegative test ray is realized by a probability law on configurations. -/
theorem exists_of_laplace {L : (ℂ → ℝ) → ℝ}
    (mZ : ∀ n f, Test f → Measurable fun ω => statistic f (Z n ω))
    (lim : ∀ f, Test f → (∀ z, 0 ≤ f z) →
      Tendsto (fun n => ∫ ω, laplace f (Z n ω) ∂μ n) atTop (𝓝 (L f)))
    (zero : ∀ f, Test f → (∀ z, 0 ≤ f z) →
      Tendsto (fun t : ℝ => L (fun z => t * f z)) (𝓝[>] 0) (𝓝 1)) :
    ∃ P : ProbabilityMeasure Configuration, ∀ f : ℂ → ℝ, Test f → (∀ z, 0 ≤ f z) →
      (∫ x, Real.exp (-(∫ z, f z ∂points x)) ∂(P : Measure Configuration)) = L f := by
  obtain ⟨P, hP⟩ := configuration_limit (μ := μ) mZ fun k _ hε =>
    count_tight_of_laplace mZ lim zero (annulus_measurable k)
      (isBounded_ball.subset (fun _ hz => mem_ball_zero_iff.mpr hz.2)) hε
  refine ⟨P, fun f tf nn => ?_⟩
  have cont : Continuous fun x : Configuration => ∫ z, f z ∂points x := by
    obtain ⟨R, hR⟩ := tf.compact.isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := exists_nat_gt R
    simp only [integral_points tf.smooth.continuous tf.compact fun z (h : (K:ℝ) ≤ ‖z‖) =>
      image_eq_zero_of_notMem_tsupport fun c => (mem_closedBall_zero_iff.mp (hR c)).not_gt (hK.trans_le h)]
    exact continuous_pairing tf.smooth.continuous K
  let F : Configuration →ᵇ ℝ := .ofNormedAddCommGroup
    (fun x => Real.exp (-(∫ z, f z ∂points x))) cont.neg.rexp 1 fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg nn))
  refine tendsto_nhds_unique (hP F) (((lim f tf nn).mono_left Nat.hyperfilter_le_atTop).congr
    fun n => integral_congr_ae (.of_forall fun ω => ?_))
  simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    integral_store tf.smooth.continuous tf.compact, laplace]

end SparseEdge.Bulk
