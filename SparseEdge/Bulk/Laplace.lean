module

public import SparseEdge.Bulk.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section


/-! # Laplace functionals determine convergence of linear statistics

Exponentials of nonnegative statistics take values in a compact cube. Products
are again Laplace observables, so Stone–Weierstrass gives weak convergence on
the cube. The inverse logarithms are continuous on its positive part, which
has full limit measure. A smooth majorant lets us recover signed statistics.
-/

noncomputable section
open MeasureTheory Filter Topology Metric
namespace SparseEdge.Bulk
open Eigen Assembly Limit

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]

section Compact
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K]

private lemma integrable_compact_test {Y : Ω' → K} (m : Measurable Y) (g : C(K, ℝ)) :
    Integrable (fun x => g (Y x)) ν :=
  Integrable.of_bound (g.continuous.measurable.comp m).aestronglyMeasurable ‖g‖
    (.of_forall fun x => g.norm_coe_le_norm (Y x))

private lemma mean_dist {Y : Ω' → K} (m : Measurable Y) (g f : C(K, ℝ)) :
    dist (∫ x, g (Y x) ∂ν) (∫ x, f (Y x) ∂ν) ≤ ‖g - f‖ := by
  rw [dist_eq_norm, ← integral_sub (integrable_compact_test m g) (integrable_compact_test m f)]
  simpa using (norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => g (Y x) - f (Y x))
    (.of_forall fun x => (g - f).norm_coe_le_norm (Y x)))

/-- On a compact space it suffices to test finite products from a separating family. -/
theorem tendstoInDistribution_of_products {X : ∀ n, Ω n → K} {Y : Ω' → K}
    (mX : ∀ n, Measurable (X n)) (mY : Measurable Y) (s : Set C(K, ℝ))
    (sep : (Algebra.adjoin ℝ s).SeparatesPoints)
    (h : ∀ g ∈ Submonoid.closure s, Tendsto (fun n => ∫ x, g (X n x) ∂μ n) atTop
      (𝓝 (∫ x, g (Y x) ∂ν))) : TendstoInDistribution X atTop Y μ ν := by
  have poly (g : C(K, ℝ)) (hg : g ∈ (Algebra.adjoin ℝ s).toSubmodule) :
      Tendsto (fun n => ∫ x, g (X n x) ∂μ n) atTop (𝓝 (∫ x, g (Y x) ∂ν)) := by
    rw [Algebra.adjoin_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simp
    | add g f _ _ a b =>
      simp only [ContinuousMap.add_apply, integral_add (integrable_compact_test (mX _) g)
        (integrable_compact_test (mX _) f), integral_add (integrable_compact_test mY g)
        (integrable_compact_test mY f)]
      exact a.add b
    | smul r g _ a =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      exact a.const_mul r
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (mX n).aemeasurable) mY.aemeasurable).2 fun F => ?_
  let f : C(K, ℝ) := ⟨F, F.continuous⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    _ sep f (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (poly g g.property) (ε / 3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, g.val (X n x) ∂μ n) (∫ x, g.val (Y x) ∂ν) _) ?_
  have a := mean_dist (ν := μ n) (mX n) g.val f
  rw [dist_comm] at a
  have b := mean_dist (ν := ν) mY g.val f
  change dist (∫ x, f (X n x) ∂μ n) _ + _ + dist _ (∫ x, f (Y x) ∂ν) < ε
  linarith
end Compact

private lemma continuous_stat {f : ℂ → ℝ} (tf : Test f) :
    Continuous fun x : Configuration => ∫ z, f z ∂points x := by
  obtain ⟨R, hR⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := exists_nat_gt R
  have hz (z : ℂ) (h : (K : ℝ) ≤ ‖z‖) : f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun c =>
      (mem_closedBall_zero_iff.1 (hR c)).not_gt (hK.trans_le h)
  simp only [integral_points tf.smooth.continuous tf.compact hz]
  exact continuous_pairing tf.smooth.continuous K

private lemma stat_integrable {f : ℂ → ℝ} (tf : Test f) (x : Configuration) :
    Integrable f (points x) := tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact

variable {ι : Type}

private abbrev Cube (ι : Type) := ι → Set.Icc (0 : ℝ) 1

private def coord (i : ι) : C(Cube ι, ℝ) :=
  ⟨fun x => x i, continuous_subtype_val.comp (continuous_apply i)⟩

private def encode {f : ι → ℂ → ℝ} (hf : ∀ i z, 0 ≤ f i z) (x : Configuration) : Cube ι :=
  fun i => ⟨Real.exp (-(∫ z, f i z ∂points x)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (neg_nonpos.2 (integral_nonneg (hf i)))⟩

private lemma continuous_encode {f : ι → ℂ → ℝ} (tf : ∀ i, Test (f i))
    (hf : ∀ i z, 0 ≤ f i z) : Continuous (encode hf) :=
  continuous_pi fun i => ((continuous_stat (tf i)).neg.rexp).subtype_mk _

/-- Each monomial in the cube coordinates adds its tests, counting repeats. -/
private lemma product_test {f : ι → ℂ → ℝ} (tf : ∀ i, Test (f i))
    (hf : ∀ i z, 0 ≤ f i z) (g : C(Cube ι, ℝ))
    (hg : g ∈ Submonoid.closure (Set.range coord)) :
    ∃ u : ℂ → ℝ, Test u ∧ (∀ z, 0 ≤ u z) ∧
      ∀ x, g (encode hf x) = Real.exp (-(∫ z, u z ∂points x)) := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨f i, tf i, hf i, fun _ => rfl⟩
  | one => exact ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, fun _ => le_rfl, by simp⟩
  | mul g h _ _ a b =>
    obtain ⟨u, tu, hu, eu⟩ := a
    obtain ⟨v, tv, hv, ev⟩ := b
    refine ⟨u + v, ⟨tu.smooth.add tv.smooth, tu.compact.add tv.compact⟩,
      fun z => add_nonneg (hu z) (hv z), fun x => ?_⟩
    simp only [ContinuousMap.mul_apply, eu, ev, Pi.add_apply,
      integral_add (stat_integrable tu x) (stat_integrable tv x), neg_add, Real.exp_add]

private lemma coords_separate :
    (Algebra.adjoin ℝ (Set.range (coord (ι := ι)))).SeparatesPoints := by
  intro x y h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩,
    fun e => hi (Subtype.ext e)⟩

variable [Fintype ι]

private lemma decode_limit {X : ∀ n, Ω n → Cube ι} {Y : Ω' → Cube ι}
    (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (pos : ∀ x i, 0 < (Y x i : ℝ)) (h : TendstoInDistribution X atTop Y μ ν) :
    TendstoInDistribution (fun n x i => -Real.log (X n x i)) atTop
      (fun x i => -Real.log (Y x i)) μ ν := by
  let D : Cube ι → ι → ℝ := fun x i => -Real.log (x i)
  have m : Measurable D := Measurable.of_eval fun i => (coord i).continuous.measurable.log.neg
  have op : IsOpen {x : Cube ι | ∀ i, 0 < (x i : ℝ)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (coord i).continuous
  have t := MicroLaw.Process.tendsto_map_of_open h.tendsto m op (fun x hx =>
    (continuousAt_pi.2 fun i => ((Real.continuousAt_log (hx i).ne').comp (f := ⇑(coord i))
      (coord i).continuous.continuousAt).neg).continuousWithinAt)
    ((ae_map_iff mY.aemeasurable op.measurableSet).2 (.of_forall pos))
  refine ⟨fun n => (m.comp (mX n)).aemeasurable, (m.comp mY).aemeasurable, ?_⟩
  have e : ProbabilityMeasure.map (⟨ν.map Y, inferInstance⟩ : ProbabilityMeasure (Cube ι)) D =
      ⟨ν.map (D ∘ Y), inferInstance⟩ := Subtype.ext (Measure.map_map m mY)
  rw [e] at t
  exact t.congr fun n => Subtype.ext (Measure.map_map m (mX n))

/-- Laplace convergence for random configurations gives joint convergence
of any finite family of nonnegative statistics. -/
theorem nonneg_statistics_of_laplace {X : ∀ n, Ω n → Configuration}
    {Y : Ω' → Configuration} (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (h : ∀ u : ℂ → ℝ, Test u → (∀ z, 0 ≤ u z) →
      Tendsto (fun n => ∫ ω, Real.exp (-(∫ z, u z ∂points (X n ω))) ∂μ n) atTop
        (𝓝 (∫ x, Real.exp (-(∫ z, u z ∂points (Y x))) ∂ν)))
    {f : ι → ℂ → ℝ} (tf : ∀ i, Test (f i)) (hf : ∀ i z, 0 ≤ f i z) :
    TendstoInDistribution (fun n ω i => ∫ z, f i z ∂points (X n ω)) atTop
      (fun x i => ∫ z, f i z ∂points (Y x)) μ ν := by
  have m := (continuous_encode tf hf).measurable
  have a : TendstoInDistribution (fun n => encode hf ∘ X n) atTop (encode hf ∘ Y) μ ν := by
    refine tendstoInDistribution_of_products (fun n => m.comp (mX n)) (m.comp mY)
      _ coords_separate fun g hg => ?_
    obtain ⟨u, tu, hu, e⟩ := product_test tf hf g hg
    simp only [Function.comp_apply, e]
    exact h u tu hu
  have b := decode_limit (fun n => m.comp (mX n)) (m.comp mY)
    (fun _ _ => Real.exp_pos _) a
  simpa only [Function.comp_apply, encode, Real.log_exp, neg_neg] using b

private lemma shift_nonneg {f : ℂ → ℝ} (tf : Test f) :
    ∃ g : ℂ → ℝ, Test g ∧ (∀ z, 0 ≤ g z) ∧ ∀ z, 0 ≤ f z + g z := by
  obtain ⟨R, hR⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau R
  obtain ⟨B, hB⟩ := tf.compact.exists_bound_of_continuous tf.smooth.continuous
  have B0 := (norm_nonneg _).trans (hB 0)
  refine ⟨fun z => B * χ z, ⟨contDiff_const.mul tχ.smooth,
    tχ.compact.mul_left (f := fun _ => B)⟩, fun z => mul_nonneg B0 (χ0 z), fun z => ?_⟩
  change 0 ≤ f z + B * χ z
  by_cases hz : z ∈ tsupport f
  · rw [χ1 z (mem_closedBall_zero_iff.1 (hR hz)), mul_one]
    exact neg_le_iff_add_nonneg'.1 ((neg_le_abs _).trans (hB z))
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_add]
    exact mul_nonneg B0 (χ0 z)

/-- Laplace convergence on nonnegative smooth tests implies joint convergence
for signed smooth tests of the random configurations. -/
theorem statistics_of_laplace {X : ∀ n, Ω n → Configuration}
    {Y : Ω' → Configuration} (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (h : ∀ u : ℂ → ℝ, Test u → (∀ z, 0 ≤ u z) →
      Tendsto (fun n => ∫ ω, Real.exp (-(∫ z, u z ∂points (X n ω))) ∂μ n) atTop
        (𝓝 (∫ x, Real.exp (-(∫ z, u z ∂points (Y x))) ∂ν)))
    {f : ι → ℂ → ℝ} (tf : ∀ i, Test (f i)) :
    TendstoInDistribution (fun n ω i => ∫ z, f i z ∂points (X n ω)) atTop
      (fun x i => ∫ z, f i z ∂points (Y x)) μ ν := by
  choose g tg hg hfg using fun i => shift_nonneg (tf i)
  let u : ι ⊕ ι → ℂ → ℝ := Sum.elim (fun i => f i + g i) g
  have tu : ∀ j, Test (u j)
    | .inl i => ⟨(tf i).smooth.add (tg i).smooth, (tf i).compact.add (tg i).compact⟩
    | .inr i => tg i
  have hu : ∀ j z, 0 ≤ u j z
    | .inl i => hfg i
    | .inr i => hg i
  let diff : (ι ⊕ ι → ℝ) → ι → ℝ := fun x i => x (.inl i) - x (.inr i)
  have cd : Continuous diff := continuous_pi fun i =>
    (continuous_apply (Sum.inl i)).sub (continuous_apply (Sum.inr i))
  have e (x : Configuration) :
      diff (fun j => ∫ z, u j z ∂points x) = fun i => ∫ z, f i z ∂points x := by
    funext i
    change (∫ z, f i z + g i z ∂points x) - _ = _
    rw [integral_add (stat_integrable (tf i) x) (stat_integrable (tg i) x)]
    exact add_sub_cancel_right _ _
  have a := (nonneg_statistics_of_laplace mX mY h tu hu).continuous_comp cd
  exact a.congr (fun n => .of_forall fun ω => e (X n ω)) (.of_forall fun x => e (Y x))

/-- **Laplace criterion for convergence of point processes.** Only measurability
of the finite statistics and convergence on nonnegative tests are required. -/
theorem pointsLimit_of_laplace {Z : ∀ n, Ω n → Multiset ℂ} {P : ProbabilityMeasure Configuration}
    (mZ : ∀ n f, Test f → Measurable fun ω => statistic f (Z n ω))
    (h : ∀ f : ℂ → ℝ, Test f → (∀ z, 0 ≤ f z) →
      Tendsto (fun n => ∫ ω, laplace f (Z n ω) ∂μ n) atTop
        (𝓝 (∫ x, Real.exp (-(∫ z, f z ∂points x)) ∂(P : Measure Configuration)))) :
    PointsLimit μ Z P := by
  intro k f tf
  have a := statistics_of_laplace (μ := μ) (ν := (P : Measure Configuration))
    (X := fun n ω => store (Z n ω)) (fun n => measurable_store (mZ n)) measurable_id
    (fun u tu hu => by
      simp only [integral_store tu.smooth.continuous tu.compact, id_eq]
      exact h u tu hu) tf
  exact a.congr (fun n => .of_forall fun ω => funext fun i =>
    integral_store (tf i).smooth.continuous (tf i).compact (Z n ω)) (.of_forall fun _ => rfl)

end SparseEdge.Bulk
