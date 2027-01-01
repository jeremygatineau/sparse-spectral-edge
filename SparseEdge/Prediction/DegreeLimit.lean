module

public import SparseEdge.Prediction.Degree
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

@[expose] public section


/-! # The limit of the degree laws

On the compact interval [0,∞] a finite measure is determined by its Laplace transform. If the mean squares of the
conditional means converge at each fixed time, then the degree laws converge. If the limit is continuous at both ends,
then the limiting law has no mass at 0 and ∞, and the mean squares converge at every convergent sequence of times. -/
open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

/-- The function e^(-hx) on [0,∞]², with 0·∞ = 0 and e^(-∞) = 0. -/
def damp (h x : ℝ≥0∞) : ℝ := (EReal.exp (-(h*x : ℝ≥0∞))).toReal

private lemma exp_le (y : ℝ≥0∞) : EReal.exp (-(y : EReal)) ≤ 1 := by
  rw [EReal.exp_le_one_iff, EReal.neg_le_zero]; exact EReal.coe_ennreal_nonneg y

private lemma exp_continuous : Continuous fun y : ℝ≥0∞ => (EReal.exp (-(y : EReal))).toReal :=
  ENNReal.continuousOn_toReal.comp_continuous (ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal))
    fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (exp_le y)

private lemma damp_of_ne {h x : ℝ≥0∞} (k : h*x ≠ ∞) : damp h x = Real.exp (-(h*x).toReal) := by
  generalize e : h*x = y at k
  rw [damp, e]
  lift y to ℝ≥0 using k
  change (EReal.exp (-((y:ℝ):EReal))).toReal = _
  rw [← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl

private lemma damp_of_top {h x : ℝ≥0∞} (k : h*x = ∞) : damp h x = 0 := by simp [damp, k]

private lemma damp_range (h x : ℝ≥0∞) : 0 ≤ damp h x ∧ damp h x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ exp_le _)⟩

private lemma damp_zero (x : ℝ≥0∞) : damp 0 x = 1 := by simp [damp]

private lemma damp_add (h k x : ℝ≥0∞) : damp (h+k) x = damp h x*damp k x := by
  rw [damp, damp, damp, ← ENNReal.toReal_mul, ← EReal.exp_add, add_mul]
  congr 2
  rw [EReal.coe_ennreal_add, EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]

private lemma damp_right {h : ℝ≥0∞} (hh : h ≠ ∞) : Continuous (damp h) :=
  exp_continuous.comp (ENNReal.continuous_const_mul hh)

private lemma damp_left {x : ℝ≥0∞} (hx : x ≠ ∞) : Continuous fun h => damp h x :=
  exp_continuous.comp (ENNReal.continuous_mul_const hx)

private lemma damp_meas (h : ℝ≥0∞) : Measurable (damp h) :=
  exp_continuous.measurable.comp (measurable_const_mul h)

private lemma damp_int (h : ℝ≥0∞) (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] : Integrable (damp h) μ :=
  .of_bound (damp_meas h).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (damp_range h x).1]; exact (damp_range h x).2)

private def dampB {h : ℝ≥0∞} (hh : h ≠ ∞) : ℝ≥0∞ →ᵇ ℝ := .ofNormedAddCommGroup (damp h) (damp_right hh) 1 fun x => by
  rw [Real.norm_of_nonneg (damp_range h x).1]; exact (damp_range h x).2

/-- **A finite measure on [0,∞] is determined by its Laplace transform.** -/
private lemma damp_ext {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ h : ℝ≥0∞, h ≠ ∞ → ∫ x, damp h x ∂μ = ∫ x, damp h x ∂ν) : μ = ν := by
  let M : Submonoid (ℝ≥0∞ →ᵇ ℝ) :=
    { carrier := {g | ∃ h : ℝ≥0∞, ∃ hh : h ≠ ∞, g = dampB hh}
      one_mem' := ⟨0, by simp, by ext x; exact (damp_zero x).symm⟩
      mul_mem' := by
        rintro _ _ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
        exact ⟨h+k, ENNReal.add_ne_top.2 ⟨hh, hk⟩, by ext x; exact (damp_add h k x).symm⟩ }
  let A : StarSubalgebra ℝ (ℝ≥0∞ →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (M : Set (ℝ≥0∞ →ᵇ ℝ)) with
      star_mem' := fun {g} hg => (show star g = g from BoundedContinuousFunction.ext fun x => star_trivial _) ▸ hg }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ fun g hg => ?_
  · intro x y hxy
    refine ⟨damp 1, ⟨dampB ENNReal.one_ne_top, ⟨dampB ENNReal.one_ne_top,
      Algebra.subset_adjoin ⟨1, ENNReal.one_ne_top, rfl⟩, rfl⟩, rfl⟩, fun e => hxy ?_⟩
    simp only [damp, one_mul] at e
    rw [ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top (exp_le _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (exp_le _))] at e
    exact EReal.coe_ennreal_injective (neg_injective (EReal.exp_strictMono.injective e))
  · change g ∈ (Algebra.adjoin ℝ (M : Set (ℝ≥0∞ →ᵇ ℝ))).toSubmodule at hg
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨h, hh, rfl⟩ := hg; exact he h hh
    | zero => simp
    | add f g _ _ a b =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _), integral_add (f.integrable _) (g.integrable _), a, b]
    | smul r g _ a => simp only [FunLike.coe_smul, Pi.smul_apply, integral_smul, a]

/-! ### Convergence -/

variable {d : ℝ≥0} {f : ∀ n, Sample n → ℝ} {C : ℝ} {L : ℝ≥0∞ → ℝ}

private abbrev square (d : ℝ≥0) (f : ∀ n, Sample n → ℝ) (n : ℕ) (h : ℝ≥0∞) : ℝ :=
  ∫ B, condMean d h n (f n) B^2 ∂bernoulliMatrix n (keep d h n)

private lemma ae_damp {μ : Measure ℝ≥0∞} (hμ : μ {∞} = 0) {h : ℝ≥0∞} (hh : h ≠ ∞) :
    damp h =ᵐ[μ] fun x => Real.exp (-(h*x).toReal) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
  exact damp_of_ne (ENNReal.mul_ne_top hh hx)

private lemma square_damp (hd : 0 < d) {n : ℕ} (hn : (d:ℝ) < n) {h : ℝ≥0∞} (hh : h ≠ ∞) :
    square d f n h = ∫ x, damp h x ∂(degreeLaw d n (f n) : Measure ℝ≥0∞) := by
  rw [square, condMean_laplace hd hn hh]
  exact (integral_congr_ae (ae_damp (degreeLaw_top _) hh)).symm

/-- Without mass at infinity the transform is continuous on [0,∞]. -/
private lemma transform_continuous {μ : Measure ℝ≥0∞} [IsFiniteMeasure μ] (hμ : μ {∞} = 0) :
    Continuous fun h => ∫ x, damp h x ∂μ :=
  continuous_of_dominated (bound := fun _ => 1) (fun h => (damp_meas h).aestronglyMeasurable)
    (fun h => .of_forall fun x => by rw [Real.norm_of_nonneg (damp_range h x).1]; exact (damp_range h x).2)
    (integrable_const _) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
      exact damp_left hx)

/-- Monotone functions which converge to a continuous one at the finite times converge along every sequence. -/
private lemma moving {F : ℕ → ℝ≥0∞ → ℝ} {G : ℝ≥0∞ → ℝ} (mono : ∀ n, Antitone (F n)) (pos : ∀ n h, 0 ≤ F n h)
    (cont : Continuous G) (top : G ∞ = 0) (conv : ∀ h, h ≠ ∞ → Tendsto (fun n => F n h) atTop (𝓝 (G h)))
    {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hh : Tendsto h atTop (𝓝 H)) : Tendsto (fun n => F n (h n)) atTop (𝓝 (G H)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases t : H = ∞
    · rw [t, top] at ha
      exact .of_forall fun n => ha.trans_le (pos n _)
    · have : (𝓝[>] H).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 t⟩
      obtain ⟨k, hk, lt, fin⟩ := (((cont.continuousAt.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)).and
        ((eventually_mem_nhdsWithin (a := H) (s := Set.Ioi H)).and (nhdsWithin_le_nhds (gt_mem_nhds (lt_top_iff_ne_top.2 t))))).exists
      filter_upwards [hh.eventually (gt_mem_nhds lt), (conv k fin.ne).eventually (lt_mem_nhds hk)] with n u v
      exact v.trans_le (mono n u.le)
  · by_cases z : H = 0
    · rw [z] at ha
      filter_upwards [(conv 0 (by simp)).eventually (gt_mem_nhds ha)] with n v
      exact (mono n zero_le).trans_lt v
    · have : (𝓝[<] H).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 z⟩
      obtain ⟨k, hk, lt⟩ := (((cont.continuousAt.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ha)).and
        (eventually_mem_nhdsWithin (a := H) (s := Set.Iio H))).exists
      filter_upwards [hh.eventually (lt_mem_nhds lt), (conv k (ne_top_of_lt (b := H) lt)).eventually (gt_mem_nhds hk)] with n u v
      exact (mono n u.le).trans_lt v

/-- **Convergence of the degree laws.** Let the mean squares of the conditional means of bounded functions converge at
each fixed time h < ∞ to L(h), with L continuous at zero and L(h) → 0 at infinity. Then the degree laws converge to a
measure without mass at 0 and ∞ whose Laplace transform is L. The mean squares converge along every convergent sequence
of times in [0,∞], and L is strictly between 0 and L(0) at 0 < h < ∞ unless L(0) = 0. -/
theorem degree_limit (hd : 0 < d) (hf : ∀ n A, |f n A| ≤ C)
    (conv : ∀ h : ℝ≥0∞, h ≠ ∞ → Tendsto (fun n => ∫ B, condMean d h n (f n) B^2 ∂bernoulliMatrix n (keep d h n)) atTop
      (𝓝 (L h)))
    (zero : Tendsto L (𝓝 0) (𝓝 (L 0))) (top : Tendsto L (𝓝 ∞) (𝓝 0)) :
    (∃ σ : FiniteMeasure ℝ≥0∞, Tendsto (fun n => degreeLaw d n (f n)) atTop (𝓝 σ) ∧ σ {0} = 0 ∧ σ {∞} = 0 ∧
      (σ Set.univ : ℝ) = L 0 ∧ ∀ h : ℝ≥0∞, h ≠ ∞ → ∫ x, Real.exp (-(h*x).toReal) ∂(σ : Measure ℝ≥0∞) = L h) ∧
    (0 < L 0 → ∀ h : ℝ≥0∞, h ≠ 0 → h ≠ ∞ → 0 < L h ∧ L h < L 0) ∧
    ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
      Tendsto (fun n => ∫ B, condMean d (h n) n (f n) B^2 ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 (L H)) := by
  have large : ∀ᶠ n : ℕ in atTop, (d:ℝ) < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have conv' (h : ℝ≥0∞) (hh : h ≠ ∞) :
      Tendsto (fun n => ∫ x, damp h x ∂(degreeLaw d n (f n) : Measure ℝ≥0∞)) atTop (𝓝 (L h)) :=
    (conv h hh).congr' (by filter_upwards [large] with n hn using square_damp hd hn hh)
  have compact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace ℝ≥0∞ (Real.toNNReal (C^2))
  have mem : ∀ᶠ n in atTop, degreeLaw d n (f n) ∈ {μ : FiniteMeasure ℝ≥0∞ | μ.mass ≤ Real.toNNReal (C^2)} := by
    filter_upwards [large] with n hn
    refine NNReal.coe_le_coe.1 ?_
    rw [degreeLaw_mass hd hn, Real.coe_toNNReal _ (sq_nonneg C)]
    refine (integral_mono .of_finite (integrable_const (C^2)) fun A => ?_).trans_eq (by simp)
    exact sq_le_sq' (abs_le.1 (hf n A)).1 (abs_le.1 (hf n A)).2
  have key (μ : FiniteMeasure ℝ≥0∞) (hμ : MapClusterPt μ atTop fun n => degreeLaw d n (f n)) (h : ℝ≥0∞) (hh : h ≠ ∞) :
      ∫ x, damp h x ∂(μ : Measure ℝ≥0∞) = L h := by
    have a := hμ.tendsto_comp ((FiniteMeasure.continuous_integral_boundedContinuousFunction (dampB hh)).tendsto μ)
    exact eq_of_nhds_neBot (ClusterPt.mono a (conv' h hh)).neBot
  obtain ⟨σ, -, hσ⟩ := compact.exists_mapClusterPt_of_frequently mem.frequently
  have lim : Tendsto (fun n => degreeLaw d n (f n)) atTop (𝓝 σ) :=
    compact.tendsto_nhds_of_unique_mapClusterPt mem fun μ _ hμ => FiniteMeasure.toMeasure_injective <|
      damp_ext (μ := (μ : Measure ℝ≥0∞)) (ν := (σ : Measure ℝ≥0∞))
        fun h hh => (key μ hμ h hh).trans (key σ hσ h hh).symm
  have total : (σ : Measure ℝ≥0∞).real Set.univ = L 0 := by simpa [damp_zero] using key σ hσ 0 (by simp)
  have s1 : (σ : Measure ℝ≥0∞) {∞} = 0 := by
    have a : Tendsto (fun k : ℕ => ∫ x, damp (k:ℝ≥0∞)⁻¹ x ∂(σ : Measure ℝ≥0∞)) atTop
        (𝓝 (∫ x, Set.indicator {∞}ᶜ 1 x ∂(σ : Measure ℝ≥0∞))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => (damp_meas _).aestronglyMeasurable)
        (integrable_const _) (fun k => .of_forall fun x => by
          rw [Real.norm_of_nonneg (damp_range _ x).1]; exact (damp_range _ x).2) (.of_forall fun x => ?_)
      by_cases hx : x = ∞
      · simp [hx, damp_of_top]
      · simpa [hx, damp_zero, Function.comp_def] using ((damp_left hx).tendsto 0).comp ENNReal.tendsto_inv_nat_nhds_zero
    have b : Tendsto (fun k : ℕ => ∫ x, damp (k:ℝ≥0∞)⁻¹ x ∂(σ : Measure ℝ≥0∞)) atTop (𝓝 (L 0)) := by
      refine (zero.comp ENNReal.tendsto_inv_nat_nhds_zero).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      exact (key σ hσ _ (by simp [hk.ne'])).symm
    have c := tendsto_nhds_unique a b
    rw [integral_indicator_one (measurableSet_singleton _).compl, ← total,
      measureReal_compl (measurableSet_singleton _)] at c
    rw [← measureReal_eq_zero_iff]; linarith
  have cont := transform_continuous s1
  have gtop : ∫ x, damp ∞ x ∂(σ : Measure ℝ≥0∞) = 0 := by
    refine tendsto_nhds_unique ((cont.tendsto ∞).comp ENNReal.tendsto_nat_nhds_top)
      ((top.comp ENNReal.tendsto_nat_nhds_top).congr fun k => ?_)
    exact (key σ hσ k (by simp)).symm
  have all (h : ℝ≥0∞) : ∫ x, damp h x ∂(σ : Measure ℝ≥0∞) = L h := by
    by_cases hh : h = ∞
    · rw [hh, gtop, eq_of_tendsto_nhds top]
    · exact key σ hσ h hh
  have s0 : (σ : Measure ℝ≥0∞) {0} = 0 := by
    have : damp ∞ = Set.indicator {0} 1 := by
      ext x; by_cases hx : x = 0
      · simp [hx, damp]
      · simp [hx, damp_of_top (ENNReal.top_mul hx)]
    rw [this, integral_indicator_one (measurableSet_singleton _)] at gtop
    exact (measureReal_eq_zero_iff).1 gtop
  have ne0 : ∀ᵐ x ∂(σ : Measure ℝ≥0∞), x ≠ 0 := measure_eq_zero_iff_ae_notMem.1 s0
  have ne1 : ∀ᵐ x ∂(σ : Measure ℝ≥0∞), x ≠ ∞ := measure_eq_zero_iff_ae_notMem.1 s1
  refine ⟨⟨σ, lim, (σ.null_iff_toMeasure_null _).2 s0, (σ.null_iff_toMeasure_null _).2 s1, total,
    fun h hh => (integral_congr_ae (ae_damp s1 hh)).symm.trans (all h)⟩, fun pos h h0 h1 => ?_, fun h H hh => ?_⟩
  · have nz : (σ : Measure ℝ≥0∞) ≠ 0 := fun z => by rw [z] at total; simp at total; linarith
    have strict {g : ℝ≥0∞ → ℝ} (ig : Integrable g (σ : Measure ℝ≥0∞)) (hg : ∀ᵐ x ∂(σ : Measure ℝ≥0∞), 0 < g x) :
        0 < ∫ x, g x ∂(σ : Measure ℝ≥0∞) := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae (hg.mono fun _ => le_of_lt)) fun e => nz ?_
      have := (integral_eq_zero_iff_of_nonneg_ae (hg.mono fun _ => le_of_lt) ig).1 e.symm
      refine ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ?_)
      filter_upwards [this, hg] with x a b
      exact b.ne' a
    constructor
    · rw [← all]
      refine strict (damp_int h _) (ne1.mono fun x hx => ?_)
      rw [damp_of_ne (ENNReal.mul_ne_top h1 hx)]; exact Real.exp_pos _
    · rw [← sub_pos, ← all h, ← all 0, ← integral_sub (damp_int 0 _) (damp_int h _)]
      refine strict ((damp_int 0 _).sub (damp_int h _)) ?_
      filter_upwards [ne0, ne1] with x hx hx'
      rw [damp_zero, damp_of_ne (ENNReal.mul_ne_top h1 hx'), sub_pos, Real.exp_lt_one_iff]
      exact neg_neg_of_pos (ENNReal.toReal_pos (mul_ne_zero h0 hx) (ENNReal.mul_ne_top h1 hx'))
  · rw [← all H]
    exact moving (F := square d f) (fun n => condMean_sq_anti d n (f n)) (fun n h => integral_nonneg fun _ => sq_nonneg _)
      cont gtop (fun h hh => by rw [all h]; exact conv h hh) hh

end SparseEdge.Prediction
