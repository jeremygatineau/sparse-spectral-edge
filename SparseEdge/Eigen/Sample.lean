module

public import Mathlib.Probability.Moments.Variance
public import SparseEdge.Eigen.Tight
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # From values at points to integrals

Let Y_n(w) be bounded random fields on a probability space (W, ν). If averages of Y_n over any finitely many points have
the same limits in law as those of Y'_n, then so have the integrals ∫ Y_n dν. Proof: the average over M independent
points of law ν has mean ∫ Y_n dν and variance O(1/M), uniformly in n (`sample_variance`). So the expectation of a
Lipschitz function of ∫ Y_n dν is the average over the M points of expectations which only see the values there, up to
O(M^(-1/2)). No moments or density of polynomials are needed. `mean_close` compares the means of two random variables
which are close outside of a small event. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen

/-- Two bounded random variables which are close outside of a small event have close means. -/
lemma mean_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (mX : Measurable X) (mY : Measurable Y) {B δ : ℝ} (hδ : 0 ≤ δ) (hX : ∀ ω, |X ω| ≤ B) (hY : ∀ ω, |Y ω| ≤ B)
      {s : Set Ω}
    (h : ∀ ω ∉ s, |X ω-Y ω| ≤ δ) : |∫ ω, X ω ∂P-∫ ω, Y ω ∂P| ≤ δ+2*B*P.real s := by
  have iX : Integrable X P := Integrable.of_bound mX.aestronglyMeasurable B (.of_forall hX)
  have iY : Integrable Y P := Integrable.of_bound mY.aestronglyMeasurable B (.of_forall hY)
  let t := toMeasurable P s
  have mt : MeasurableSet t := measurableSet_toMeasurable P s
  have ii : Integrable (t.indicator fun _ => 2*B) P := (integrable_const _).indicator mt
  rw [← integral_sub iX iY]
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ ω, (δ+t.indicator (fun _ => 2*B) ω) ∂P := by
        refine integral_mono (iX.sub iY).abs ((integrable_const _).add ii) fun ω => ?_
        have B0 : 0 ≤ B := (abs_nonneg _).trans (hX ω)
        by_cases hω : ω ∈ t
        · rw [indicator_of_mem hω]
          exact ((abs_sub _ _).trans (add_le_add (hX ω) (hY ω))).trans (by linarith)
        · rw [indicator_of_notMem hω, add_zero]
          exact h ω fun c => hω (subset_toMeasurable P s c)
    _ = _ := by
        rw [integral_add (integrable_const _) ii, integral_indicator_const _ mt, measureReal_def (s := t),
          measure_toMeasurable]
        simp [measureReal_def, mul_comm]

section sample
variable {W : Type*} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]

/-- The average of independent samples is close to the mean. -/
lemma sample_variance {Y : W → ℝ} (mY : Measurable Y) {C : ℝ} (hC : ∀ w, |Y w| ≤ C) {M : ℕ} (hM : 0 < M) :
    ∫ w, |(∑ i, Y (w i))/M-∫ x, Y x ∂ν| ∂Measure.pi (fun _ : Fin M => ν) ≤ C/√M := by
  obtain ⟨w₀⟩ : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero ν (Measure.eq_zero_of_isEmpty ν)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC w₀)
  have lY : MemLp Y 2 ν := MemLp.of_bound mY.aestronglyMeasurable C (.of_forall hC)
  set Q := Measure.pi fun _ : Fin M => ν
  set A : (Fin M → W) → ℝ := fun w => (∑ i, Y (w i))/M with hA
  have mA : Measurable A := by fun_prop
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have bA (w) : |A w| ≤ C := by
    rw [hA, abs_div, abs_of_pos M0, div_le_iff₀ M0]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC (w i)).trans_eq (by simp [mul_comm]))
  have lA : MemLp A 2 Q := MemLp.of_bound mA.aestronglyMeasurable C (.of_forall bA)
  have mean : ∫ w, A w ∂Q = ∫ x, Y x ∂ν := by
    rw [hA, integral_div, integral_finsetSum _ fun i _ => ?_]
    · have (i : Fin M) : ∫ w, Y (w i) ∂Q = ∫ x, Y x ∂ν :=
        integral_comp_eval (μ := fun _ : Fin M => ν) (i := i) mY.aestronglyMeasurable
      simp only [this]
      simp; field_simp
    · exact Integrable.of_bound (mY.comp (measurable_pi_apply i)).aestronglyMeasurable C (.of_forall fun w => hC (w i))
  have var : ProbabilityTheory.variance A Q ≤ C^2/M := by
    have e : A = fun w => (M:ℝ)⁻¹*(∑ i, fun w : Fin M → W => Y (w i)) w := by
      funext w; simp [hA, div_eq_inv_mul]
    rw [e, ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_sum_pi (X := fun _ => Y) fun _ => lY]
    have v : ProbabilityTheory.variance Y ν ≤ C^2 := by
      refine (ProbabilityTheory.variance_le_expectation_sq mY.aestronglyMeasurable).trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (C^2))
        (.of_forall fun w => ?_)).trans
        (by simp)
      exact sq_le_sq' (abs_le.1 (hC w)).1 (abs_le.1 (hC w)).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ (M:ℝ)⁻¹^2*(M*C^2) := by gcongr
      _ = _ := by field_simp
  have d2 : ProbabilityTheory.variance A Q = ∫ w, (A w-∫ x, Y x ∂ν)^2 ∂Q := by
    rw [ProbabilityTheory.variance_eq_integral mA.aemeasurable, mean]
  have cs : (∫ w, |A w-∫ x, Y x ∂ν| ∂Q)^2 ≤ ∫ w, (A w-∫ x, Y x ∂ν)^2 ∂Q := by
    have l : MemLp (fun w => |A w-∫ x, Y x ∂ν|) 2 Q := (lA.sub (memLp_const _)).abs
    have := ProbabilityTheory.variance_nonneg (fun w => |A w-∫ x, Y x ∂ν|) Q
    rw [ProbabilityTheory.variance_eq_sub l] at this
    simpa using this
  rw [← d2] at cs
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [div_pow, Real.sq_sqrt M0.le]
  exact cs.trans var

end sample

section merge
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] {m : ℕ}

omit [MetricSpace E] [BorelSpace E] in
lemma measurable_sample {Ω : Type*} [MeasurableSpace Ω] {Θ : Ω → E} (mΘ : Measurable Θ) {Y : Fin m → Ω → W → ℝ}
    (mY : ∀ j, Measurable fun p : Ω × W => Y j p.1 p.2) (M : ℕ) :
    Measurable fun p : Ω × (Fin M → W) => (Θ p.1, fun j => (∑ i, Y j p.1 (p.2 i))/(M:ℝ)) := by
  refine (mΘ.comp measurable_fst).prodMk (Measurable.of_eval fun j =>
    (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _)
  have : Measurable fun p : Ω × (Fin M → W) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact (mY j).comp this

lemma bcf_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Type*} [TopologicalSpace G] (F : G →ᵇ ℝ) (g : Ω → G) : ‖∫ ω, F (g ω) ∂P‖ ≤ ‖F‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall fun ω => F.norm_coe_le_norm (g ω))

lemma measurable_sample_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → E}
    (mΘ : Measurable Θ) {Y : Fin m → Ω → W → ℝ} (mY : ∀ j, Measurable fun p : Ω × W => Y j p.1 p.2)
    (F : E × (Fin m → ℝ) →ᵇ ℝ) (M : ℕ) :
    StronglyMeasurable fun w : Fin M → W => ∫ ω, F (Θ ω, fun j => (∑ i, Y j ω (w i))/M) ∂P :=
  (F.continuous.measurable.comp ((measurable_sample mΘ mY M).comp
    measurable_swap)).stronglyMeasurable.integral_prod_right'

/-- The expectation of a Lipschitz function of an integral, by sampling. -/
lemma sample_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → E}
    (mΘ : Measurable Θ) {Y : Fin m → Ω → W → ℝ} (mY : ∀ j, Measurable fun p : Ω × W => Y j p.1 p.2) {C : ℝ}
    (hC : ∀ j ω w, |Y j ω w| ≤ C) (F : E × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) {M : ℕ}
      (hM : 0 < M) :
    |∫ ω, F (Θ ω, fun j => ∫ w, Y j ω w ∂ν) ∂P-
      ∫ w, (∫ ω, F (Θ ω, fun j => (∑ i, Y j ω (w i))/M) ∂P) ∂Measure.pi (fun _ : Fin M => ν)| ≤ L*(m*(C/√M)) := by
  set Q := Measure.pi fun _ : Fin M => ν
  have mU : Measurable fun ω => (Θ ω, fun j => ∫ w, Y j ω w ∂ν) :=
    mΘ.prodMk (Measurable.of_eval fun j => ((mY j).stronglyMeasurable.integral_prod_right').measurable)
  have mV := measurable_sample mΘ mY M
  have mF := F.continuous.measurable
  have iV : Integrable (fun p : Ω × (Fin M → W) => F (Θ p.1, fun j => (∑ i, Y j p.1 (p.2 i))/M)) (P.prod Q) :=
    Integrable.of_bound (mF.comp mV).aestronglyMeasurable ‖F‖ (.of_forall fun p => F.norm_coe_le_norm _)
  have iU : Integrable (fun ω => F (Θ ω, fun j => ∫ w, Y j ω w ∂ν)) P :=
    Integrable.of_bound (mF.comp mU).aestronglyMeasurable ‖F‖ (.of_forall fun p => F.norm_coe_le_norm _)
  have sw := integral_integral_swap (μ := P) (ν := Q)
    (f := fun ω (w : Fin M → W) => F (Θ ω, fun j => (∑ i, Y j ω (w i))/M)) iV
  rw [← sw, ← integral_sub iU iV.integral_prod_left]
  refine (abs_integral_le_integral_abs).trans ?_
  have one (ω) : |F (Θ ω, fun j => ∫ w, Y j ω w ∂ν)-∫ w, F (Θ ω, fun j => (∑ i, Y j ω (w i))/M) ∂Q| ≤ L*(m*(C/√M)) := by
    have mYω (j) : Measurable (Y j ω) := (mY j).comp measurable_prodMk_left
    have iv : Integrable (fun w => F (Θ ω, fun j => (∑ i, Y j ω (w i))/M)) Q :=
      Integrable.of_bound (mF.comp (mV.comp measurable_prodMk_left)).aestronglyMeasurable ‖F‖
        (.of_forall fun p => F.norm_coe_le_norm _)
    have ia (j) : Integrable (fun w => |(∑ i, Y j ω (w i))/M-∫ x, Y j ω x ∂ν|) Q := by
      have : Integrable (fun w => ∑ i, Y j ω (w i)) Q := integrable_finsetSum _ fun i _ =>
        Integrable.of_bound ((mYω j).comp (measurable_pi_apply i)).aestronglyMeasurable C (.of_forall fun w => hC j ω _)
      exact ((this.div_const _).sub (integrable_const _)).abs
    have c : F (Θ ω, fun j => ∫ w, Y j ω w ∂ν) = ∫ _, F (Θ ω, fun j => ∫ w, Y j ω w ∂ν) ∂Q := by simp
    rw [c, ← integral_sub (integrable_const _) iv]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ w, L*∑ j, |(∑ i, Y j ω (w i))/M-∫ x, Y j ω x ∂ν| ∂Q := by
          refine integral_mono ((integrable_const _).sub iv).abs ((integrable_finsetSum _ fun j _ => ia j).const_mul _)
            fun w => ?_
          have := hF.dist_le_mul (Θ ω, fun j => ∫ w, Y j ω w ∂ν) (Θ ω, fun j => (∑ i, Y j ω (w i))/M)
          rw [Real.dist_eq] at this
          refine this.trans ?_
          gcongr
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j => ?_
          rw [Real.dist_eq, abs_sub_comm]
          exact Finset.single_le_sum (f := fun j => |(∑ i, Y j ω (w i))/M-∫ x, Y j ω x ∂ν|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => ia j]
          gcongr
          exact (Finset.sum_le_sum fun j _ => sample_variance ν (mYω j) (hC j ω) hM).trans_eq (by simp)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) (.of_forall one)).trans ?_
  simp

variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]

/-- Bounded fields whose averages over finitely many points have the same limits have integrals with the same limits. -/
theorem sample_merge {Θ : ∀ n, Ω n → E} {Θ' : ∀ n, Ω' n → E} (mΘ : ∀ n, Measurable (Θ n)) (mΘ' : ∀ n, Measurable (Θ' n))
    {Y : ∀ n, Fin m → Ω n → W → ℝ} {Y' : ∀ n, Fin m → Ω' n → W → ℝ}
    (mY : ∀ n j, Measurable fun p : Ω n × W => Y n j p.1 p.2)
      (mY' : ∀ n j, Measurable fun p : Ω' n × W => Y' n j p.1 p.2)
    {C : ℝ} (hC : ∀ n j ω w, |Y n j ω w| ≤ C) (hC' : ∀ n j ω w, |Y' n j ω w| ≤ C)
    (F : E × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F)
    (h : ∀ (M : ℕ) (w : Fin M → W), Tendsto (fun n => ∫ ω, F (Θ n ω, fun j => (∑ i, Y n j ω (w i))/M) ∂P n-
      ∫ ω, F (Θ' n ω, fun j => (∑ i, Y' n j ω (w i))/M) ∂P' n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, F (Θ n ω, fun j => ∫ w, Y n j ω w ∂ν) ∂P n-
      ∫ ω, F (Θ' n ω, fun j => ∫ w, Y' n j ω w ∂ν) ∂P' n) atTop (𝓝 0) := by
  have small : Tendsto (fun M : ℕ => (L:ℝ)*(m*(C/√M))) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℕ => C/√M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (this.const_mul (m:ℝ)).const_mul (L:ℝ)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM, M0⟩ := ((small.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and (eventually_gt_atTop 0)).exists
  set Q := Measure.pi fun _ : Fin M => ν
  have lim : Tendsto (fun n => ∫ w, (∫ ω, F (Θ n ω, fun j => (∑ i, Y n j ω (w i))/M) ∂P n-
      ∫ ω, F (Θ' n ω, fun j => (∑ i, Y' n j ω (w i))/M) ∂P' n) ∂Q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Q) (F := fun n w =>
      ∫ ω, F (Θ n ω, fun j => (∑ i, Y n j ω (w i))/M) ∂P n-∫ ω, F (Θ' n ω, fun j => (∑ i, Y' n j ω (w i))/M) ∂P' n)
      (f := fun _ => 0) (fun _ => ‖F‖+‖F‖)
      (fun n => ((measurable_sample_integral (P := P n) (mΘ n) (mY n) F M).sub
        (measurable_sample_integral (P := P' n) (mΘ' n) (mY' n) F M)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun w => (norm_sub_le _ _).trans (add_le_add (bcf_integral_le F _) (bcf_integral_le F _)))
        (.of_forall fun w => h M w)
    simpa using this
  filter_upwards [Metric.tendsto_nhds.1 lim (ε/3) (by positivity)] with n hn
  have a := sample_close ν (P := P n) (mΘ n) (mY n) (hC n) F hF M0
  have b := sample_close ν (P := P' n) (mΘ' n) (mY' n) (hC' n) F hF M0
  rw [integral_sub (Integrable.of_bound (measurable_sample_integral (P := P n) (mΘ n) (mY n) F
    M).aestronglyMeasurable ‖F‖ (.of_forall fun w => bcf_integral_le F _))
    (Integrable.of_bound (measurable_sample_integral (P := P' n) (mΘ' n) (mY' n) F M).aestronglyMeasurable ‖F‖
      (.of_forall fun w => bcf_integral_le F _))] at hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  rw [abs_lt] at hn ⊢
  rw [abs_le] at a b
  constructor <;> linarith [hn.1, hn.2, a.1, a.2, b.1, b.2]

end merge
end SparseEdge.Eigen
