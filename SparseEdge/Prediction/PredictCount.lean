module

public import SparseEdge.Prediction.Predict
public import SparseEdge.Prediction.PredictOverlap
public import SparseEdge.Prediction.PathJoint
public import SparseEdge.Prediction.SplitsStatLeaves
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section


/-! # Prediction for tests of finitely or countably many statistics

Let Y be a bounded test of the statistics, for example of singular value counts at deterministic shifts, which is continuous
at almost every limiting reading. By the theorem on successive splits the path sums and the statistics of completions which
separate at one time converge jointly (`common_limit`, `common_mean`). So the mean product of two residuals converges to
`testOverlap`, and the prediction theorem holds for Y (`count_prediction`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent SingularValues MicroLaw MicroLaw.Drift Assembly Perron
open MicroLaw.Closing (time time_large)

variable {Γ J : Type} [Fintype Γ] [Countable J] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}

section common
variable (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) {ι : Type} [Fintype ι] {a : J → Γ} {s : J → Statistic}
  (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j)))

/-- The two scores and the statistics of copies which separate at the time t. -/
def commonExperiment (t : ℝ≥0∞) : Measure (Score × (J → ℝ)) :=
  (Limit.pairLaw d) ⊗ₘ (splitKernel (S ι) a s k ok (commonSplits_tree t)).comap Prod.fst measurable_fst

instance (t : ℝ≥0∞) : IsProbabilityMeasure (commonExperiment S k ok t) := by unfold commonExperiment; infer_instance

private lemma commonExperiment_mean (t : ℝ≥0∞) {f : Score × (J → ℝ) → ℝ} (mf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂commonExperiment S k ok t =
      ∫ x, ∫ y, f (x, y) ∂(splitLimit d v a s k (commonSplits t) x.1 : Measure (J → ℝ)) ∂Limit.pairLaw d :=
  Measure.integral_compProd (.of_bound mf.aestronglyMeasurable C (.of_forall hC))

/-- **The path sums and the statistics of the completions** converge jointly for split times h_n ≤ n^(1/16). -/
theorem common_limit (hd : 1 < (d:ℝ)) {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hh : Tendsto h atTop (𝓝 H))
    (early : ∀ n, h n ≤ ENNReal.ofReal (time n)) :
    TendstoInDistribution (fun n (ω : Sample n × (ι → Sample n)) =>
        (fun i => pathSum d 0 n (completion i ω), fun j => (s j).graph d z (a j) n (completion (k j) ω))) atTop
      (fun x => (fun _ => x.1.1, x.2)) (fun n => copiesLaw d (h n) ι n) (commonExperiment S k ok (scaled d H)) := by
  have mL : Measurable fun x : Score × (J → ℝ) => ((fun _ => x.1.1 : ι → ℝ), x.2) := by fun_prop
  have T : TendstoInDistribution (fun n (ω : Sample n × (ι → Sample n)) =>
      (fun i => perron d (completion i ω), fun j => (s j).graph d z (a j) n (completion (k j) ω))) atTop
      (fun x => (fun _ => x.1.1, x.2)) (fun n => copiesLaw d (h n) ι n) (commonExperiment S k ok (scaled d H)) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ => Measurable.of_discrete.aemeasurable)
      mL.aemeasurable).2 fun f => ?_
    have mf : Measurable fun x : Score × (J → ℝ) => f (fun _ => x.1.1, x.2) := f.continuous.measurable.comp mL
    have value : ∫ x, f (fun _ => x.1.1, x.2) ∂commonExperiment S k ok (scaled d H) = ∫ x, ∫ y, f (fun _ => (pathScore d x).1, y)
        ∂(splitLimit d v a s k (commonSplits (scaled d H)) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d := by
      rw [commonExperiment_mean S k ok _ mf fun x => f.norm_coe_le_norm _, ← pathScore_law hd]
      refine integral_map (φ := pathScore d) pathScore_measurable.aemeasurable (f := fun x : Score => ∫ y, f (fun _ => x.1, y)
        ∂(splitLimit d v a s k (commonSplits (scaled d H)) x.1 : Measure (J → ℝ))) ?_
      exact (mf.stronglyMeasurable.integral_kernel_prod_right' (κ := (splitKernel (S ι) a s k ok
        (commonSplits_tree (scaled d H))).comap Prod.fst measurable_fst)).aestronglyMeasurable
    exact value ▸ (S ι).common_leaves a s k ok hh early (f.compContinuous ⟨fun x => (fun i => (x.1 i).1.1, x.2), by fun_prop⟩)
  exact law_change_first (U := fun n ω i => perron d (completion i ω)) (U' := fun n ω i => pathSum d 0 n (completion i ω))
    (V := fun n ω j => (s j).graph d z (a j) n (completion (k j) ω)) T (fun _ => .of_discrete) (fun _ => .of_discrete)
    (fun _ => .of_discrete) mL (path_perron hd h)

include S ok in
/-- **The mean of a bounded function of the path sums and the statistics of the completions**, for h_n → H < ∞. The
function is continuous at almost every limiting value. -/
theorem common_mean (hd : 1 < (d:ℝ)) {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (fin : H ≠ ∞) (hh : Tendsto h atTop (𝓝 H))
    {f : (ι → ℝ) × (J → ℝ) → ℝ} (mf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (cf : ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v a s k (commonSplits (scaled d H)) x.1 : Measure (J → ℝ)),
      ContinuousAt f (fun _ => x.1, y)) :
    Tendsto (fun n => ∫ ω, f (fun i => pathSum d 0 n (completion i ω), fun j => (s j).graph d z (a j) n (completion (k j) ω))
      ∂copiesLaw d (h n) ι n) atTop
      (𝓝 (∫ x, ∫ y, f (fun _ => x.1, y) ∂(splitLimit d v a s k (commonSplits (scaled d H)) x.1 : Measure (J → ℝ))
        ∂Limit.pairLaw d)) := by
  have big : Tendsto (fun n => ENNReal.ofReal (time n)) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp time_large
  have e : (fun n => min (h n) (ENNReal.ofReal (time n))) =ᶠ[atTop] h := by
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_top_iff_ne_top.2 fin)
    filter_upwards [hh.eventually (gt_mem_nhds hb), big.eventually (lt_mem_nhds hb')] with n h1 h2
    exact min_eq_left (h1.trans h2).le
  have mL : Measurable fun x : Score × (J → ℝ) => ((fun _ => x.1.1 : ι → ℝ), x.2) := by fun_prop
  have key := law_mean (common_limit S k ok hd (hh.congr' e.symm) fun n => min_le_right _ _) mf hC
    ((Measure.ae_compProd_iff (mL (measurableSet_of_continuousAt f))).2 cf)
  have value := commonExperiment_mean S k ok (scaled d H) (mf.comp mL) fun _ => hC _
  simp only [Function.comp_apply] at value
  rw [value] at key
  refine key.congr' ?_
  filter_upwards [e] with n hn
  rw [hn]

end common

variable (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) {a : J → Γ} {s : J → Statistic}
  (ok : ∀ j, (s j).Fits (v (a j)))

include S ok in
/-- **Prediction for a test of countably many statistics**, views of the windows and singular value counts at the
deterministic shifts. The test is bounded, measurable and continuous at almost every limiting reading. -/
theorem count_prediction (hd : 1 < (d:ℝ)) {Y : (J → ℝ) → ℝ} {B : ℝ} (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
    (cY : ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (J → ℝ)),
      ContinuousAt Y y) :
    Predicts d (fun n A => Y fun j => (s j).graph d z (a j) n A) (testMean d v a s Y) (testSpread d v a s Y)
      (testOverlap d v a s Y) := by
  have mQ : Measurable (testMean d v a s Y) := testMean_measurable S ok mY
  have cQ := testMean_continuousAt S ok mY hB cY
  rw [← testOverlap_zero S ok mY]
  refine predicts_of_pairs hd (fun _ _ => hB _) mQ (testMean_bound hB) cQ (testOverlap_continuous S ok mY hB cY hd)
    (testOverlap_top S ok mY hB) fun h hh => ?_
  let f (u : (Fin 2 → ℝ) × (Fin 2 × J → ℝ)) : ℝ := ∏ i : Fin 2, (Y (fun j => u.2 (i, j))-testMean d v a s Y (u.1 i))
  have mf : Measurable f := Finset.measurable_fun_prod _ fun i _ => (mY.comp (by fun_prop)).sub (mQ.comp (by fun_prop))
  have bf u : |f u| ≤ (B+B)^2 :=
    (prod_bound fun _ => (abs_sub _ _).trans (add_le_add (hB _) (testMean_bound hB _))).trans_eq (by simp)
  have key := common_mean S (Prod.fst : Fin 2 × J → Fin 2) (a := fun q => a q.2) (s := fun q => s q.2) (fun q => ok q.2) hd hh
    tendsto_const_nhds mf bf ?_
  · simp only [← twoSplits_eq] at key
    exact key
  · filter_upwards [cY, cQ] with x hx hx'
    have good := ae_all_iff.2 fun i : Fin 2 => common_ae S (a := fun q : Fin 2 × J => a q.2) (s := fun q => s q.2)
      (k := Prod.fst) (fun q => ok q.2) (scaled d h) (i := i) (f := fun j => (i, j)) (fun _ => rfl) (G := {y | ContinuousAt Y y}) hx
    filter_upwards [good] with y hy
    refine tendsto_finsetProd _ fun i _ => .sub ?_ ?_
    · have c : Continuous fun (u : (Fin 2 → ℝ) × (Fin 2 × J → ℝ)) j => u.2 (i, j) := by fun_prop
      exact (show ContinuousAt Y _ from hy i).tendsto.comp (c.tendsto (fun _ => x.1, y))
    · have c : Continuous fun u : (Fin 2 → ℝ) × (Fin 2 × J → ℝ) => u.1 i := by fun_prop
      exact hx'.tendsto.comp (c.tendsto (fun _ => x.1, y))

/-! ### Mixed moments -/

/-- **The statements on mixed moments of the prediction theorem** for finitely many functions Y_k of the graph, where m(H, e) is the
limiting mean of the product of e_k copies of each Y_k on separate completions at the time H. For h_n → H < ∞ the mixed
moments of the conditional means converge to m(H, ·). The vector of the conditional means converges in law to a probability
measure with these moments, and no other probability measure on ℝ^K has them. -/
def PredictsMoments {K : Type} [Fintype K] (d : ℝ≥0) (Y : K → ∀ n, Sample n → ℝ) (m : ℝ≥0∞ → (K → ℕ) → ℝ) : Prop :=
  ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), H ≠ ∞ → Tendsto h atTop (𝓝 H) →
    (∀ e : K → ℕ, Tendsto (fun n => ∫ B, ∏ k, condMean d (h n) n (Y k n) B^e k ∂bernoulliMatrix n (keep d (h n) n)) atTop
      (𝓝 (m H e))) ∧
    ∃ μ : ProbabilityMeasure (K → ℝ), HasMoments μ (m H) ∧ (∀ ν, HasMoments ν (m H) → ν = μ) ∧
      TendstoInDistribution (fun n B k => condMean d (h n) n (Y k n) B) atTop id
        (fun n => bernoulliMatrix n (keep d (h n) n)) (μ : Measure (K → ℝ))

/-- **Mixed moments from the means of products over separate completions.** -/
theorem moments_of_products {K : Type} [Fintype K] {d : ℝ≥0} {Y : K → ∀ n, Sample n → ℝ} {m : ℝ≥0∞ → (K → ℕ) → ℝ} {B : ℝ}
    (hB : ∀ k n A, |Y k n A| ≤ B)
    (products : ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), H ≠ ∞ → Tendsto h atTop (𝓝 H) → ∀ e : K → ℕ,
      Tendsto (fun n => ∫ ω, ∏ i : Σ k, Fin (e k), Y i.1 n (completion i ω) ∂copiesLaw d (h n) (Σ k, Fin (e k)) n) atTop
        (𝓝 (m H e))) : PredictsMoments d Y m := by
  intro h H fin hh
  have mom (e : K → ℕ) : Tendsto (fun n => ∫ B, ∏ k, condMean d (h n) n (Y k n) B^e k
      ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 (m H e)) := by
    refine (products h H fin hh e).congr fun n => ?_
    have E := completion_prod (d := d) (h := h n) (n := n) (fun _ => 1) fun (i : Σ k, Fin (e k)) => Y i.1 n
    simp only [one_mul] at E
    rw [E]
    simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨mom, law_of_moments (fun _ => .of_discrete) (fun n A k => condMean_bound (hB k n) A) mom⟩

variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Countable (J k)]

/-- The mean of the product of e_k copies of each test Y_k of the statistics, for copies which all separate at the time h.
The copies have the same score P, and the mean is also over P. -/
def testMoment (d : ℝ≥0) (v : Γ → ℂ) (a : ∀ k, J k → Γ) (s : ∀ k, J k → Statistic) (Y : ∀ k, (J k → ℝ) → ℝ) (h : ℝ≥0∞)
    (e : K → ℕ) : ℝ :=
  ∫ x, ∫ y, ∏ k, ∏ i : Fin (e k), Y k (fun j => y ⟨⟨k, i⟩, j⟩)
    ∂(splitLimit d v (fun q : Σ i : Σ k, Fin (e k), J i.1 => a q.1.1 q.2) (fun q => s q.1.1 q.2) Sigma.fst
      (commonSplits (scaled d h)) x.1 : Measure ((Σ i : Σ k, Fin (e k), J i.1) → ℝ)) ∂Limit.pairLaw d

/-- **Mixed moments for finitely many tests of countably many statistics each**, views of the windows and singular value
counts at the deterministic shifts. The tests are bounded, measurable and continuous at almost every limiting reading. -/
theorem count_moments (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (hd : 1 < (d:ℝ)) {a : ∀ k, J k → Γ}
    {s : ∀ k, J k → Statistic} (ok : ∀ k j, (s k j).Fits (v (a k j))) {Y : ∀ k, (J k → ℝ) → ℝ} {B : ℝ}
    (mY : ∀ k, Measurable (Y k)) (hB : ∀ k y, |Y k y| ≤ B)
    (cY : ∀ k, ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v (a k) (s k) (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 :
      Measure (J k → ℝ)), ContinuousAt (Y k) y) :
    PredictsMoments d (fun k n A => Y k fun j => (s k j).graph d z (a k j) n A) (testMoment d v a s Y) := by
  refine moments_of_products (fun k _ _ => hB k _) fun h H fin hh e => ?_
  let I := Σ i : Σ k, Fin (e k), J i.1
  let f (u : ((Σ k, Fin (e k)) → ℝ) × (I → ℝ)) : ℝ := ∏ i : Σ k, Fin (e k), Y i.1 fun j => u.2 ⟨i, j⟩
  have mf : Measurable f := Finset.measurable_fun_prod _ fun i _ => (mY i.1).comp (by fun_prop)
  have key := common_mean S (Sigma.fst : I → Σ k, Fin (e k)) (a := fun q => a q.1.1 q.2) (s := fun q => s q.1.1 q.2)
    (fun q => ok q.1.1 q.2) hd fin hh mf (fun u => prod_bound fun i => hB i.1 _) ?_
  · simp only [f, Fintype.prod_sigma] at key
    simpa only [testMoment, Fintype.prod_sigma] using key
  · filter_upwards [ae_all_iff.2 cY] with x hx
    have good := ae_all_iff.2 fun i : Σ k, Fin (e k) => common_ae S (a := fun q : I => a q.1.1 q.2)
      (s := fun q => s q.1.1 q.2) (k := Sigma.fst) (fun q => ok q.1.1 q.2) (scaled d H) (i := i) (f := fun j => ⟨i, j⟩)
      (fun _ => rfl) (G := {y | ContinuousAt (Y i.1) y}) (hx i.1)
    filter_upwards [good] with y hy
    refine tendsto_finsetProd _ fun i _ => ?_
    have c : Continuous fun (u : ((Σ k, Fin (e k)) → ℝ) × (I → ℝ)) j => u.2 ⟨i, j⟩ := by fun_prop
    exact (show ContinuousAt (Y i.1) _ from hy i).tendsto.comp (c.tendsto (fun _ => x.1, y))

end SparseEdge.Prediction
