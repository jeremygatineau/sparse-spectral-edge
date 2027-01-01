module

public import SparseEdge.Prediction.SplitsTreeRoot
public import SparseEdge.Prediction.WindowsGaussian

@[expose] public section


/-! # Consequences of the theorem on successive splits

The convergence of the completions without the graph at the root (`Splits.leaves`), also if all separate at one time
(`Splits.common_leaves`), and the law of the views at the graph's own center, which does not depend on the score
(`splitLimit_own`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Perron

variable {Γ ι : Type} [Fintype Γ] [Fintype ι] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}

lemma scaled_commonSplits {ι : Type*} (d : ℝ) (h : ℝ≥0∞) :
    (fun i j : ι => scaled d (commonSplits h i j)) = commonSplits (scaled d h) := by
  funext i j
  unfold commonSplits scaled
  split_ifs <;> simp

/-- **The completions without the root.** They have split times h_n → H, h_n ≤ n^(1/16). -/
theorem Splits.leaves (S : Splits (ι := ι) d v z D) {J : Type} [Countable J] (a : J → Γ) (s : J → Statistic) (k : J → ι)
    (ok : ∀ j, (s j).Fits (v (a j))) (h : ℕ → ι → ι → ℝ≥0∞) (H : ι → ι → ℝ≥0∞) (split : ∀ n, SplitTimes (h n))
    (lim : Tendsto h atTop (𝓝 H)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (MicroLaw.Closing.time n))
    (F : (ι → Score × (ℕ → ℝ)) × (J → ℝ) →ᵇ ℝ) : Tendsto (fun n => ∫ ω, F
        (fun i => ((perron d (splitCopy i ω), graphScore d n (splitCopy i ω)), pathCoord d n (splitCopy i ω)),
          fun j => (s j).graph d z (a j) n (splitCopy (k j) ω)) ∂splitsLaw d (h n) n) atTop
      (𝓝 (∫ x, ∫ y, F (fun _ => (pathScore d x, x), y)
        ∂(splitLimit d v a s k (fun i j => scaled d (H i j)) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d)) := by
  have t := S.completions a s k ok h H split lim le (F.compContinuous ⟨Prod.snd, continuous_snd⟩)
  refine t.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  let f (X : ι → Sample n) : ℝ := F (fun i => leafPaths d n (X i), fun j => (s j).graph d z (a j) n (X (k j)))
  have e := congrArg (fun μ => ∫ X, f X ∂μ) (splits_root hn (split n) (le n))
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable] at e
  exact e.symm

/-- **Completions which all separate at one time** h_n → H, h_n ≤ n^(1/16). -/
theorem Splits.common_leaves (S : Splits (ι := ι) d v z D) {J : Type} [Countable J] (a : J → Γ) (s : J → Statistic) (k : J → ι)
    (ok : ∀ j, (s j).Fits (v (a j))) {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (lim : Tendsto h atTop (𝓝 H))
    (le : ∀ n, h n ≤ ENNReal.ofReal (MicroLaw.Closing.time n)) (F : (ι → Score × (ℕ → ℝ)) × (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (fun i => leafPaths d n (completion i ω), fun j => (s j).graph d z (a j) n (completion (k j) ω))
        ∂copiesLaw d (h n) ι n) atTop
      (𝓝 (∫ x, ∫ y, F (fun _ => (pathScore d x, x), y)
        ∂(splitLimit d v a s k (commonSplits (scaled d H)) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d)) := by
  have t := S.leaves a s k ok (fun n => commonSplits (h n)) (commonSplits H) (fun n => commonSplits_tree _)
    (commonSplits_tendsto lim) (fun n i j => by unfold commonSplits; split_ifs <;> [exact zero_le; exact le n]) F
  rw [scaled_commonSplits] at t
  refine t.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  let f (X : ι → Sample n) : ℝ := F (fun i => leafPaths d n (X i), fun j => (s j).graph d z (a j) n (X (k j)))
  have e := congrArg (fun μ => ∫ X, f X ∂μ)
    (splits_common hn (commonSplits_tree (ι := ι) (h n)) fun _ _ => commonSplits_ne _)
  rwa [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable] at e

/-- **Views at the graph's own center do not depend on the score.** So in the limit the windows at their own centers are
independent of the path sums. -/
theorem splitLimit_own (S : Splits (ι := ι) d v z D) {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι)
    (ok : ∀ j, ViewFits (v (a j)) (q j)) (own : ∀ j, OwnView (q j)) {τ : ι → ι → ℝ≥0∞} (T : SplitTimes τ) (p p' : ℝ) :
    splitLimit d v a (fun j => .view (q j)) k τ p = splitLimit d v a (fun j => .view (q j)) k τ p' := by
  obtain ⟨μ, h⟩ := S.windows τ T
  refine Subtype.ext ((h a q k ok p).trans (Eq.trans ?_ (h a q k ok p').symm))
  congr 1
  exact funext fun x => funext fun j => own_read (own j) d p p' _

end SparseEdge.Prediction
