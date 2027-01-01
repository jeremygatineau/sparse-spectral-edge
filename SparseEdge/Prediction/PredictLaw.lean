module

public import SparseEdge.Prediction.SplitsTreeSum
public import SparseEdge.Prediction.SplitsStatCount

@[expose] public section


/-! # Subfamilies of the limiting statistics

By the theorem on successive splits the statistics of the Ginibre matrices have a limiting law `splitLimit` for all split
times and scores. The law of a subfamily of the statistics is the image of this law (`splitLimit_image`). The law of the
statistics of the copies e(i') depends only on the times at which these copies separate (`splitLimit_copies`). So the
statistics of one copy do not depend on the split times, and copies which separate at time zero are equal. The limiting
law is continuous, hence measurable, in the score (`splitKernel`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent
open MicroLaw.Closing hiding time

/-- Convergence of laws, for the identity map. -/
lemma law_id {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ℕ → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 ν)) :
    TendstoInDistribution (fun _ => id) atTop id (fun n => (μ n : Measure E)) (ν : Measure E) := by
  refine ⟨fun _ => aemeasurable_id, aemeasurable_id, ?_⟩
  simp only [Measure.map_id]
  exact h

/-! ### Measurability at a fixed size -/

variable {Γ J J' ι ι' : Type} [Fintype Γ] [Countable J] [Countable J'] [Fintype ι] [Fintype ι'] {d : ℝ≥0} {v : Γ → ℂ}
  {z : ℕ → Γ → ℂ} {D : Disks}

lemma statistic_measurable (d : ℝ) (v : ℂ) (p : ℝ) (m : ℕ) (s : Statistic) :
    Measurable fun g : space (symmetry v) m => s.ginibre d v p m g := by
  have kind := Limit.symmetry_cases v
  cases s with
  | view q => exact observe_meas kind d p m q
  | count w κ pos => exact measurable_pointCount kind _ m _

omit [Fintype Γ] [Countable J] [Countable J'] in
lemma splitRead_measurable (a : J → Γ) (s : J → Statistic) (k : J → ι) (τ : ι → ι → ℝ≥0∞) (p : ℝ) (m : ℕ) :
    Measurable (splitRead d v a s k τ p m) :=
  .of_eval fun j => (statistic_measurable d _ p m (s j)).comp ((mixed_measurable _ _).comp (measurable_pi_apply (a j)))

omit [Countable J] [Countable J'] in
/-- The law of the statistics of the copies e(i') depends only on their split times. -/
lemma splitRead_copies (a : J → Γ) (s : J → Statistic) (k : J → ι') (e : ι' → ι) {τ : ι → ι → ℝ≥0∞} (hτ : SplitTimes τ)
    (p : ℝ) (m : ℕ) : (branchNoise v ι' m).map (splitRead d v a s k (fun i i' => τ (e i) (e i')) p m) =
      (branchNoise v ι m).map (splitRead d v a s (fun j => e (k j)) τ p m) := by
  let R (x : ∀ r, ι' → space (symmetry (v r)) m) (j : J) := (s j).ginibre d (v (a j)) p m (x (a j) (k j))
  have mR : Measurable R := .of_eval fun j => (statistic_measurable d _ p m (s j)).comp
    ((measurable_pi_apply (k j)).comp (measurable_pi_apply (a j)))
  have one {ι : Type} [Fintype ι] (b : ι' → Finset ι → ℝ) :
      Measurable fun (g : ∀ r, Finset ι → space (symmetry (v r)) m) r i => mixed b i (g r) :=
    .of_eval fun r => .of_eval fun i => (mixed_measurable b i).comp (measurable_pi_apply r)
  have law {ι : Type} [Fintype ι] (b : ι' → Finset ι → ℝ) : (branchNoise v ι m).map (fun g r i => mixed b i (g r)) =
      Measure.pi fun r => (partsLaw (symmetry (v r)) (Finset ι) m).map fun g i => mixed b i g := by
    have mb (r : Γ) : Measurable fun (g : Finset ι → space (symmetry (v r)) m) i => mixed b i g :=
      .of_eval fun i => mixed_measurable b i
    have (r : Γ) := (Measure.isProbabilityMeasure_map_iff (μ := partsLaw (symmetry (v r)) (Finset ι) m)
      (mb r).aemeasurable).2 inferInstance
    exact (measurePreserving_pi _ _ fun r => (mb r).measurePreserving _).map_eq
  have rows : rowCorr (splitCoef (correlation m) fun i i' => τ (e i) (e i')) =
      rowCorr fun i => splitCoef (correlation m) τ (e i) := by
    funext i i'
    rw [rowCorr_correlation (hτ.comp e)]
    exact (rowCorr_correlation hτ m (e i) (e i')).symm
  have e₁ : splitRead d v a s k (fun i i' => τ (e i) (e i')) p m =
    R ∘ fun g r i => mixed (splitCoef (correlation m) fun i i' => τ (e i) (e i')) i (g r) := rfl
  have e₂ : splitRead d v a s (fun j => e (k j)) τ p m =
    R ∘ fun g r i => mixed (fun i => splitCoef (correlation m) τ (e i)) i (g r) := rfl
  rw [e₁, e₂, ← Measure.map_map mR (one _), ← Measure.map_map mR (one _), law, law]
  exact congrArg (fun μ => (Measure.pi μ).map R) (funext fun r => mixed_law rows)

/-! ### Subfamilies of the limit -/

variable (S : Splits (ι := ι) d v z D) (S' : Splits (ι := ι') d v z D)
include S

/-- The statistics at the sizes n = 1, 2, ... converge to the limiting law. -/
lemma splitLimit_tendsto (a : J → Γ) (s : J → Statistic) (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j))) {τ : ι → ι → ℝ≥0∞}
    (hτ : SplitTimes τ) (p : ℝ) : TendstoInDistribution (splitRead d v a s k τ p) atTop id (branchNoise v ι)
      (splitLimit d v a s k τ p : Measure (J → ℝ)) :=
  (S.ginibre a s k ok id (fun _ => τ) τ (fun _ => p) p tendsto_id (fun _ => hτ) tendsto_const_nhds tendsto_const_nhds).1

/-- **The law of a subfamily** of the statistics is the image of the law of all statistics. -/
theorem splitLimit_image (a : J → Γ) (s : J → Statistic) (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j))) {τ : ι → ι → ℝ≥0∞}
    (hτ : SplitTimes τ) (f : J' → J) (p : ℝ) :
    (splitLimit d v (fun j => a (f j)) (fun j => s (f j)) (fun j => k (f j)) τ p : Measure (J' → ℝ)) =
      (splitLimit d v a s k τ p : Measure (J → ℝ)).map fun y j => y (f j) := by
  have A := splitLimit_tendsto S (fun j => a (f j)) (fun j => s (f j)) (fun j => k (f j)) (fun j => ok (f j)) hτ p
  have B := (splitLimit_tendsto S a s k ok hτ p).continuous_comp (g := fun (y : J → ℝ) (j : J') => y (f j)) (by fun_prop)
  exact Measure.map_id.symm.trans (tendstoInDistribution_unique _ A B)

include S'
/-- **The law of the statistics of a family of copies** depends only on the times at which these copies separate. -/
theorem splitLimit_copies (a : J → Γ) (s : J → Statistic) (k : J → ι') (ok : ∀ j, (s j).Fits (v (a j))) (e : ι' → ι)
    {τ : ι → ι → ℝ≥0∞} (hτ : SplitTimes τ) (p : ℝ) :
    (splitLimit d v a s k (fun i i' => τ (e i) (e i')) p : Measure (J → ℝ)) = splitLimit d v a s (fun j => e (k j)) τ p := by
  have A := splitLimit_tendsto S' a s k ok (hτ.comp e) p
  have B := splitLimit_tendsto S a s (fun j => e (k j)) ok hτ p
  refine Measure.map_id.symm.trans ((tendstoInDistribution_unique _ A ⟨fun m => (splitRead_measurable _ _ _ _ _ _).aemeasurable,
    aemeasurable_id, B.tendsto.congr fun m => Subtype.ext (splitRead_copies a s k e hτ p m).symm⟩).trans Measure.map_id)
omit S'

/-- The limiting law is continuous in the score. -/
theorem splitLimit_continuous (a : J → Γ) (s : J → Statistic) (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j)))
    {τ : ι → ι → ℝ≥0∞} (hτ : SplitTimes τ) : Continuous (splitLimit d v a s k τ) :=
  continuous_iff_seqContinuous.2 fun _ p hp => (S.ginibre a s k ok id (fun _ => τ) τ _ p tendsto_id (fun _ => hτ)
    tendsto_const_nhds hp).2

/-- The limiting law as a kernel in the pair of scores. -/
def splitKernel (a : J → Γ) (s : J → Statistic) (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j))) {τ : ι → ι → ℝ≥0∞}
    (hτ : SplitTimes τ) : Kernel ℝ (J → ℝ) :=
  ⟨fun p => (splitLimit d v a s k τ p : Measure (J → ℝ)), MicroLaw.Process.measurable_of_weak (splitLimit_continuous S a s k ok hτ)⟩

instance (a : J → Γ) (s : J → Statistic) (k : J → ι) (ok : ∀ j, (s j).Fits (v (a j))) {τ : ι → ι → ℝ≥0∞}
    (hτ : SplitTimes τ) : IsMarkovKernel (splitKernel S a s k ok hτ) := ⟨fun p => by
  change IsProbabilityMeasure (splitLimit d v a s k τ p : Measure (J → ℝ)); infer_instance⟩

end SparseEdge.Prediction
