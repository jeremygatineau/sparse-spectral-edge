module

public import SparseEdge.Prediction.Main
public import SparseEdge.Prediction.PredictPower
public import SparseEdge.Prediction.RefreshFixed

@[expose] public section


/-! # Singular value counts and a fixed refresh

The setting is that of `Main`. A `Statistic` is a view of the windows, or the number of singular values at a deterministic
shift z + w/√n, smoothed at a fixed width. The statements are in `SplitsStatement`.

* `statistic_prediction`, `statistic_moments`: the prediction from the retained graph for tests of countably many
  statistics, in particular of singular value counts.
* `statistic_powers`: for smooth tests of finitely many counts and removal times n^θ, 0 < θ < 1/8, the conditional mean,
  the mean over added Gaussian noise and the mean after a refresh agree.
* `window_refresh`, `statistic_refresh`: the mean after a refresh with a fixed retention is a function of the path sums.

In `statistic_prediction`, `statistic_moments` and `statistic_refresh` a test is bounded, measurable, and continuous at almost
every limiting value. In `window_refresh` it is as in `edge_prediction`. -/
open MeasureTheory
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open Assembly Bulk.JointEdge Bulk.EdgeMarks

variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ}

/-- **Fixed refresh for a test of the windows**, with the hypotheses of `edge_prediction`. -/
theorem window_refresh (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) {J : Type} [Countable J] {a : J → Γ}
    {q : J → View} (ok : ∀ j, ViewFits (v (a j)) (q j)) {Y : (J → ℝ) → ℝ} (mY : Measurable Y) {B : ℝ}
    (hB : ∀ y, |Y y| ≤ B) (cY : ∀ᵐ x ∂experiment d v D,
      ContinuousWithinAt Y (attainable d v z a q) (readAll d a q x.1.1 x.2)) :
    RefreshForecast d (fun n A => Y (observe d z a q n A)) (forecast d v D a q Y) :=
  refresh_windows (fun ι _ => successive_splits hd dir D ι) (critical_completions hd dir D (Fin 1)) hd ok mY hB cY

section statistics
variable {J : Type} [Countable J] {a : J → Γ} {s : J → Statistic} {Y : (J → ℝ) → ℝ} {B : ℝ}

/-- **Prediction for a test of countably many statistics**, for example of singular value counts. -/
theorem statistic_prediction (hd : 1 < (d:ℝ)) (dir : Directions v z) (ok : ∀ j, (s j).Fits (v (a j))) (mY : Measurable Y)
    (hB : ∀ y, |Y y| ≤ B) (cY : ∀ᵐ x ∂Limit.pairLaw d,
      ∀ᵐ y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (J → ℝ)), ContinuousAt Y y) :
    Predicts d (fun n A => Y fun j => (s j).graph d z (a j) n A) (testMean d v a s Y) (testSpread d v a s Y)
      (testOverlap d v a s Y) :=
  count_prediction (D := disks_exist.some) (fun ι _ => successive_splits hd dir _ ι) ok hd mY hB cY

/-- **Fixed refresh for a test of countably many statistics.** -/
theorem statistic_refresh (hd : 1 < (d:ℝ)) (dir : Directions v z) (ok : ∀ j, (s j).Fits (v (a j))) (mY : Measurable Y)
    (hB : ∀ y, |Y y| ≤ B) (cY : ∀ᵐ x ∂Limit.pairLaw d,
      ∀ᵐ y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (J → ℝ)), ContinuousAt Y y) :
    RefreshForecast d (fun n A => Y fun j => (s j).graph d z (a j) n A) (testMean d v a s Y) :=
  count_refresh (D := disks_exist.some) (fun ι _ => successive_splits hd dir _ ι) ok hd mY hB cY

end statistics

/-- **Mixed moments** of the conditional means of finitely many tests of countably many statistics each. -/
theorem statistic_moments (hd : 1 < (d:ℝ)) (dir : Directions v z) {K : Type} [Fintype K] {J : K → Type}
    [∀ k, Countable (J k)] {a : ∀ k, J k → Γ} {s : ∀ k, J k → Statistic} (ok : ∀ k j, (s k j).Fits (v (a k j)))
    {Y : ∀ k, (J k → ℝ) → ℝ} {B : ℝ} (mY : ∀ k, Measurable (Y k)) (hB : ∀ k y, |Y k y| ≤ B)
    (cY : ∀ k, ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v (a k) (s k) (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 :
      Measure (J k → ℝ)), ContinuousAt (Y k) y) :
    PredictsMoments d (fun k n A => Y k fun j => (s k j).graph d z (a k j) n A) (testMoment d v a s Y) :=
  count_moments (D := disks_exist.some) (fun ι _ => successive_splits hd dir _ ι) hd ok mY hB cY

/-- **Three means at a power of n**, for a smooth compactly supported test of finitely many singular value counts. -/
theorem statistic_powers {I : Type} [Fintype I] (hd : 1 < (d:ℝ)) (dir : Directions v z) (a : I → Γ) (w : I → ℂ) (κ : I → ℝ)
    (pos : ∀ i, 0 < κ i) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    PowerForecast d v z a w κ pos F :=
  power_forecast (D := disks_exist.some) (fun ι _ => successive_splits hd dir _ ι) hd dir a w κ pos hF hs

end SparseEdge.Prediction
