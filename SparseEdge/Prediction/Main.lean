module

public import SparseEdge.Prediction.SplitsAgreeCanonical
public import SparseEdge.Prediction.SplitsAgreeGraph
public import SparseEdge.Prediction.SplitsStatMain
public import SparseEdge.Prediction.WindowsLong
public import SparseEdge.Prediction.RefreshLimit
public import SparseEdge.Prediction.ForecastWithin

@[expose] public section


/-! # Edge removal: the two theorems and successive splits

Let d > 1, let v be finitely many distinct unit numbers, no two of them conjugate, and let the unit numbers z_n tend to v,
with z_n real for all n if the limit is real (`Directions`). The limits below are for countably many statistics of the
windows (`View`), which include the overlaps of the eigenvectors at the nonreal directions.

* `successive_splits`: completions which separate at any times h_ij ≤ n^(1/16) of a tree, with limits in [0,∞]. The
  statistics converge jointly with the Perron roots, the numbers of edges and all path sums, at the root and at every
  completion. The statement is in `SplitsStatement`.
* `critical_completions`: any number of completions of the graph retained at the time h_n → h ∈ [0,∞] converge jointly.
  The limits are those of correlated Ginibre matrices at the time h/√c, c = d/(d-1). For arbitrary h_n this is from each
  graph's own radius. If h_n ≤ n^(1/16) for all n, it also holds at the deterministic center and jointly with the Perron
  roots and the numbers of edges.
* `critical_refresh`: the same for a graph and its refresh with the retention probability e^(-h_n/√n).
* `conditional_moments`: the mixed moments of conditional means given the retained graph at h_n → h < ∞, and their joint
  limit in law, which is determined by these moments.
* `edge_prediction`: the degree law of the residual of a test, and the prediction from the retained graph at each graph's
  own radius and at the deterministic center.

A test is bounded, measurable, and continuous at almost every limiting reading along the readings of graphs and of
limiting windows (`attainable`). -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
open Assembly Bulk.JointEdge Bulk.EdgeMarks

variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ}

/-- **Successive splits.** -/
theorem successive_splits (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) (ι : Type) [Fintype ι] :
    Splits (ι := ι) d v z D :=
  splits_of_agreement hd dir D (fun _ kind => split_canonical kind ι) (even_sized hd) (split_graph hd dir (even_sized hd) ι)

/-- **The limits for completions**, the case of one split time, and also of later times at each graph's own radius. -/
theorem critical_completions (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) (ι : Type) [Fintype ι] :
    Critical d v z D ι :=
  critical_of_splits (fun dir => successive_splits hd dir D ι) dir hd

/-- **The limits for a graph and its refresh.** -/
theorem critical_refresh (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) : Refreshed d v z D :=
  refreshed_of_critical (critical_completions hd dir D (Fin 2))

/-- **Prediction** for one bounded measurable test of countably many views. At almost every limiting value it is
continuous along the readings of graphs and of consistent windows (`attainable`). -/
theorem edge_prediction (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) {J : Type} [Countable J] {a : J → Γ}
    {q : J → View} (ok : ∀ j, ViewFits (v (a j)) (q j)) {Y : (J → ℝ) → ℝ} (mY : Measurable Y) {B : ℝ}
    (hB : ∀ y, |Y y| ≤ B) (cY : ∀ᵐ x ∂experiment d v D,
      ContinuousWithinAt Y (attainable d v z a q) (readAll d a q x.1.1 x.2)) : Forecast d v z D a q Y :=
  forecast_within (fun ι _ => successive_splits hd dir D ι) (critical_completions hd dir D (Fin 1)) ok
    (attainable_full a q) hd (attainable_graph a q) mY hB cY

/-- **Mixed moments of conditional means** for finitely many such tests. They converge and determine the joint limiting law. -/
theorem conditional_moments (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) {K : Type} [Fintype K] {J : K → Type}
    [∀ k, Countable (J k)] {a : ∀ k, J k → Γ} {q : ∀ k, J k → View} (ok : ∀ k j, ViewFits (v (a k j)) (q k j))
    {Y : ∀ k, (J k → ℝ) → ℝ} (mY : ∀ k, Measurable (Y k)) {B : ℝ} (hB : ∀ k y, |Y k y| ≤ B)
    (cY : ∀ k, ∀ᵐ x ∂experiment d v D, ContinuousWithinAt (Y k) (attainable d v z (a k) (q k))
      (readAll d (a k) (q k) x.1.1 x.2)) : Moments d v z D a q Y :=
  moments_within (fun ι _ => successive_splits hd dir D ι) (critical_completions hd dir D (Fin 1)) hd ok
    (fun k => attainable_graph (a k) (q k)) (fun k => attainable_full (a k) (q k)) mY hB cY

end SparseEdge.Prediction
