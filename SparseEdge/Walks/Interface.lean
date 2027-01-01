module

public import SparseEdge.Rate.Microscopic
public import SparseEdge.Walks.Statistic

@[expose] public section


/-! # The two estimates behind the limit with walk counts

The limit with walk counts uses the entrance law at T = n^(1/16).
Two estimates involve the walk statistic.

* `WalkBalance` is the refined identity for the traces of the thinned matrix and the walk statistic
  (`Drift.Sparse` with the statistic exchanged). The factor 1/√d in front of the derivative in the
  statistic becomes `walkVar d k`.
* `WalkReplacement` is the replacement of the removed edges by Gaussian noise in the presence of the score and the walk
  statistic (using `Replace.replacement_of_trace_weight`). -/
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Process SingularValues Resolvent

variable {Γ : Type*} [Fintype Γ]

/-- All traces at one sample of the thinned matrix, with the walk statistic. -/
def walkSample (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (k n : ℕ) (A : Sample n) : Pt (Idx Γ) :=
  ((sampleAt d T a z n A).1, walkStat d (tilt d (T n) n) k A)

/-- The estimates for the thinned matrix at one size, with the walk statistic. -/
structure WalkBalance [DecidableEq Γ] (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) (e D : ℕ → ℝ) (k n : ℕ) :
    Prop where
  small : 0 ≤ e n ∧ e n ≤ 1
  crude : 1 ≤ D n
  trace : (tiltedLaw d T n).real {A | ¬ Inner d T a z n A} ≤ e n
  identity : ∃ Om, Identity (tiltedLaw d T n) (walkSample d T a z k n) wd (fun α => o α.1 n) prim (T n)
    (d/(d-1)) (1/(d-1)) (walkVar d k) (e n) (D n) Om

/-- For tests of the counts at finitely many widths and of the walk statistic, the sparse mean agrees in the limit
with the mean over the thinned matrix, where the counts are averaged over a Gaussian matrix of variance T. -/
def WalkReplacement (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (Z : Γ → Noise) (k : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ), Good η F g → ∀ h : ℝ → ℝ, Flat h →
    Tendsto (fun n =>
      (∫ w, g (walkStat d (d/n) k w)*(h (score d (d/n) w)*∏ r, F r (fun j => reg (η j) (((a n : ℂ)⁻¹) • shifted d (z r n) w)))
        ∂bernoulliMatrix n (edgeProb d.toNNReal n)) -
      ∫ w, g (walkStat d (tilt d (T n) n) k w)*(h (S d T n w)*∏ r, smoothMean (Z r) η (F r) (tiltedQ d (T n) (z r n) w) (a n) (T n))
        ∂tiltedLaw d T n) atTop (𝓝 0)

/-- The configurations at all shifts together with the growth rate of the number of walks. -/
def walkState (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (k n : ℕ) (w : Sample n) : State Γ :=
  (fun r => cloud (scaled d a z n r w), growth d k w)

end SparseEdge.Walks
