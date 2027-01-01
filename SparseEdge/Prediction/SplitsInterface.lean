module

public import SparseEdge.Prediction.SplitsStatement
public import SparseEdge.Prediction.ReplaceTree

@[expose] public section


/-! # Successive splits: objects shared by the steps of the proof

`splitMean` is the conditional mean of a test of the counts of all completions given the graph retained at T = n^θ, and
`gaussSplitMean` the mean of the same test for the scaled matrix of that graph with √T times Gaussian copies of the
correlations 1 - h_ij/T. `SplitCanonical` and `SplitGraph` say that two families have asymptotically the same joint
counts. The passage from counts to all statistics uses only these two statements. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open SingularValues hiding scale
open Walks hiding power
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process Assembly Bulk Perron

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι]

/-- The conditional mean of a test of the counts of all completions given the graph A retained at n^θ. -/
def splitMean (θ : ℝ) (d : ℝ≥0) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (F : (Labels Γ ι I → ℝ) → ℝ) (h : ι → ι → ℝ≥0∞)
    (n : ℕ) (A : Sample n) : ℝ :=
  ∫ ω, F (fun l => cnt d z w κ n (fill A (splitCopy l.1.2 ω)) (l.1.1, l.2))
    ∂splitsFrom d (ENNReal.ofReal (power θ n)) h n

/-- The mean of the same test for the scaled matrix of A with √T times the copies of correlation 1 - h_ij/T, T = n^θ. -/
def gaussSplitMean (θ d : ℝ) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (F : (Labels Γ ι I → ℝ) → ℝ)
    (h : ι → ι → ℝ≥0∞) (n : ℕ) (A : Sample n) : ℝ :=
  ∫ g, F (fun l => Resolvent.reg (κ l.2) (nearbyAt θ d (z n l.1.1) (w l.2) n A+
    √(power θ n) • (symmetry (v l.1.1)).mat (mixed (splitCoef (linearCorr (power θ n)) h) l.1.2 (g l.1.1))))
    ∂branchNoise v ι n

/-- The graph retained at n^(1/16) and independent Gaussian matrices of size m for all directions and branches. -/
def modelSplits (d : ℝ) (v : Γ → ℂ) (ι : Type) [Fintype ι] (m n : ℕ) :
    Measure (Sample n × ∀ r, Finset ι → space (symmetry (v r)) m) := (tiltedLaw d time n).prod (branchNoise v ι m)

instance (d : ℝ) (v : Γ → ℂ) (m n : ℕ) : IsProbabilityMeasure (modelSplits d v ι m n) := by
  unfold modelSplits; infer_instance

/-- The noise of the copy i in the direction r, as a sample of the model with one direction for each pair (r, i). -/
def splitSample (v : Γ → ℂ) {m n : ℕ} (a : ι → Finset ι → ℝ) (ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) m) :
    Sample n × Noises (spread' (ι := ι) v) m := (ω.1, fun r => mixed a r.2 (ω.2 r.1))

/-- The Perron root, the number of edges and the first path sums of each completion. -/
def splitScores (d : ℝ≥0) (l n : ℕ) (ω : Finset ι → Sample n) (j : ι × (Fin 2 ⊕ Fin l)) : ℝ :=
  Sum.elim (Limit.scores d n (splitCopy j.1 ω)) (fun i : Fin l => pathCoord d n (splitCopy j.1 ω) i) j.2

/-- The corresponding numbers of the graph retained at T = n^(1/16). They are the same for all copies. -/
def rootScores (d : ℝ≥0) (l n : ℕ) (A : Sample n) : Fin 2 ⊕ Fin l → ℝ :=
  Sum.elim ![Nearby.common d 1 n A, S d time n A] fun i => PathCoupling.coeff d (tilt d (time n) n) i A

/-- **The Gaussian copies of two sizes have the same counts**, if both arrays of split times tend to τ. -/
def SplitCanonical (N : Noise) (ι : Type) [Fintype ι] : Prop :=
  ∀ (m m' : ℕ → ℕ) (t t' : ℕ → ι → ι → ℝ≥0∞) (τ : ι → ι → ℝ≥0∞), Tendsto m atTop atTop → Tendsto m' atTop atTop →
    (∀ n, SplitTimes (t n)) → (∀ n, SplitTimes (t' n)) → Tendsto t atTop (𝓝 τ) → Tendsto t' atTop (𝓝 τ) →
    EdgeFamily.Agreement (J := Empty) (fun n => partsLaw N (Finset ι) (m n)) (fun n => partsLaw N (Finset ι) (m' n))
      (EdgeFamily.canonical (fun _ : ι => N) m fun n i g => mixed (splitCoef (correlation (m n)) (t n)) i g)
      (EdgeFamily.canonical (fun _ : ι => N) m' fun n i g => mixed (splitCoef (correlation (m' n)) (t' n)) i g)
      (fun n _ => Limit.edgeSlope (m n)) (fun n _ => Limit.edgeSlope (m' n)) (fun _ _ => Empty.elim)
      fun _ _ => Empty.elim

/-- **The completions and the model have the same counts**, jointly with the scores and the path sums, where all copies
of the model have the scores of the retained graph. The correlations of the model are 1 - h_ij/T. -/
def SplitGraph (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (ι : Type) [Fintype ι] (m : ℕ → ℕ) : Prop :=
  ∀ (l : ℕ) (h : ℕ → ι → ι → ℝ≥0∞), (∀ n, SplitTimes (h n)) → (∀ n i j, h n i j ≤ ENNReal.ofReal (time n)) →
    EdgeFamily.Agreement (Γ := Γ × ι) (fun n => splitsLaw d (h n) n) (fun n => modelSplits d v ι (m n) n)
      (EdgeFamily.graph d (fun n r => z n r.1) fun _ r ω => splitCopy r.2 ω)
      (fun n r ω => modelPencil d 1 (spread' v) (level m) n r (splitSample v (splitCoef (linearCorr (time n)) (h n)) ω))
      graphSlope (levelSlope (spread' v) m) (splitScores d l) fun n ω j => rootScores d l n ω.1 j.2

end SparseEdge.Prediction
