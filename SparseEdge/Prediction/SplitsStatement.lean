module

public import SparseEdge.Prediction.Splits
public import SparseEdge.Prediction.ForecastTools
public import Mathlib.Probability.ProductMeasure

@[expose] public section


/-! # Successive splits, singular value counts and a fixed refresh: the statements

`Splits` is the theorem on successive splits. It has completions which separate at any times h_ij ≤ n^(1/16),
jointly with the path sums, Perron roots and numbers of edges of the completions and of the graph at the root, and with
any countable family of statistics: the views of the windows and the singular value counts at the deterministic shifts.
The limiting law of the statistics at the score p is a limit of correlated Ginibre matrices (`splitLimit`).

`Predicts` has the statements of the prediction theorem on degree and prediction for any functions Y_n of the graph. `testMean`,
`testSpread` and `testOverlap` are the mean, the variance and the overlaps for a test of countably many statistics.
`RefreshForecast` is the prediction after an independent refresh of a fixed fraction of the entries. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Perron
open MicroLaw.Closing hiding time
open Walks hiding power

local instance : BorelSpace Window := Prod.borelSpace

variable {Γ J ι : Type}

/-! ### The limiting law of the statistics -/

/-- The statistics of the Ginibre matrices of size m with the split times τ at the score p, for each direction r an
independent family. The statistic j is read from the copy k_j in the direction a_j. -/
def splitRead [Fintype ι] (d : ℝ) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (k : J → ι)
    (τ : ι → ι → ℝ≥0∞) (p : ℝ) (m : ℕ) (g : ∀ r, Finset ι → space (symmetry (v r)) m) (j : J) : ℝ :=
  (s j).ginibre d (v (a j)) p m (mixed (splitCoef (correlation m) τ) (k j) (g (a j)))

/-- The law of the independent Gaussian matrices of all directions and branches. -/
abbrev branchNoise [Fintype Γ] (v : Γ → ℂ) (ι : Type) [Fintype ι] (m : ℕ) :
    Measure (∀ r, Finset ι → space (symmetry (v r)) m) := Measure.pi fun r => partsLaw (symmetry (v r)) (Finset ι) m

/-- The law on ℝ^J to which the statistics converge along all sizes, if there is one. The existence is part of
`Splits`. -/
def splitLimit [Countable J] [Fintype Γ] [Fintype ι] (d : ℝ) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic)
    (k : J → ι) (τ : ι → ι → ℝ≥0∞) (p : ℝ) : ProbabilityMeasure (J → ℝ) :=
  open Classical in
  if h : ∃ μ : ProbabilityMeasure (J → ℝ), TendstoInDistribution (splitRead d v a s k τ p) atTop id
    (branchNoise v ι) (μ : Measure (J → ℝ)) then h.choose
  else ⟨Measure.dirac 0, inferInstance⟩

/-! ### Path sums -/

/-- The sum over the directed paths of length j + 1, normalized as in Z. -/
def pathCoord (d : ℝ≥0) (n : ℕ) (A : Sample n) (j : ℕ) : ℝ := PathCoupling.coeff d (edgeProb d n) j A

/-- Independent centered Gaussian variables X_1, X_2, ... with E X_j² = d^(-j). -/
def pathLaw (d : ℝ≥0) : Measure (ℕ → ℝ) := Measure.infinitePi fun j => gaussianReal 0 ((d⁻¹)^(j+1))

instance (d : ℝ≥0) : IsProbabilityMeasure (pathLaw d) := by unfold pathLaw; infer_instance

/-- The limits P = Σ X_j and H = √d X_1 of the Perron root and of the number of edges. -/
def pathScore (d : ℝ≥0) (x : ℕ → ℝ) : Score := (∑' j, x j, √d*x 0)

/-! ### The theorem on successive splits -/

/-- The edges of all branches after the time T, for completions which separate at times h_ij ≤ T. The completions of the
graph A retained at T are A ∪ `splitCopy i`. -/
def splitsFrom [Fintype ι] (d : ℝ≥0) (T : ℝ≥0∞) (h : ι → ι → ℝ≥0∞) (n : ℕ) : Measure (Finset ι → Sample n) :=
  open Classical in
  Measure.pi fun S => bernoulliMatrix n (fresh (keep d (min T (outside h S)) n) (keep d (within h S) n))

instance [Fintype ι] (d : ℝ≥0) (T : ℝ≥0∞) (h : ι → ι → ℝ≥0∞) (n : ℕ) : IsProbabilityMeasure (splitsFrom d T h n) := by
  unfold splitsFrom; infer_instance

/-- The graph at the root, which is retained at T = n^(1/16), and the edges of all branches from T. -/
def rootedLaw [Fintype ι] (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : Measure (Sample n × (Finset ι → Sample n)) :=
  (bernoulliMatrix n (keep d (ENNReal.ofReal (MicroLaw.Closing.time n)) n)).prod
    (splitsFrom d (ENNReal.ofReal (MicroLaw.Closing.time n)) h n)

instance [Fintype ι] (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : IsProbabilityMeasure (rootedLaw d h n) := by
  unfold rootedLaw; infer_instance

/-- The completion i of the graph at the root. -/
def rootedCopy {n : ℕ} (i : ι) (x : Sample n × (Finset ι → Sample n)) : Sample n := fill x.1 (splitCopy i x.2)

/-- The Perron root, the number of edges and all path sums of a graph. -/
def leafPaths (d : ℝ≥0) (n : ℕ) (A : Sample n) : Score × (ℕ → ℝ) := ((perron d A, graphScore d n A), pathCoord d n A)

/-- The corresponding numbers P_n, S_T and Z_(T,j) of the graph at the root. Here P_n is read at the shift 1, for all
directions. At any other direction it differs by o(1) in probability. -/
def rootPaths (d : ℝ≥0) (n : ℕ) (A : Sample n) : Score × (ℕ → ℝ) :=
  ((Nearby.common d 1 n A, S d MicroLaw.Closing.time n A),
    fun j => PathCoupling.coeff d (keep d (ENNReal.ofReal (MicroLaw.Closing.time n)) n) j A)

/-- **Successive splits.** (i) The statistics of the Ginibre matrices converge along all sizes, for all convergent split
times and scores, and the limit is continuous in both. (ii) For views it is the law of the views of one family of
windows. (iii) If all completions separate at one time, it is the limit in `Critical`. (iv) A set of copies at infinite
distance from the others is independent of them. (v) Completions of a graph with split times h_n → H, h_n ≤ n^(1/16),
jointly with the numbers and the path sums at the root and at all completions, which have the same limit. -/
structure Splits [Fintype Γ] [Fintype ι] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) : Prop where
  ginibre : ∀ {J : Type} [Countable J] (a : J → Γ) (s : J → Statistic) (k : J → ι), (∀ j, (s j).Fits (v (a j))) →
    ∀ (m : ℕ → ℕ) (t : ℕ → ι → ι → ℝ≥0∞) (τ : ι → ι → ℝ≥0∞) (p : ℕ → ℝ) (q : ℝ), Tendsto m atTop atTop →
    (∀ n, SplitTimes (t n)) → Tendsto t atTop (𝓝 τ) → Tendsto p atTop (𝓝 q) →
    TendstoInDistribution (fun n => splitRead d v a s k (t n) (p n) (m n)) atTop id
      (fun n => branchNoise v ι (m n)) (splitLimit d v a s k τ q : Measure (J → ℝ)) ∧
    Tendsto (fun n => splitLimit d v a s k (t n) (p n)) atTop (𝓝 (splitLimit d v a s k τ q))
  windows : ∀ τ : ι → ι → ℝ≥0∞, SplitTimes τ → ∃ μ : Γ → ProbabilityMeasure (ι → Window),
    ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι), (∀ j, ViewFits (v (a j)) (q j)) → ∀ p : ℝ,
      (splitLimit d v a (fun j => .view (q j)) k τ p : Measure (J → ℝ)) =
        (Measure.pi fun r => (μ r : Measure (ι → Window))).map fun x j => (q j).read d p (x (a j) (k j))
  common : ∀ (τ : ι → ι → ℝ≥0∞) (t : ℝ≥0∞), (∀ i, τ i i = 0) → (∀ i j, i ≠ j → τ i j = t) →
    ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι), (∀ j, ViewFits (v (a j)) (q j)) → ∀ p : ℝ,
      (splitLimit d v a (fun j => .view (q j)) k τ p : Measure (J → ℝ)) =
        (Measure.pi fun r => (coupled (symmetry (v r)) D ι t : Measure (ι → Window))).map
          fun x j => (q j).read d p (x (a j) (k j))
  independent : ∀ τ : ι → ι → ℝ≥0∞, SplitTimes τ → ∀ S : Set ι, (∀ i ∈ S, ∀ j ∉ S, τ i j = ∞) →
    ∀ {J : Type} [Countable J] (a : J → Γ) (s : J → Statistic) (k : J → ι), (∀ j, (s j).Fits (v (a j))) → ∀ p : ℝ,
      IndepFun (fun (y : J → ℝ) (j : {j // k j ∈ S}) => y j) (fun (y : J → ℝ) (j : {j // k j ∉ S}) => y j)
        (splitLimit d v a s k τ p : Measure (J → ℝ))
  completions : ∀ {J : Type} [Countable J] (a : J → Γ) (s : J → Statistic) (k : J → ι), (∀ j, (s j).Fits (v (a j))) →
    ∀ (h : ℕ → ι → ι → ℝ≥0∞) (H : ι → ι → ℝ≥0∞), (∀ n, SplitTimes (h n)) → Tendsto h atTop (𝓝 H) →
    (∀ n i j, h n i j ≤ ENNReal.ofReal (MicroLaw.Closing.time n)) →
    ∀ F : (Score × (ℕ → ℝ)) × (ι → Score × (ℕ → ℝ)) × (J → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ x, F
        (rootPaths d n x.1, fun i => leafPaths d n (rootedCopy i x),
          fun j => (s j).graph d z (a j) n (rootedCopy (k j) x)) ∂rootedLaw d (h n) n) atTop
      (𝓝 (∫ x, ∫ y, F ((pathScore d x, x), fun _ => (pathScore d x, x), y)
        ∂(splitLimit d v a s k (fun i j => scaled d (H i j)) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d))

/-! ### Prediction for functions of the graph -/

/-- **The statements on degree and prediction** for functions Y_n of the graph, where Q(p) is the limiting
mean at the score p, V the limiting variance given P and L(h) the limiting mean product of two residuals at the time h. The
mixed moments of conditional means are a separate statement, `PredictsMoments`. -/
structure Predicts (d : ℝ≥0) (Y : ∀ n, Sample n → ℝ) (Q : ℝ → ℝ) (V : ℝ) (L : ℝ≥0∞ → ℝ) : Prop where
  degree : ∃ σ : FiniteMeasure ℝ≥0∞, Tendsto (fun n => degreeLaw d n fun A => Y n A-Q (pathSum d 0 n A)) atTop (𝓝 σ) ∧
    σ {0} = 0 ∧ σ {∞} = 0 ∧ (σ Set.univ : ℝ) = V ∧
    ∀ h : ℝ≥0∞, h ≠ ∞ → ∫ x, Real.exp (-(h*x).toReal) ∂(σ : Measure ℝ≥0∞) = L h
  strict : 0 < V → ∀ h : ℝ≥0∞, h ≠ 0 → h ≠ ∞ → 0 < L h ∧ L h < V
  infinite : L ∞ = 0
  norm : ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    Tendsto (fun n => ∫ B, condMean d (h n) n (fun A => Y n A-Q (pathSum d 0 n A)) B^2
      ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 (L H)) ∧
    Tendsto (fun n => ∫ ω, (Y n (completion 0 ω)-Q (pathSum d 0 n (completion 0 ω))-
      condMean d (h n) n (fun A => Y n A-Q (pathSum d 0 n A)) ω.1)^2 ∂copiesLaw d (h n) (Fin 1) n) atTop (𝓝 (V-L H))
  mean : ∀ h : ℕ → ℝ≥0∞, Tendsto h atTop (𝓝 ∞) → Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0) →
    Tendsto (fun n => ∫ B, (condMean d (h n) n (Y n) B-Q (pathSum d (h n) n B))^2
      ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 0)

/-- The two completions which separate at the time t. -/
def twoSplits (t : ℝ≥0∞) (i j : Fin 2) : ℝ≥0∞ := if i = j then 0 else t

section test
variable [Fintype Γ] [Countable J] (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (Y : (J → ℝ) → ℝ)

/-- The mean Q(p) of a test of the statistics at the score p. -/
def testMean (p : ℝ) : ℝ := ∫ y, Y y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) p : Measure (J → ℝ))

/-- The variance V of the test given P. -/
def testSpread : ℝ := ∫ x, ∫ y, (Y y-testMean d v a s Y x.1)^2
  ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (J → ℝ)) ∂Limit.pairLaw d

/-- The mean product L(h) of the residuals of two copies which separate at the time h. -/
def testOverlap (h : ℝ≥0∞) : ℝ := ∫ x, ∫ y, ∏ i : Fin 2, (Y (fun j => y (i, j))-testMean d v a s Y x.1)
  ∂(splitLimit d v (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst (twoSplits (scaled d h)) x.1 :
    Measure (Fin 2 × J → ℝ)) ∂Limit.pairLaw d

end test

/-! ### A fixed refresh -/

/-- The mean of f after each entry of A is drawn again with probability 1-r. -/
def refreshMean (d : ℝ≥0) (r : unitInterval) (n : ℕ) (f : Sample n → ℝ) (A : Sample n) : ℝ :=
  ∫ x, f (refresh A x.1 x.2) ∂(bernoulliMatrix n (unitInterval.symm r)).prod (graphLaw d n)

/-- The mean of Q at Σ r^j Z_{0,j} plus an independent Gaussian variable of variance Σ (1-r^(2j)) d^(-j). -/
def refreshPrediction (d : ℝ≥0) (Q : ℝ → ℝ) (r : unitInterval) (n : ℕ) (A : Sample n) : ℝ :=
  ∫ g, Q (∑ j ∈ Finset.range n, (r:ℝ)^(j+1)*pathCoord d n A j+
    √(∑' j : ℕ, (1-(r:ℝ)^(2*(j+1)))*((d:ℝ)⁻¹)^(j+1))*g) ∂gaussianReal 0 1

/-- **Fixed refresh.** The mean of Y_n after a refresh with a fixed retention r < 1 is predicted by the path sums. -/
def RefreshForecast (d : ℝ≥0) (Y : ∀ n, Sample n → ℝ) (Q : ℝ → ℝ) : Prop :=
  ∀ r : unitInterval, (r:ℝ) < 1 →
    Tendsto (fun n => ∫ A, (refreshMean d r n (Y n) A-refreshPrediction d Q r n A)^2 ∂graphLaw d n) atTop (𝓝 0)

/-- **Three means at a power of n.** For a smooth test of finitely many counts and s = n^θ, 0 < θ < 1/8, the conditional
mean given the graph retained at s, the mean over a Gaussian matrix √s N added to the scaled matrix of that graph, and
the mean after a refresh with the retention e^(-s/√n) are all Q(Z_0) + o(1) in L². -/
def PowerForecast {Γ I : Type} [Fintype Γ] [Fintype I] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (a : I → Γ)
    (w : I → ℂ) (κ : I → ℝ) (pos : ∀ i, 0 < κ i) (F : (I → ℝ) → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/8 →
    let s : I → Statistic := fun i => .count (w i) (κ i) (pos i)
    let Q (n : ℕ) (A : Sample n) : ℝ := testMean d v a s F (pathSum d 0 n A)
    let h (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (power θ n)
    let Y (n : ℕ) (A : Sample n) : ℝ := F fun i => (s i).graph d z (a i) n A
    Tendsto (fun n => ∫ ω, (condMean d (h n) n (Y n) ω.1-Q n (completion 0 ω))^2 ∂copiesLaw d (h n) (Fin 1) n) atTop
      (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, ((∫ g, F fun i => Resolvent.reg (κ i) (nearbyAt θ d (z n (a i)) (w i) n ω.1+
        √(power θ n) • (symmetry (v (a i))).mat (g (a i))) ∂Measure.pi fun r => distLaw (symmetry (v r)) n)-
      Q n (completion 0 ω))^2 ∂copiesLaw d (h n) (Fin 1) n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ A, (refreshMean d (retention (h n) n) n (Y n) A-Q n A)^2 ∂graphLaw d n) atTop (𝓝 0)

end SparseEdge.Prediction
