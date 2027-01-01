module

public import SparseEdge.Prediction.Model
public import SparseEdge.Bulk.JointLimit
public import SparseEdge.Perron.PathMoments

@[expose] public section


/-! # The two theorems on edge removal: objects and statements

`observe` reads countably many views of a graph: smooth sums over the eigenvalue window, sums over pairs of eigenvalues
with their overlap at a nonreal direction, both at the center z or √(ρ(A)/d) z, and singular value counts at
√(ρ(A)/d) z. Countably many views determine the configuration and, on each disk, the triples (z_i, z_j, O_ij). In the
limit at a nonreal direction the points are almost surely distinct, so this determines the overlap matrix up to a common
relabelling (`ViewsDetermine`).

The limit theorem has two statements: `Critical`, for completions, and `Refreshed` (in `RefreshLimit`), for a graph and
its refresh. The prediction theorem has two: `Forecast`, for one test, and `Moments`, for mixed moments. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks
  Bulk.EdgeIndependent Perron Walks


variable {Γ J ι : Type*}

/-- A law along a subsequence, if there is one. The existence is proved in `WindowsGaussian`, and `Critical.gaussian`
says that the views converge to it along all sizes. -/
def coupled (N : Noise) (D : Disks) (ι : Type*) [Fintype ι] (τ : ℝ≥0∞) : ProbabilityMeasure (ι → Window) :=
  open Classical in
  if h : ∃ μ : ProbabilityMeasure (ι → Window), ∃ s : ℕ → ℕ, StrictMono s ∧
    Tendsto (finiteCopies N D ι τ ∘ s) atTop (𝓝 μ) then h.choose else finiteCopies N D ι τ 0

/-- The limiting experiment: the Gaussian pair (P, H) and, for each direction, the windows of all copies. At every time
the views of one copy have the same law as the views under `experiment`. -/
abbrev experimentCopies [Fintype Γ] [Fintype ι] (d : ℝ) (v : Γ → ℂ) (D : Disks) (τ : ℝ≥0∞) :
    Measure (Score × (Γ → ι → Window)) :=
  (Limit.pairLaw d).prod (Measure.pi fun r => (coupled (symmetry (v r)) D ι τ : Measure (ι → Window)))

/-- The views of a graph. -/
def observe (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (q : J → View) (n : ℕ) (A : Sample n) (j : J) : ℝ :=
  actual d z (a j) n A (q j)

/-- The views of a limiting window at the score p. -/
def readAll (d : ℝ) (a : J → Γ) (q : J → View) (p : ℝ) (x : Γ → Window) (j : J) : ℝ := (q j).read d p (x (a j))

/-- A view which does not use the deterministic center. -/
def OwnView : View → Prop
  | .trace .. => True
  | .zero _ _ own => own = true
  | .mark _ _ _ _ own => own = true

/-- The parameter h/√c of the limit, c = d/(d-1). -/
def scaled (d : ℝ) (h : ℝ≥0∞) : ℝ≥0∞ := h/ENNReal.ofReal √(d/(d-1))

/-! ### Prediction -/

/-- The conditional mean of a function of the graph given the graph retained at the time h. -/
def condMean (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) (f : Sample n → ℝ) (B : Sample n) : ℝ :=
  ∫ C, f (fill B C) ∂bernoulliMatrix n (fresh (keep d h n) (edgeProb d n))

/-- The path sum Z_h of the graph retained at the time h. -/
def pathSum (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) (B : Sample n) : ℝ := PathCoupling.Z d (keep d h n) B

/-- A test, its mean Q(p) at the score p, and the residual D_n = Y_n - Q(Z_0). -/
def forecast [Fintype Γ] (d : ℝ) (v : Γ → ℂ) (D : Disks) (a : J → Γ) (q : J → View) (Y : (J → ℝ) → ℝ) (p : ℝ) : ℝ :=
  ∫ x, Y (readAll d a q p x) ∂product v D

def residual [Fintype Γ] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) (a : J → Γ) (q : J → View)
    (Y : (J → ℝ) → ℝ) (n : ℕ) (A : Sample n) : ℝ :=
  Y (observe d z a q n A)-forecast d v D a q Y (pathSum d 0 n A)

/-- The variance V of the limiting test given P. -/
def spread [Fintype Γ] (d : ℝ) (v : Γ → ℂ) (D : Disks) (a : J → Γ) (q : J → View) (Y : (J → ℝ) → ℝ) : ℝ :=
  ∫ x, (Y (readAll d a q x.1.1 x.2)-forecast d v D a q Y x.1.1)^2 ∂experiment d v D

/-- The mean product L(h) of two limiting residuals. -/
def overlap [Fintype Γ] (d : ℝ) (v : Γ → ℂ) (D : Disks) (a : J → Γ) (q : J → View) (Y : (J → ℝ) → ℝ) (h : ℝ≥0∞) : ℝ :=
  ∫ x, ∏ i : Fin 2, (Y (readAll d a q x.1.1 fun r => x.2 r i)-forecast d v D a q Y x.1.1)
    ∂experimentCopies (ι := Fin 2) d v D (scaled d h)

/-! ### Degree -/

/-- The product of the normalized entries over a set of positions. -/
def character (p : ℝ) {n : ℕ} (S : Finset (Fin n × Fin n)) (A : Sample n) : ℝ :=
  ∏ e ∈ S, ((if A e.1 e.2 then 1 else 0)-p)/√(p*(1-p))

/-- The component of degree k: the projection onto the span of the products of k distinct centered entries. -/
def component (d : ℝ≥0) (n k : ℕ) (f : Sample n → ℝ) (A : Sample n) : ℝ :=
  ∑ S : Finset (Fin n × Fin n) with S.card = k,
    (∫ B, f B*character (edgeProb d n) S B ∂graphLaw d n)*character (edgeProb d n) S A

/-- The measure with the mass ‖f^{=k}‖² at k/√n. -/
def degreeLaw (d : ℝ≥0) (n : ℕ) (f : Sample n → ℝ) : FiniteMeasure ℝ≥0∞ :=
  ⟨∑ k ∈ Finset.range (n^2+1), ENNReal.ofReal (∫ A, component d n k f A^2 ∂graphLaw d n) •
    Measure.dirac (ENNReal.ofReal (k/√n)), ⟨by simp [ENNReal.sum_lt_top]⟩⟩

/-! ### The statements -/

/-- The directions: distinct and not conjugate in the limit, real along the sequence if the limit is real. -/
structure Directions (v : Γ → ℂ) (z : ℕ → Γ → ℂ) : Prop where
  unit : ∀ r, ‖v r‖ = 1
  distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)
  norm : ∀ n r, ‖z n r‖ = 1
  lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))
  real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0

/-- **The limits of completions.** (i) The Gaussian experiments. (ii) Completions at any h_n → h, from each graph's own radius.
(iii) At h_n ≤ n^(1/16) with the Perron root and the number of edges, for both centers. -/
structure Critical [Fintype Γ] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) (ι : Type*) [Fintype ι] : Prop where
  gaussian : ∀ {J : Type} [Countable J] (N : Noise), N = complexNoise ∨ N = realNoise → ∀ (q : J → View) (k : J → ι),
    (∀ j, (q j).allowed N) → ∀ (p : ℝ) (m : ℕ → ℕ) (t : ℕ → ℝ≥0∞) (τ : ℝ≥0∞), Tendsto m atTop atTop →
    Tendsto t atTop (𝓝 τ) →
    TendstoInDistribution (fun n x j => (q j).read d p (x (k j))) atTop (fun x j => (q j).read d p (x (k j)))
      (fun n => (finiteCopies N D ι (t n) (m n) : Measure (ι → Window))) (coupled N D ι τ : Measure (ι → Window)) ∧
    TendstoInDistribution (fun n x j => (q j).read d p (x (k j))) atTop (fun x j => (q j).read d p (x (k j)))
      (fun n => (coupled N D ι (t n) : Measure (ι → Window))) (coupled N D ι τ : Measure (ι → Window))
  equal : ∀ N : Noise, N = complexNoise ∨ N = realNoise →
    ∀ᵐ x ∂(coupled N D ι 0 : Measure (ι → Window)), ∀ i j, x i = x j
  independent : ∀ {J : Type} [Countable J] (N : Noise) (kind : N = complexNoise ∨ N = realNoise) (q : J → View)
    (k : J → ι), (∀ j, (q j).allowed N) → ∀ p : ℝ,
    (coupled N D ι ∞ : Measure (ι → Window)).map (fun x j => (q j).read d p (x (k j))) =
      (Measure.pi fun _ : ι => (joint kind D : Measure Window)).map (fun x j => (q j).read d p (x (k j)))
  completions : ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι),
    (∀ j, ViewFits (v (a j)) (q j)) → (∀ j, OwnView (q j)) → ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    TendstoInDistribution (fun n ω j => observe d z a q n (completion (k j) ω) j) atTop
      (fun x j => (q j).read d 0 (x.2 (a j) (k j))) (fun n => copiesLaw d (h n) ι n)
      (experimentCopies d v D (scaled d H))
  scores : ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι),
    (∀ j, ViewFits (v (a j)) (q j)) → ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    (∀ n, h n ≤ ENNReal.ofReal (time n)) →
    TendstoInDistribution (fun n ω => (fun i : ι => (perron d (completion i ω), graphScore d n (completion i ω)),
        fun j => observe d z a q n (completion (k j) ω) j)) atTop
      (fun x => (fun _ : ι => x.1, fun j => (q j).read d x.1.1 (x.2 (a j) (k j)))) (fun n => copiesLaw d (h n) ι n)
      (experimentCopies d v D (scaled d H))

/-- The mean of a product of tests on separate copies at the time h, where the test Y_k is used e_k times. -/
def copyMoment [Fintype Γ] (d : ℝ) (v : Γ → ℂ) (D : Disks) {K : Type} [Fintype K] {J : K → Type} (a : ∀ k, J k → Γ)
    (q : ∀ k, J k → View) (Y : ∀ k, (J k → ℝ) → ℝ) (h : ℝ≥0∞) (e : K → ℕ) : ℝ :=
  ∫ x, ∏ k, ∏ i : Fin (e k), Y k (readAll d (a k) (q k) x.1.1 fun r => x.2 r ⟨k, i⟩)
    ∂experimentCopies (ι := Σ k, Fin (e k)) d v D (scaled d h)

/-- The law μ on ℝ^K has finite mixed moments, and they are the numbers m(e). -/
def HasMoments {K : Type*} [Fintype K] (μ : ProbabilityMeasure (K → ℝ)) (m : (K → ℕ) → ℝ) : Prop :=
  ∀ e, Integrable (fun y : K → ℝ => ∏ k, y k^e k) (μ : Measure (K → ℝ)) ∧
    ∫ y, ∏ k, y k^e k ∂(μ : Measure (K → ℝ)) = m e

/-- **Mixed moments of conditional means.** For finitely many tests at one time h_n → H < ∞ the mean of the product of the
conditional means tends to the mean of the product of the tests on separate copies. The vector of the conditional means
converges in law. The limit has these mixed moments, and it is the only probability measure on ℝ^K which has them. -/
def Moments [Fintype Γ] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) {K : Type} [Fintype K] {J : K → Type}
    (a : ∀ k, J k → Γ) (q : ∀ k, J k → View) (Y : ∀ k, (J k → ℝ) → ℝ) : Prop :=
  ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), H ≠ ∞ → Tendsto h atTop (𝓝 H) →
    (∀ e : K → ℕ, Tendsto (fun n => ∫ B, ∏ k, condMean d (h n) n (fun A => Y k (observe d z (a k) (q k) n A)) B^e k
      ∂bernoulliMatrix n (keep d (h n) n)) atTop
        (𝓝 (copyMoment d v D a q Y H e))) ∧
    ∃ μ : ProbabilityMeasure (K → ℝ), HasMoments μ (copyMoment d v D a q Y H) ∧
      (∀ ν, HasMoments ν (copyMoment d v D a q Y H) → ν = μ) ∧ TendstoInDistribution
      (fun n B k => condMean d (h n) n (fun A => Y k (observe d z (a k) (q k) n A)) B) atTop id
      (fun n => bernoulliMatrix n (keep d (h n) n)) (μ : Measure (K → ℝ))

/-- **Prediction** for one test Y of countably many views, bounded, measurable and almost surely continuous. -/
structure Forecast [Fintype Γ] (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) {J : Type} (a : J → Γ)
    (q : J → View) (Y : (J → ℝ) → ℝ) : Prop where
  degree : ∃ σ : FiniteMeasure ℝ≥0∞, Tendsto (fun n => degreeLaw d n (residual d v z D a q Y n)) atTop (𝓝 σ) ∧
    σ {0} = 0 ∧ σ {∞} = 0 ∧ (σ Set.univ : ℝ) = spread d v D a q Y ∧
    ∀ h : ℝ≥0∞, h ≠ ∞ → ∫ x, Real.exp (-(h*x).toReal) ∂(σ : Measure ℝ≥0∞) = overlap d v D a q Y h
  strict : 0 < spread d v D a q Y → ∀ h : ℝ≥0∞, h ≠ 0 → h ≠ ∞ →
    0 < overlap d v D a q Y h ∧ overlap d v D a q Y h < spread d v D a q Y
  infinite : overlap d v D a q Y ∞ = 0
  norm : ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    Tendsto (fun n => ∫ B, condMean d (h n) n (residual d v z D a q Y n) B^2 ∂bernoulliMatrix n (keep d (h n) n)) atTop
      (𝓝 (overlap d v D a q Y H)) ∧
    Tendsto (fun n => ∫ ω, (residual d v z D a q Y n (completion 0 ω)-
      condMean d (h n) n (residual d v z D a q Y n) ω.1)^2 ∂copiesLaw d (h n) (Fin 1) n) atTop
      (𝓝 (spread d v D a q Y-overlap d v D a q Y H))
  mean : ∀ h : ℕ → ℝ≥0∞, Tendsto h atTop (𝓝 ∞) → Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0) →
    Tendsto (fun n => ∫ B, (condMean d (h n) n (fun A => Y (observe d z a q n A)) B-
      forecast d v D a q Y (pathSum d (h n) n B))^2 ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 0)
  own : (∀ j, OwnView (q j)) → ∀ h : ℕ → ℝ≥0∞, Tendsto h atTop (𝓝 ∞) →
    Tendsto (fun n => ∫ B, (condMean d (h n) n (fun A => Y (observe d z a q n A)) B-
      forecast d v D a q Y 0)^2 ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 0)

end SparseEdge.Prediction
