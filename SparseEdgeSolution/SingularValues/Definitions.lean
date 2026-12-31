module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The definitions of `SparseEdgeChallenge.SingularValues`, repeated for the proofs

They are word for word those of the statement file and have the same imports. With the whole library
imported Lean can choose other instances, and the two copies would then differ in form.
-/

noncomputable section
namespace SparseEdge.SingularValueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate

/-! ### The random graph -/

/-- Directed graphs on `n` vertices, loops allowed: `A i j` tells whether there is an edge `i → j`. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- The edge probability `d/n`. For `1 ≤ n < d` it is replaced by one. -/
def edgeProb (d : ℝ≥0) (n : ℕ) : unitInterval :=
  ⟨min ((d : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

/-- The law of the random graph: all `n²` possible edges are independent with probability `d/n`. -/
def graphLaw (d : ℝ≥0) (n : ℕ) : Measure (Graph n) :=
  Measure.pi fun _ => Measure.pi fun _ => bernoulliMeasure true false (edgeProb d n)

/-- The adjacency matrix, with entries zero and one. -/
def adjacency {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- The Perron eigenvalue `λ`: the spectral radius of the adjacency matrix over the complex numbers. -/
def perronRoot {n : ℕ} (A : Graph n) : ℝ :=
  (spectralRadius ℂ ((adjacency A).map ((↑) : ℝ → ℂ))).toReal

/-- The fluctuation of the Perron eigenvalue, `√n (λ/d - 1)`. -/
def perronFluctuation (d : ℝ≥0) {n : ℕ} (A : Graph n) : ℝ := √n * (perronRoot A / d - 1)

/-- The fluctuation of the number of edges, `(number of edges - n d)/√(n d)`. -/
def edgeFluctuation (d : ℝ≥0) {n : ℕ} (A : Graph n) : ℝ :=
  ((∑ i, ∑ j, adjacency A i j) - n * d) / √(n * d)

/-- The number of walks with `k` steps. -/
def walks {n : ℕ} (A : Graph n) (k : ℕ) : ℝ := ∑ i, ∑ j, (adjacency A ^ k) i j

/-- The fluctuation of the growth rate of the number of walks at step `k + 1`,
`√n (walks (k+1)/(d walks k) - 1)`. If there is no walk with `k` steps the quotient is read as zero. -/
def walkFluctuation (d : ℝ≥0) {n : ℕ} (A : Graph n) (k : ℕ) : ℝ :=
  √n * (walks A (k + 1) / (d * walks A k) - 1)

/-- The scaled matrix `c^(-1/4) n^(3/4) (A/√d - z)`, where `c = d/(d-1)`. -/
def edgeMatrix (d : ℝ≥0) (z : ℂ) {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℂ :=
  ((((d : ℝ) / (d - 1)) ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) •
    (((√d)⁻¹ : ℂ) • (adjacency A).map ((↑) : ℝ → ℂ) - z • 1)

/-! ### Configurations of singular values -/

/-- A list `x₀ ≤ x₁ ≤ …` of points of `[0,∞]`, together with a number that stands for the total
weight `∑ (1 + x_j²)⁻¹`. Finite lists are continued by `∞`. The topology is the product topology, so
convergence means that each `x_j` converges and that the total weight converges. The second part
excludes a loss of weight at infinity. -/
abbrev Configuration := (ℕ → ℝ≥0∞) × ℝ

/-- The weight `(1 + x²)⁻¹` of a point, zero at `x = ∞`. -/
def weight (x : ℝ≥0∞) : ℝ := ((1 + x ^ 2)⁻¹).toReal

/-- All singular values of a square matrix with multiplicity, from the smallest to the largest,
and their total weight. Mathlib numbers the singular values of a linear map in decreasing order. -/
def configuration {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) : Configuration :=
  let s : ℕ → ℝ≥0∞ := fun j =>
    if j < n then ENNReal.ofReal ((toEuclideanLin Q).singularValues (n - 1 - j)) else ∞
  (s, ∑ j ∈ Finset.range n, weight (s j))

/-! ### The Ginibre edge laws -/

/-- The type of a Gaussian matrix. -/
inductive Field
  | real
  | complex

/-- A standard Gaussian entry of the given type from two independent standard real Gaussians:
`g₁`, or `(g₁ + i g₂)/√2`. -/
def Field.entry : Field → ℝ × ℝ → ℂ
  | .real, g => g.1
  | .complex, g => (g.1 + g.2 * Complex.I) / √2

/-- The law of `m²` independent pairs of independent standard real Gaussians. -/
def gaussians (m : ℕ) : Measure (Fin m × Fin m → ℝ × ℝ) :=
  Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The scaled matrix `m^(3/4) (G/√m - ζ)`, where `G` has independent standard Gaussian entries. -/
def ginibreMatrix (K : Field) (ζ : ℂ) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (((m : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) •
    (((√m)⁻¹ : ℂ) • Matrix.of (fun i j => K.entry (g (i, j))) - ζ • 1)

/-- `μ` is the Ginibre edge law with parameter `p`: the limit law of the singular values of
`m^(3/4) (G/√m - ζ_m)` for every sequence of shifts with `√m (|ζ_m|² - 1) → -p`. For real matrices
the shifts have to be real. -/
def IsEdgeLaw (K : Field) (p : ℝ) (μ : ProbabilityMeasure Configuration) : Prop :=
  ∀ ζ : ℕ → ℂ, (K = .real → ∀ m, (ζ m).im = 0) →
    Tendsto (fun m : ℕ => √m * (‖ζ m‖ ^ 2 - 1)) atTop (𝓝 (-p)) →
    ∀ F : Configuration →ᵇ ℝ,
      Tendsto (fun m => ∫ g, F (configuration (ginibreMatrix K (ζ m) g)) ∂gaussians m) atTop
        (𝓝 (∫ x, F x ∂(μ : Measure Configuration)))

/-! ### The graph at finitely many points of the unit circle -/

/-- Real matrices are needed at the two real points `±1` of the circle, complex ones elsewhere. -/
def fieldAt (v : ℂ) : Field := if v.im = 0 then .real else .complex

/-- The law of a centered Gaussian pair `(P, H)` with `Var P = 1/(d-1)`, `Var H = 1` and
`Cov (P, H) = 1/√d`. -/
def gaussianPair (d : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun g =>
    (√(1 / ((d : ℝ) - 1) - 1 / d) * g.1 + g.2 / √d, g.2)

/-- `𝓖 K p` is the Ginibre edge law for each type `K` and each parameter `p`. By `edge_law_exists`
there is exactly one such family. -/
def IsEdgeFamily (𝓖 : Field → ℝ → ProbabilityMeasure Configuration) : Prop :=
  ∀ K p, IsEdgeLaw K p (𝓖 K p)

/-- Admissible shifts: finitely many sequences `z_r` in the plane with limits `v_r` on the unit
circle. The limits are distinct and no two of them are conjugate. A sequence with a real limit is
real. -/
structure Shifts {Γ : Type*} (v : Γ → ℂ) (z : Γ → ℕ → ℂ) : Prop where
  unit : ∀ r, ‖v r‖ = 1
  distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)
  tendsto : ∀ r, Tendsto (z r) atTop (𝓝 (v r))
  real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0

end SparseEdge.SingularValueLimits
