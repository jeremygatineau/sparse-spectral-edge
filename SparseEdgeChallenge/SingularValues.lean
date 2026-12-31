module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# Small singular values and the Perron eigenvalue at the spectral edge of sparse random digraphs

`A` is the adjacency matrix of a random directed graph on `n` vertices: the `n²` entries, loops
included, are independent and equal to one with probability `d/n`. The mean degree `d > 1` is fixed
and `n → ∞`. The eigenvalues of `A/√d` fill the unit disk, apart from the one that comes from the
Perron eigenvalue `λ ≈ d` of `A`.

For `z` on the unit circle, or within distance of order `n^(-1/2)` of it, the smallest singular values
of `A/√d - z` have order `n^(-3/4)`. Their limit law is that of a Ginibre matrix at a randomly shifted
point. The shift comes from the fluctuation `P` of the Perron eigenvalue. So full edge
universality of the small singular values fails, but it holds on the circle of effective radius
`√(λ/d)`.

* `edge_law_exists`, `edge_law_proper`: for each real `p`, the small singular values of shifted
  Gaussian (Ginibre) matrices have a limit law `𝓖 p`. Its smallest point is positive and finite, and
  no mass is lost at infinity.
* `singular_values_deterministic_shift`: for the graph the limit is `𝓖 p` with a random parameter `p`.
  It is the limit `P` of `√n (λ/d - 1)`, minus the radial offset of `z`, divided by `√(d/(d-1))`. All `z`
  share the same `P`, and given `P` they are independent.
* `edge_universality_fails`: this limit is not `𝓖 p` for any fixed `p`, at any constant scale.
* `singular_values_walk_counts`: the limit at deterministic shifts, jointly with the growth rates of the
  numbers of walks of all lengths. Each length adds one independent Gaussian term, and `P` is their sum.
* `singular_values_perron_radius`: at the points `√(λ/d) z`, where `√(λ/d)` is the effective radius
  of the same graph, the limit is `𝓖 0`, independent of `P`.

Convergence in law is written out: the expectation of every bounded continuous function converges.
The smallest singular value is a coordinate of the configurations below, so it is included.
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

/-- **The Ginibre edge laws exist and are unique**, for real and complex matrices and all real `p`. -/
theorem edge_law_exists (K : Field) (p : ℝ) : ∃! μ, IsEdgeLaw K p μ := by
  sorry

/-- **Properties of the Ginibre edge laws.** Almost surely the points are in increasing order, the
smallest one is positive and finite, and the total weight is the sum of the weights of the points.
So no weight is lost at infinity. -/
theorem edge_law_proper {K : Field} {p : ℝ} {μ : ProbabilityMeasure Configuration}
    (h : IsEdgeLaw K p μ) :
    ∀ᵐ x ∂(μ : Measure Configuration), Monotone x.1 ∧ 0 < x.1 0 ∧ x.1 0 < ∞ ∧
      HasSum (fun j => weight (x.1 j)) x.2 := by
  sorry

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

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ}
  {𝓖 : Field → ℝ → ProbabilityMeasure Configuration}

/-- **Singular values at deterministic shifts.** Let `√n (|z_r|² - 1) → Δ_r`. The fluctuations of the
Perron eigenvalue and of the number of edges and the singular values of `c^(-1/4) n^(3/4) (A/√d - z_r)`, for
all `r`, converge jointly in law. The first two tend to the Gaussian pair `(P, H)`. Given the pair,
the configurations are independent, and the one for `z_r` has the Ginibre edge law with the
parameter `(P - Δ_r)/√c`, where `c = d/(d-1)`. -/
theorem singular_values_deterministic_shift (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : ((ℝ × ℝ) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F ((perronFluctuation d A, edgeFluctuation d A),
        fun r => configuration (edgeMatrix d (z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) ((g.1 - Δ r) / √((d : ℝ) / (d - 1))) :
          Measure Configuration)) ∂gaussianPair d)) := by
  sorry

/-- **Edge universality fails.** At a point `z` of the unit circle the singular values of
`c^(-1/4) n^(3/4) (A/√d - z)`, multiplied by any constant `a > 0`, do not converge in law to a Ginibre edge
law, real or complex, for any fixed parameter `p`. Here `F` depends on the points alone, without the total
weight. -/
theorem edge_universality_fails (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) {a : ℝ} (ha : 0 < a) {K : Field}
    {p : ℝ} {μ : ProbabilityMeasure Configuration} (h : IsEdgeLaw K p μ) :
    ¬ ∀ F : (ℕ → ℝ≥0∞) →ᵇ ℝ,
      Tendsto (fun n => ∫ A, F (configuration ((a : ℂ) • edgeMatrix d z (n := n) A)).1 ∂graphLaw d n) atTop
        (𝓝 (∫ x, F x.1 ∂(μ : Measure Configuration))) := by
  sorry

/-- **The walks of each length contribute one independent term.** Jointly with everything in
`singular_values_deterministic_shift`, the fluctuations of the growth rates of the numbers of walks converge.
The limit is described by independent centered Gaussian variables `X_0, X_1, …` with
`Var X_j = d^(-(j+1))`: the growth rate at step `k + 1` tends to `X_0 + … + X_k`, the Perron eigenvalue to the
full sum and the number of edges to `√d X_0`. The configurations depend on the whole sequence only
through the full sum. -/
theorem singular_values_walk_counts (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : (((ℝ × ℝ) × (ℕ → ℝ)) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (((perronFluctuation d A, edgeFluctuation d A), walkFluctuation d A),
        fun r => configuration (edgeMatrix d (z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ X, ∫ x, F (((∑' j, X j, √d * X 0), fun k => ∑ j ∈ Finset.range (k + 1), X j), x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) (((∑' j, X j) - Δ r) / √((d : ℝ) / (d - 1))) :
          Measure Configuration))
        ∂(Measure.infinitePi fun j : ℕ => gaussianReal 0 ((d⁻¹) ^ (j + 1))))) := by
  sorry

/-- **Singular values at the effective radius.** For `|z_r| = 1` and the points `√(λ/d) z_r`, where
`λ` is the Perron eigenvalue of the same graph, the limits are independent Ginibre edge laws with parameter
zero, independent of the Gaussian pair. The fluctuation of the Perron eigenvalue is thus the whole random
shift in `singular_values_deterministic_shift`. -/
theorem singular_values_perron_radius (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    (unit : ∀ r n, ‖z r n‖ = 1) (F : ((ℝ × ℝ) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F ((perronFluctuation d A, edgeFluctuation d A),
        fun r => configuration (edgeMatrix d (√(perronRoot A / d) * z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) 0 : Measure Configuration)) ∂gaussianPair d)) := by
  sorry

end SparseEdge.SingularValueLimits
