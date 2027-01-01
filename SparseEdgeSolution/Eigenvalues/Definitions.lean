module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Definitions for the solution

They are the definitions of `SparseEdgeChallenge.Eigenvalues`, copied word for word. This file has the same
imports, so that both files give the same terms.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate ContDiff

/-! ### The random graph -/

/-- Directed graphs on `n` vertices, loops allowed: `A i j` is true if there is an edge `i → j`. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
/-- The edge probability `d/n`. For `1 ≤ n < d` it is replaced by one. -/
def edgeProb (d : ℝ≥0) (n : ℕ) : unitInterval :=
  ⟨min ((d : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
/-- The law of the random graph: all `n²` possible edges are independent with probability `d/n`. -/
def graphLaw (d : ℝ≥0) (n : ℕ) : Measure (Graph n) :=
  Measure.pi fun _ => Measure.pi fun _ => bernoulliMeasure true false (edgeProb d n)
/-- The adjacency matrix, with entries zero and one. -/
def adjacency {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if A i j then 1 else 0
/-- The matrix `A/√d`. -/
def scaled (d : ℝ≥0) {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℂ := ((√d)⁻¹ : ℂ) • adjacency A
/-- The Perron eigenvalue `λ`: the spectral radius of the adjacency matrix. -/
def perronRoot {n : ℕ} (A : Graph n) : ℝ := (spectralRadius ℂ (adjacency A)).toReal

/-- The fluctuations of the Perron eigenvalue, `√n (λ/d - 1)`, and of the number of edges,
`(number of edges - n d)/√(n d)`. -/
def fluctuations (d : ℝ≥0) {n : ℕ} (A : Graph n) : ℝ × ℝ :=
  (√n * (perronRoot A / d - 1), ((∑ i, ∑ j, if A i j then 1 else 0) - n * d) / √(n * d))

/-- The law of a centered Gaussian pair `(P, H)` with `Var P = 1/(d-1)`, `Var H = 1`, `Cov (P, H) = 1/√d`. -/
def gaussianPair (d : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun g =>
    (√(1 / ((d : ℝ) - 1) - 1 / d) * g.1 + g.2 / √d, g.2)
/-- The constant `c = d/(d-1)`. -/
def edgeConst (d : ℝ≥0) : ℝ := d / (d - 1)

/-! ### Eigenvalues and overlaps near a point -/

section Windows
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
/-- The eigenvalues of `M`, repeated by algebraic multiplicity, in the order of their distances from `w`.
Eigenvalues at the same distance are listed in some fixed order. -/
def nearest (w : ℂ) : Fin n → ℂ :=
  Classical.epsilon fun l => M.charpoly.roots = Finset.univ.val.map l ∧ Monotone fun j => ‖l j - w‖
/-- The spectral projector `v ℓ*` of a simple eigenvalue `x`, where `M v = x v`, `ℓ* M = x ℓ*` and
`ℓ* v = 1`, written with the adjugate of `x - M`. It is zero at a multiple eigenvalue. -/
def projector (x : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((x • 1 - M).adjugate.trace)⁻¹ • (x • 1 - M).adjugate
/-- The overlap `Tr (Π_x Π_y*) = (ℓ_x* ℓ_y) (v_y* v_x)` of the eigenvectors of two eigenvalues. For `x = y` it
is the squared condition number `‖ℓ_x‖² ‖v_x‖²` of the eigenvalue. -/
def overlap (x y : ℂ) : ℂ := (projector M x * (projector M y)ᴴ).trace

/-- A list of points `x₀, x₁, …` and a matrix of overlaps. The topology is the product topology, so
convergence means that every `x_j` and every overlap converges. -/
abbrev Window := (ℕ → ℂ) × (ℕ → ℕ → ℂ)
/-- The eigenvalues `x` of `M` near the point `w`, in the coordinate `a ū (x - w)`, by distance from `w`, and
all their overlaps divided by `b`. The entries with an index `≥ n` are zero. They play no role as `n → ∞`. -/
def window (a b : ℝ) (u w : ℂ) : Window :=
  (fun j => if h : j < n then a * conj u * (nearest M w ⟨j, h⟩ - w) else 0,
    fun j k => if h : j < n ∧ k < n then
      overlap M (nearest M w ⟨j, h.1⟩) (nearest M w ⟨k, h.2⟩) / b else 0)

end Windows
/-- The sum of `f` over the eigenvalues of `M`, with multiplicity, in the same coordinate `a ū (x - w)`. -/
def linearStatistic {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (a : ℝ) (u w : ℂ)
    (f : ℂ → ℝ) : ℝ := (M.charpoly.roots.map fun x => f (a * conj u * (x - w))).sum

/-! ### Gaussian matrices -/
/-- The type of a Gaussian matrix. -/
inductive Field
  | real
  | complex
/-- A standard Gaussian entry from two independent standard real Gaussians: `g₁`, or `(g₁ + i g₂)/√2`. -/
def Field.entry : Field → ℝ × ℝ → ℂ
  | .real, g => g.1
  | .complex, g => (g.1 + g.2 * Complex.I) / √2
/-- The law of `m²` independent pairs of independent standard real Gaussians. -/
def gaussians (m : ℕ) : Measure (Fin m × Fin m → ℝ × ℝ) :=
  Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)
/-- The matrix `G/√m`, where `G` has independent standard Gaussian entries. -/
def ginibre (K : Field) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  ((√m)⁻¹ : ℂ) • Matrix.of fun i j => K.entry (g (i, j))

/-- `μ` is the edge law with parameter `p`: the limit law of the eigenvalues of complex matrices `G/√m` near
`ζ_m`, at the scale `m^(-1/2)`, with their overlaps divided by `√m`, for every sequence with
`√m (|ζ_m|² - 1) → -p`. A larger `p` means that `ζ_m` lies deeper inside the unit disk. -/
def IsEdgeLaw (p : ℝ) (μ : ProbabilityMeasure Window) : Prop :=
  ∀ ζ : ℕ → ℂ, Tendsto (fun m : ℕ => √m * (‖ζ m‖ ^ 2 - 1)) atTop (𝓝 (-p)) →
    ∀ F : Window →ᵇ ℝ,
      Tendsto (fun m : ℕ => ∫ g, F (window (ginibre .complex g) (√m) (√m) (ζ m) (ζ m)) ∂gaussians m)
        atTop (𝓝 (∫ x, F x ∂(μ : Measure Window)))

/-! ### Eigenvalues and overlaps of the graph -/

/-- Finitely many sequences `z_r` in the plane with limits `v_r` on the unit circle. The limits are
distinct and no two of them are conjugate. A sequence with a real limit is real. -/
structure Shifts {Γ : Type*} (v : Γ → ℂ) (z : Γ → ℕ → ℂ) : Prop where
  unit : ∀ r, ‖v r‖ = 1
  distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)
  tendsto : ∀ r, Tendsto (z r) atTop (𝓝 (v r))
  real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

/-- The function `(1/2π) erfc (√2 x / √s)`, where `erfc y = (2/√π) ∫_y^∞ exp (-t²) dt`. -/
def meanDensity (s x : ℝ) : ℝ :=
  1 / (2 * Real.pi) * (2 / √Real.pi * ∫ t in Set.Ioi (√2 * x / √s), Real.exp (-t ^ 2))

/-! ### The giant strong component and all directions -/

/-- The strong component of `i`: the vertices with a directed path from `i` and one back to `i`. -/
def component {n : ℕ} (A : Graph n) (i : Fin n) : Set (Fin n) :=
  {j | Relation.ReflTransGen (fun a b => A a b = true) i j ∧ Relation.ReflTransGen (fun a b => A a b = true) j i}

open Classical in
/-- The vertices whose strong component has more edges than vertices. By `giant_component` this is a single
component with high probability, of linear size, and all others have at most `C log n` vertices. -/
def giant {n : ℕ} (A : Graph n) : Finset (Fin n) :=
  {i | (component A i).ncard < {e : Fin n × Fin n | e.1 ∈ component A i ∧ e.2 ∈ component A i ∧ A e.1 e.2}.ncard}

/-- The block of a matrix on a set of vertices. -/
def block {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (H : Finset (Fin n)) : Matrix H H ℂ :=
  M.submatrix Subtype.val Subtype.val

/-- `ξ` is a law of the edge process of real or complex Gaussian matrices. This is a random measure on the
plane, with integer values on bounded sets. For all smooth functions `f_i` with compact support, the sums of
`f_i (√m (x - 1))` over the eigenvalues `x` of `G/√m` converge jointly in law to its integrals. -/
def IsEdgeProcess (K : Field) (ξ : ProbabilityMeasure (Measure ℂ)) : Prop :=
  (∀ᵐ x ∂(ξ : Measure (Measure ℂ)), ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ k : ℕ, x B = (k : ℝ≥0∞)) ∧
  ∀ (k : ℕ) (f : Fin k → ℂ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
    ∀ F : (Fin k → ℝ) →ᵇ ℝ,
      Tendsto (fun m : ℕ => ∫ g, F (fun i => linearStatistic (ginibre K g) √m 1 1 (f i)) ∂gaussians m)
        atTop (𝓝 (∫ x, F (fun i => ∫ y, f i y ∂x) ∂(ξ : Measure (Measure ℂ))))

/-- The singular values of a square matrix from the smallest to the largest, `k = 0, 1, …`. Mathlib numbers
the singular values of a linear map in decreasing order. For `k` beyond the size this is the largest one. -/
def singularValue {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (toEuclideanLin M).singularValues (Fintype.card ι - 1 - k)

/-- The smallest nonnegative solution of `x = exp (-d (1 - x))`, the extinction probability of the branching
process with Poisson(`d`) offspring. -/
def extinction (d : ℝ≥0) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ x = Real.exp (-(d * (1 - x)))}

end SparseEdge.EigenvalueLimits
