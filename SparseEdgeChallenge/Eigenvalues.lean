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
# Eigenvalues and eigenvector overlaps at the spectral edge of sparse random digraphs

Full edge universality of the eigenvalues fails for directed Erdős–Rényi graphs of fixed mean degree `d > 1`,
because the edge of the spectrum has a random displacement of the order of the eigenvalue spacing. It comes
from the fluctuation of the Perron eigenvalue `λ` and is the same at all points of the unit circle. On the
effective edge, the circle of radius `√(λ/d)`, it is compensated, and edge universality holds.

`A` is the adjacency matrix of a random directed graph on `n → ∞` vertices. Its `n²` entries, loops included,
are independent and equal to one with probability `d/n`. The eigenvalues of `A/√d` fill the unit disk, apart
from one near `√d`, which comes from `λ ≈ d`. Near the unit circle their distances have order `n^(-1/2)`.

* `edge_law_exists`, `edge_law_proper`: the eigenvalues of complex Gaussian (Ginibre) matrices near a point at the
  edge, listed by distance from it, and all overlaps of their eigenvectors have a joint limit law `𝓔 p`. **Known**
  without overlaps: Byun, Forrester, arXiv:2211.16223v3, Prop. 2.4, and Soshnikov, arXiv:math/0002099v4, Theorem 5.
* `eigenvalues_deterministic_shift`, `eigenvalues_perron_radius`: joint limits near finitely many nonreal points,
  near the unit circle with a random parameter `p`, and on the effective edge with `p = 0`.
* `edge_mean_density`, `edge_universality_fails`: at a fixed nonreal point of the circle the limit is not a Ginibre edge
  law, for any scale and any fixed `p`. Its mean density has a wider profile. **Known**: the density for Ginibre
  matrices, Byun, Forrester, Remark 2.5.
* `edge_process_exists`, `eigenvalues_all_directions`: also `±1` and the giant component, without overlaps. **Known**:
  the correlation functions for Gaussian matrices, Borodin, Sinclair, arXiv:0805.2986v1, Theorems 12 and C.1(2).
* `giant_component`, `giant_singular_values`: spectrum, size and small singular values of the giant component.
  **Known**: its size, Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, Theorem 1, after Karp and Łuczak.

Convergence in law is written out: the expectation of every bounded continuous function converges.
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

/-- **The edge laws of eigenvalues and overlaps exist and are unique**, for every real `p`.

**Known part:** the eigenvalues alone. For `p = 0` the limit of their correlation kernel is in Byun, Forrester,
arXiv:2211.16223v3, Proposition 2.4, (2.19), and convergence in law follows by Soshnikov, arXiv:math/0002099v4,
Theorem 5. The other `p` differ by a translation by `p/2`. The limit with all overlaps is not in these sources. -/
theorem edge_law_exists (p : ℝ) : ∃! μ, IsEdgeLaw p μ := by sorry

/-- **Properties of the edge laws.** Almost surely the distances of the points from the origin are strictly
increasing and tend to infinity, and all diagonal overlaps are real and positive.

**Known part:** there are infinitely many points, no two equal: Soshnikov, arXiv:math/0002099v4, Theorem 4. The proof
of the positivity uses Bourgade, Dubach, arXiv:1801.01219v2, Theorem 2.2, on overlaps at finite size. -/
theorem edge_law_proper {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) :
    ∀ᵐ x ∂(μ : Measure Window), StrictMono (fun j => ‖x.1 j‖) ∧ Tendsto (fun j => ‖x.1 j‖) atTop atTop ∧
      ∀ j, 0 < (x.2 j j).re ∧ (x.2 j j).im = 0 := by sorry

/-! ### Eigenvalues and overlaps of the graph -/

/-- Finitely many sequences `z_r` in the plane with limits `v_r` on the unit circle. The limits are
distinct and no two of them are conjugate. A sequence with a real limit is real. -/
structure Shifts {Γ : Type*} (v : Γ → ℂ) (z : Γ → ℕ → ℂ) : Prop where
  unit : ∀ r, ‖v r‖ = 1
  distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)
  tendsto : ∀ r, Tendsto (z r) atTop (𝓝 (v r))
  real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

/-- **Eigenvalues and overlaps near deterministic points.** Let `√n (|z_r|² - 1) → Δ_r`. The fluctuations of
the Perron eigenvalue and of the number of edges, the eigenvalues of `A/√d` near `z_r` in the coordinate
`√(n/c) z̄_r (x - z_r)`, and their overlaps divided by `√(c n)` converge jointly in law, for all `r`. The
first two tend to the Gaussian pair `(P, H)`. Given the pair, the windows are independent, and the one at
`z_r` has the edge law with parameter `(P - Δ_r)/√c`. -/
theorem eigenvalues_deterministic_shift (hd : 1 < d) {𝓔 : ℝ → ProbabilityMeasure Window}
    (h𝓔 : ∀ p, IsEdgeLaw p (𝓔 p)) (hz : Shifts v z) (nonreal : ∀ r, (v r).im ≠ 0)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun r =>
        window (scaled d A) √(n / edgeConst d) √(edgeConst d * n) (z r n) (z r n)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓔 ((g.1 - Δ r) / √(edgeConst d)) : Measure Window)) ∂gaussianPair d)) := by sorry

/-- **Eigenvalues and overlaps at the effective radius.** For `|z_r| = 1` and the eigenvalues near
`√(λ/d) z_r`, where `λ` is the Perron eigenvalue of the same graph, the limits are independent edge laws with
parameter zero, independent of the Gaussian pair. -/
theorem eigenvalues_perron_radius (hd : 1 < d) {𝓔₀ : ProbabilityMeasure Window} (h𝓔 : IsEdgeLaw 0 𝓔₀)
    (hz : Shifts v z) (nonreal : ∀ r, (v r).im ≠ 0) (unit : ∀ r n, ‖z r n‖ = 1)
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun r => window (scaled d A) √(n / edgeConst d)
        √(edgeConst d * n) (z r n) (√(perronRoot A / d) * z r n)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x) ∂(Measure.pi fun _ : Γ => (𝓔₀ : Measure Window)) ∂gaussianPair d)) := by sorry

/-- The function `(1/2π) erfc (√2 x / √s)`, where `erfc y = (2/√π) ∫_y^∞ exp (-t²) dt`. -/
def meanDensity (s x : ℝ) : ℝ :=
  1 / (2 * Real.pi) * (2 / √Real.pi * ∫ t in Set.Ioi (√2 * x / √s), Real.exp (-t ^ 2))

/-- **The mean density of the limits.** Under `𝓔 p` the mean density of the points at `ξ` is
`(1/2π) erfc (√2 (Re ξ - p/2))`. For the limit of the graph at a fixed nonreal point of the circle, the mixture
of the laws `𝓔 (P/√c)`, it is `(1/2π) erfc (√2 Re ξ / √(1 + 1/d))`: the unshifted Ginibre profile, but wider.

**Known part:** the first formula. For `p = 0` it is Byun, Forrester, arXiv:2211.16223v3, (2.28) in Remark 2.5, the
diagonal of the kernel in Proposition 2.4. The other `p` follow by translation. -/
theorem edge_mean_density (hd : 1 < d) {𝓔 : ℝ → ProbabilityMeasure Window} (h𝓔 : ∀ p, IsEdgeLaw p (𝓔 p))
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∀ p, ∫⁻ x, ∑' j, f (x.1 j) ∂(𝓔 p : Measure Window) =
      ∫⁻ ξ : ℂ, .ofReal (meanDensity 1 (ξ.re - p / 2)) * f ξ) ∧
    ∫⁻ g, ∫⁻ x, ∑' j, f (x.1 j) ∂(𝓔 (g.1 / √(edgeConst d)) : Measure Window) ∂gaussianPair d =
      ∫⁻ ξ : ℂ, .ofReal (meanDensity (1 + 1 / d) ξ.re) * f ξ := by sorry

/-- **Edge universality fails for the eigenvalues.** At a nonreal point `z` of the unit circle, the points
`√(n/c) z̄ (x - z)` of the graph, multiplied by any constant `a > 0`, do not converge in law to those of the
edge law `𝓔 p` of complex Gaussian matrices, for any fixed `p`. Here `F` depends on the points alone. -/
theorem edge_universality_fails (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) (nonreal : z.im ≠ 0) {a : ℝ} (ha : 0 < a)
    {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) :
    ¬ ∀ F : (ℕ → ℂ) →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ A, F (window (scaled d A) (a * √(n / edgeConst d)) 1 z z).1 ∂graphLaw d n) atTop
        (𝓝 (∫ x, F x.1 ∂(μ : Measure Window))) := by sorry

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

/-- **The edge processes of Gaussian matrices exist**, real and complex.

**Known part:** the limits of the correlation functions. Complex matrices: Borodin, Sinclair, arXiv:0805.2986v1,
Theorem C.1(2), and Byun, Forrester, arXiv:2211.16223v3, Proposition 2.4, (2.19). Convergence in law then follows by
Soshnikov, arXiv:math/0002099v4, Theorem 5. Real matrices of even size: Borodin, Sinclair, Theorem 12. Real matrices
of odd size, and convergence in law for real matrices, are not in these theorems. -/
theorem edge_process_exists (K : Field) : ∃ ξ, IsEdgeProcess K ξ := by sorry

/-- **Eigenvalues near all points of the circle, for the graph and its giant component.** Every test function
`f_i` is summed over the eigenvalues near one direction `r i`: near `√(λ/d) z_r` if `effective i` holds and near
`z_r` otherwise, of the giant component if `sub i` holds and of the whole graph otherwise. The sums
converge jointly, with the fluctuations of the Perron eigenvalue and of the number of edges, to integrals over
independent edge processes, real at the limits `±1` and complex elsewhere. Near `z_r` all points are displaced
by `P/(2√c)`. -/
theorem eigenvalues_all_directions (hd : 1 < d) {ξ : Field → ProbabilityMeasure (Measure ℂ)}
    (hξ : ∀ K, IsEdgeProcess K (ξ K)) (hz : Shifts v z) (unit : ∀ r n, ‖z r n‖ = 1)
    {k : ℕ} (r : Fin k → Γ) (effective sub : Fin k → Bool) {f : Fin k → ℂ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) (F : ((ℝ × ℝ) × (Fin k → ℝ)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun i =>
        let w := (if effective i then (√(perronRoot A / d) : ℂ) else 1) * z (r i) n
        if sub i then linearStatistic (block (scaled d A) (giant A)) √(n / edgeConst d) (z (r i) n) w (f i)
        else linearStatistic (scaled d A) √(n / edgeConst d) (z (r i) n) w (f i)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, fun i =>
          ∫ y, f i (y + if effective i then 0 else (g.1 / (2 * √(edgeConst d)) : ℝ)) ∂(x (r i)))
        ∂(Measure.pi fun r => (ξ (if (v r).im = 0 then .real else .complex) : Measure (Measure ℂ)))
        ∂gaussianPair d)) := by sorry

/-- **The giant component.** In every graph, the eigenvalues of `A` of modulus above one are those of its block
on `giant A`, with the same multiplicities. For a constant `C` and every `ε > 0` there is `δ > 0` such that for
large `n`, with probability at least `1 - ε`, `giant A` is one strong component with at least `δ n` vertices and
every other strong component has at most `C log n` vertices.

**Known part:** the second statement, in a stronger form. The largest component has `(1 - ρ)² n + o(n)` vertices, with
`ρ = extinction d` as defined below: Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, Theorem 1. All others are cycles
or single vertices, of bounded size in probability: Łuczak, J. Graph Theory 14 (1990) 217-223, Theorem 1, quoted in
Han, arXiv:2412.01086v1, Theorem 2.3(2), and Pittel, Poole, arXiv:1405.4022v2, Section 1.1, after Karp. The first
statement follows from the block triangular form of `A`. -/
theorem giant_component (hd : 1 < d) :
    (∀ (n : ℕ) (A : Graph n), (adjacency A).charpoly.roots.filter (fun x => 1 < ‖x‖) =
      (block (adjacency A) (giant A)).charpoly.roots.filter (fun x => 1 < ‖x‖)) ∧
    ∃ C : ℝ, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (graphLaw d n).real {A |
      (∃ i, (giant A : Set (Fin n)) = component A i) ∧ δ * n ≤ (giant A).card ∧
      ∀ i ∉ giant A, (component A i).ncard ≤ C * Real.log n} := by sorry

/-- The singular values of a square matrix from the smallest to the largest, `k = 0, 1, …`. Mathlib numbers
the singular values of a linear map in decreasing order. For `k` beyond the size this is the largest one. -/
def singularValue {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (toEuclideanLin M).singularValues (Fintype.card ι - 1 - k)

/-- The smallest nonnegative solution of `x = exp (-d (1 - x))`, the extinction probability of the branching
process with Poisson(`d`) offspring. -/
def extinction (d : ℝ≥0) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ x = Real.exp (-(d * (1 - x)))}

/-- **Small singular values of the graph and of its giant component.** Let `| |z_n| - 1 | ≤ n^(-α)`, and
let `g = 1/(1 - extinction d)`. With probability tending to one, for every singular value `s_k` of `A/√d - z_n`
up to `C n^(-β)`, the giant component has more than `k` vertices, and the singular value of its block with the
same number `k` lies between `(g - ε) s_k` and `(g + ε) s_k`. -/
theorem giant_singular_values (hd : 1 < d) {z : ℕ → ℂ} {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (C : ℝ)
    (hz : ∀ᶠ n : ℕ in atTop, |‖z n‖ - 1| ≤ (n : ℝ) ^ (-α)) :
    let g : ℝ := (1 - extinction d)⁻¹
    Tendsto (fun n : ℕ => (graphLaw d n).real {A | ∀ k < n,
      let s := singularValue (scaled d A - z n • 1) k
      let σ := singularValue (block (scaled d A - z n • 1) (giant A)) k
      s ≤ C * (n : ℝ) ^ (-β) → k < (giant A).card ∧ (g - ε) * s ≤ σ ∧ σ ≤ (g + ε) * s}) atTop (𝓝 1) := by sorry

end SparseEdge.EigenvalueLimits
