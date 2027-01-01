module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section
/-!
# The definitions of `SparseEdgeChallenge.NoiseSensitivity`, repeated for the proofs

They are word for word those of the statement file and have the same imports. With the whole library
imported Lean can choose other instances, and the two copies would then differ in form.
-/

noncomputable section
namespace SparseEdge.NoiseSensitivity
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate CompactlySupported

/-! ### Windows -/

/-- The type of a window. Overlaps are recorded in complex windows only. -/
inductive Field | real | complex
/-- A window: the sum of the point masses at its points `x_i`, and the sum of those at all triples
`(x_i, x_j, o_ij)`, where `o_ij` is the overlap of `x_i` and `x_j`. -/
def Window := {w : Measure ℂ × Measure (ℂ × ℂ × ℂ) // IsLocallyFiniteMeasure w.1 ∧ IsLocallyFiniteMeasure w.2}
/-- The vague topology, given by the integrals of continuous functions with compact support. -/
instance : TopologicalSpace Window :=
  .induced (fun w (f : C_c(ℂ, ℝ) × C_c(ℂ × ℂ × ℂ, ℝ)) => (∫ x, f.1 x ∂w.1.1, ∫ x, f.2 x ∂w.1.2))
    Pi.topologicalSpace
instance : MeasurableSpace Window := borel Window
/-- The windows which consist of countably many points `x_i` with overlaps `o_ij`. -/
def configurations (K : Field) : Set Window :=
  {w | ∃ (I : Type) (_ : Countable I) (x : I → ℂ) (o : I → I → ℂ),
    w.1.1 = Measure.sum (fun i => .dirac (x i)) ∧ w.1.2 = match K with
      | .real => 0
      | .complex => Measure.sum fun p : I × I => .dirac (x p.1, x p.2, o p.1 p.2)}
/-- The window with finitely many points `x_i` and overlaps `o_ij`. -/
def finiteWindow (K : Field) {I : Type} [Fintype I] (x : I → ℂ) (o : I → I → ℂ) : Window :=
  ⟨(∑ i, .dirac (x i), match K with | .real => 0 | .complex => ∑ i, ∑ j, .dirac (x i, x j, o i j)),
    inferInstance, by cases K <;> infer_instance⟩
/-- All points displaced by `t`, with the same overlaps. -/
def Window.move (t : ℂ) (w : Window) : Window :=
  let e := Homeomorph.addRight t; let e₂ := e.prodCongr (e.prodCongr (.refl ℂ))
  ⟨(w.1.1.map e, w.1.2.map e₂), have := w.2.1; have := w.2.2
    have := Measure.IsFiniteMeasureOnCompacts.map w.1.1 e; have := Measure.IsFiniteMeasureOnCompacts.map w.1.2 e₂
    ⟨inferInstance, inferInstance⟩⟩
/-- The spectral projector of a simple eigenvalue `a`, by the adjugate matrix; zero at a multiple one. -/
def projector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (adjugate (M - a • 1)).trace⁻¹ • adjugate (M - a • 1)
/-- The eigenvalues `a` of `M` with multiplicity, at the points `s (a - b)`, with the overlaps
`Tr(Π_a Π_a'^*)/N` of their projectors. -/
def spectralWindow (K : Field) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b s : ℂ) (N : ℝ) : Window :=
  finiteWindow K (fun a : M.charpoly.roots => s * (a.1 - b))
    fun a a' => (projector M a.1 * (projector M a'.1)ᴴ).trace / N

/-! ### Correlated Ginibre matrices -/

/-- A standard Gaussian entry: `g₁`, or `(g₁ + i g₂)/√2`. -/
def Field.entry : Field → ℝ × ℝ → ℂ
  | .real, g => g.1
  | .complex, g => (g.1 + g.2 * Complex.I) / √2
/-- `m²` pairs of standard Gaussians for each copy in `ι`, and as many shared by all copies (`none`). -/
abbrev Gaussians (ι : Type) (m : ℕ) := Option ι → Fin m × Fin m → ℝ × ℝ
/-- All these Gaussians are independent. -/
def gaussians (ι : Type) [Fintype ι] (m : ℕ) : Measure (Gaussians ι m) :=
  Measure.pi fun _ => Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)
/-- The copy `i` of a Ginibre matrix. Corresponding entries of two copies have correlation `ρ`. -/
def ginibre (K : Field) {ι : Type} {m : ℕ} (ρ : unitInterval) (g : Gaussians ι m) (i : ι) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => √ρ * K.entry (g none (j, k)) + √(1 - ρ) * K.entry (g (some i) (j, k))
/-- The edge window of a Ginibre matrix `G` at the point one of the circle: the points
`√m (a - 1)` for the eigenvalues `a` of `G/√m`, with their overlaps divided by `√m`. -/
def ginibreWindow (K : Field) {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) : Window :=
  spectralWindow K ((√m : ℂ)⁻¹ • G) 1 √m √m
/-- `√n (1 - r_n) → h ∈ [0, ∞]`: the critical scaling of a correlation or of the probability to be retained. -/
def Critical (r : ℕ → unitInterval) (h : ℝ≥0∞) : Prop :=
  Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ) * (1 - (r n : ℝ)))) atTop (𝓝 h)
/-- `μ` is the critical law at `τ ∈ [0, ∞]`: the joint limit law of the edge windows of copies of
Ginibre matrices whenever their correlations satisfy `√m (1 - ρ_m) → τ`. -/
def IsCriticalLaw (K : Field) {ι : Type} [Fintype ι] (τ : ℝ≥0∞) (μ : ProbabilityMeasure (ι → Window)) : Prop :=
  ∀ ρ : ℕ → unitInterval, Critical ρ τ → ∀ F : (ι → Window) →ᵇ ℝ,
    Tendsto (fun m => ∫ g, F (fun i => ginibreWindow K (ginibre K (ρ m) g i)) ∂gaussians ι m) atTop
      (𝓝 (∫ w, F w ∂(μ : Measure (ι → Window))))

/-- One law for each number of copies, each type of window and each `τ`. -/
abbrev Family := ∀ k : ℕ, Field → ℝ≥0∞ → ProbabilityMeasure (Fin k → Window)
/-- `𝓔 k K τ` is the critical law of `k` copies. By `critical_law_exists` there is one such family. -/
def IsCriticalFamily (𝓔 : Family) : Prop := ∀ k K τ, IsCriticalLaw K τ (𝓔 k K τ)

/-! ### The random graph -/

/-- Directed graphs on `n` vertices, loops allowed: `A i j` tells whether there is an edge `i → j`. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
/-- The random graph in which the `n²` possible edges exist independently with probability `p`. -/
def randomGraph (p : unitInterval) (n : ℕ) : Measure (Graph n) :=
  .pi fun _ => .pi fun _ => bernoulliMeasure true false p
/-- The edge probability `d/n`. For `1 ≤ n < d` it is replaced by one. -/
def edgeProb (d : ℝ≥0) (n : ℕ) : unitInterval :=
  ⟨min ((d : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
/-- The adjacency matrix, with entries zero and one. -/
def adjacency {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => if A i j then 1 else 0
/-- The Perron eigenvalue `λ`: the spectral radius of the adjacency matrix over the complex numbers. -/
def perronRoot {n : ℕ} (A : Graph n) : ℝ := (spectralRadius ℂ ((adjacency A).map ((↑) : ℝ → ℂ))).toReal
/-- The fluctuation of the Perron eigenvalue, `√n (λ/d - 1)`. -/
def perronFluctuation (d : ℝ≥0) {n : ℕ} (A : Graph n) : ℝ := √n * (perronRoot A / d - 1)
/-- Windows are measured from the circle of effective radius `√(λ/d)`, or from the unit circle. -/
inductive Circle | effective | unit
/-- Real windows are used at the two real points `±1` of the circle, complex ones elsewhere. -/
def fieldAt (v : ℂ) : Field := if v.im = 0 then .real else .complex
/-- The window in the direction `z`: the points `√(n/c) z̄ (a - R z)` for the eigenvalues `a` of `A/√d`, with the
overlaps divided by `√(c n)`. Here `c = d/(d-1)`, and `R` is the radius of the circle. -/
def graphWindow (d : ℝ≥0) (C : Circle) (K : Field) (z : ℂ) {n : ℕ} (A : Graph n) : Window :=
  let c : ℝ := d / (d - 1)
  let R : ℝ := match C with | .effective => √(perronRoot A / d) | .unit => 1
  spectralWindow K ((√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ)) (R * z) (√(n / c) * conj z) √(c * n)
/-- Admissible directions: finitely many sequences `z_r` on the unit circle. Their limits `v_r` are
distinct and no two of them are conjugate. A sequence with a real limit is real. -/
structure Directions {Γ : Type} (v : Γ → ℂ) (z : Γ → ℕ → ℂ) : Prop where
  unit : ∀ r n, ‖z r n‖ = 1
  distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)
  tendsto : ∀ r, Tendsto (z r) atTop (𝓝 (v r))
  real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0
/-- The windows of the graph in all directions. -/
def windows (d : ℝ≥0) (C : Circle) {Γ : Type} (v : Γ → ℂ) (z : Γ → ℕ → ℂ) {n : ℕ} (A : Graph n)
    (r : Γ) : Window := graphWindow d C (fieldAt (v r)) (z r n) A

/-! ### Replaced and missing edges -/

/-- A graph `A`, marks `M` that retain each entry with probability `r`, and an independent graph `A'`. -/
def redrawLaw (d : ℝ≥0) (r : unitInterval) (n : ℕ) : Measure (Graph n × Graph n × Graph n) :=
  (randomGraph (edgeProb d n) n).prod ((randomGraph r n).prod (randomGraph (edgeProb d n) n))
/-- The redrawn copy of `A`: the entries without a mark are replaced by those of `A'`. -/
def redraw {n : ℕ} (A M A' : Graph n) : Graph n := fun i j => if M i j then A i j else A' i j
/-- The probability `(p - r p)/(1 - r p)` that an edge exists, given that it is not known. -/
def missingProb (p r : unitInterval) : unitInterval :=
  have h : (r : ℝ) * p ≤ p := mul_le_of_le_one_left p.2.1 r.2.2
  ⟨(p - r * p) / (1 - r * p), div_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (h.trans p.2.2)),
    div_le_one_of_le₀ (by linarith [p.2.2]) (sub_nonneg.2 (h.trans p.2.2))⟩
/-- A known graph `B`, which has each edge of the whole graph with probability `r`, and `k` samples `E_i` of
the missing edges. Given `B`, the completions `B ∪ E_i` are independent with the conditional law of the whole graph. -/
def completionLaw (d : ℝ≥0) (r : unitInterval) (k n : ℕ) : Measure (Graph n × (Fin k → Graph n)) :=
  (randomGraph (r * edgeProb d n) n).prod (.pi fun _ => randomGraph (missingProb (edgeProb d n) r) n)
/-- The union of two graphs. -/
def union {n : ℕ} (B E : Graph n) : Graph n := fun i j => B i j || E i j
/-- The limiting experiment for `k` copies at `h`: the limit `P` of the fluctuations of the Perron
eigenvalues, Gaussian with variance `1/(d-1)`, and independent critical laws at `h/√c` in all directions. -/
def limitLaw (𝓔 : Family) (d : ℝ≥0) {Γ : Type} [Fintype Γ] (v : Γ → ℂ) (k : ℕ) (h : ℝ≥0∞) :
    Measure (ℝ × (Γ → Fin k → Window)) :=
  (gaussianReal 0 (1 / (d - 1))).prod (.pi fun s => 𝓔 k (fieldAt (v s)) (h / ENNReal.ofReal √((d : ℝ) / (d - 1))))
/-- The windows of the copy `i` in the limit: those of the critical law on the effective circle, and
displaced by `P/(2√c)` on the unit circle. -/
def limitWindows (d : ℝ≥0) (C : Circle) {Γ : Type} {k : ℕ} (x : ℝ × (Γ → Fin k → Window)) (i : Fin k)
    (s : Γ) : Window := match C with
  | .effective => x.2 s i
  | .unit => (x.2 s i).move ((x.1 / (2 * √((d : ℝ) / (d - 1))) : ℝ) : ℂ)

variable {𝓔 : Family} {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval}
  {h : ℝ≥0∞} {C : Circle} {Y : (Γ → Window) → ℝ}

/-- The path sum of a graph with edge probability `p`: the sum of `n^(-1/2) d^(-k) ∏ (B_e - p)` over the
directed paths with distinct vertices and `k ≥ 1` steps `e`. -/
def pathSum (d : ℝ≥0) (p : ℝ) {n : ℕ} (B : Graph n) : ℝ :=
  ∑ k ∈ Finset.range n, (√n * (d : ℝ) ^ (k + 1))⁻¹ *
    ∑ x : Fin (k + 2) ↪ Fin n, ∏ l : Fin (k + 1), (adjacency B (x l.castSucc) (x l.succ) - p)

/-! ### Local statistics, given the known graph -/

/-- The conditional mean of `f`, given the known graph `B`: the mean over the missing edges. -/
def conditionalMean (d : ℝ≥0) (r : unitInterval) {n : ℕ} (f : Graph n → ℝ) (B : Graph n) : ℝ :=
  ∫ E, f (union B E) ∂randomGraph (missingProb (edgeProb d n) r) n
/-- A local statistic `Y`, such as the indicator that a disk in a complex window contains an eigenvalue: bounded,
measurable, and continuous, along windows that consist of points, at almost every limiting family of windows. -/
structure IsLocalStatistic (𝓔 : Family) (d : ℝ≥0) (v : Γ → ℂ) (C : Circle) (Y : (Γ → Window) → ℝ) : Prop where
  measurable : Measurable Y
  bounded : ∃ B, ∀ w, |Y w| ≤ B
  continuous : ∀ᵐ x ∂limitLaw 𝓔 d v 1 0,
    ContinuousWithinAt Y {w | ∀ s, w s ∈ configurations (fieldAt (v s))} (limitWindows d C x 0)

section
variable (𝓔) (d) (v) (C) (Y)
/-- The mean `Q(p)` of `Y` in the limit, given `P = p`. On the effective circle it is constant. -/
def limitMean (p : ℝ) : ℝ := ∫ x, Y (limitWindows d C (p, x.2) 0) ∂limitLaw 𝓔 d v 1 0
/-- The mean covariance `L(h)` of the values of `Y` for two copies at `h`, given `P`. Since the copies are
equal at `h = 0`, the mean variance of `Y` given `P` is `L(0)`. -/
def covariance (h : ℝ≥0∞) : ℝ :=
  ∫ x, ∏ i, (Y (limitWindows d C x i) - limitMean 𝓔 d v C Y x.1) ∂limitLaw 𝓔 d v 2 h
/-- The statistic of the graph minus its mean given the path sum, `Y - Q(Z)`. -/
def residual (z : Γ → ℕ → ℂ) {n : ℕ} (A : Graph n) : ℝ :=
  Y (windows d C v z A) - limitMean 𝓔 d v C Y (pathSum d (edgeProb d n) A)
end

/-- The mean square of the part of degree `k` of a function of the graph: the sum of the squares of its
coefficients for the products of `k` distinct normalized entries `(A_e - p)/√(p(1-p))`. -/
def degreeMass (p : unitInterval) {n : ℕ} (f : Graph n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n × Fin n) with S.card = k,
    (∫ A, f A * ∏ e ∈ S, (adjacency A e.1 e.2 - p) / √(p * (1 - p)) ∂randomGraph p n) ^ 2

/-! ### Small singular values -/

/-- The smoothed number of singular values `σ` of `s (M - b)` below `κ`: the sum of `κ²/(σ² + κ²)`. -/
def smoothedCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) (s κ : ℝ) : ℝ :=
  let K := (s : ℂ) • (M - b • 1)
  ((κ : ℂ) ^ 2 • (K * Kᴴ + (κ : ℂ) ^ 2 • 1)⁻¹).trace.re

end SparseEdge.NoiseSensitivity
