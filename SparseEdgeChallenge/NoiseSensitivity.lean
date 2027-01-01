module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section
/-!
# Noise sensitivity at the spectral edge of sparse random digraphs

The adjacency matrix `A` has independent entries, equal to one with probability `d/n`, for a fixed `d > 1`. If many
more than `√n` of the about `dn` edges are replaced at random, the eigenvalues of `A/√d` near finitely many points of
the edge, at the scale `n^(-1/2)`, are asymptotically independent before and after. They are measured from the effective
edge, the circle of radius `√(λ/d)`. This circle is stable if a vanishing fraction of the edges is replaced. If a fixed
fraction, less than one, is replaced, the radii before and after are correlated. The small singular values of `A/√d - z`
have the same threshold, for samples of the graph given a part of its edges.

**Known parts.** They concern a single Gaussian matrix. The docstrings say exactly which part is meant, and which parts
for a single matrix or a single graph are results of the entries `singular-values` (`SparseEdge.SingularValueLimits`)
and `eigenvalues` (`SparseEdge.EigenvalueLimits`).
* `critical_law_exists`, `critical_law_proper`: the eigenvalues at the edge. Borodin, Sinclair, arXiv:0805.2986v1,
  Theorem 12 (real, even size) and Theorem C.1(2) (complex). Soshnikov, arXiv:math/0002099v4, Theorems 4(d) and 5.
* `singular_values_limit`: the small singular values. Forrester, Liu, arXiv:1503.07955v2, Theorem 1.2 (complex, limit
  of the kernel). Cipolloni, Erdős, Schröder, arXiv:2105.13720v2, Theorem 2.1 (real, limit of the density).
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

/-- **The critical laws exist and are unique**, for any finite number of copies.

**Known part:** the eigenvalues of one matrix. For complex matrices the limits of the correlation functions are Borodin,
Sinclair, arXiv:0805.2986v1, Theorem C.1(2), and convergence in law follows by Soshnikov, arXiv:math/0002099v4,
Theorem 5. For real matrices of even size the limits of the correlation functions are Borodin, Sinclair, Theorem 12.
The other limits for one matrix are in the entry `eigenvalues`, `SparseEdge.EigenvalueLimits`: `edge_process_exists`
for the eigenvalues, and `edge_law_exists` at `p = 0` for a complex matrix with its overlaps. The limit for one matrix
gives those for equal copies, `ρ_m = 1`, and for independent copies, `ρ_m = 0`. The limit for all other correlations is
proved here, also for `τ = 0` and `τ = ∞`. -/
theorem critical_law_exists (K : Field) (ι : Type) [Fintype ι] (τ : ℝ≥0∞) :
    ∃! μ : ProbabilityMeasure (ι → Window), IsCriticalLaw K τ μ := by sorry

/-- One law for each number of copies, each type of window and each `τ`. -/
abbrev Family := ∀ k : ℕ, Field → ℝ≥0∞ → ProbabilityMeasure (Fin k → Window)
/-- `𝓔 k K τ` is the critical law of `k` copies. By `critical_law_exists` there is one such family. -/
def IsCriticalFamily (𝓔 : Family) : Prop := ∀ k K τ, IsCriticalLaw K τ (𝓔 k K τ)

/-- **Structure of the critical laws.** Almost surely each window consists of countably many points with
their overlaps, and the points of a complex window are distinct. The law of one copy does not depend on
`τ`. The copies are equal at `τ = 0` and independent at `τ = ∞`.

**Known part:** the points of a complex window are distinct, since the limit is a determinantal process: Borodin,
Sinclair, arXiv:0805.2986v1, Theorem C.1(2), and Soshnikov, arXiv:math/0002099v4, Theorem 4(d). The whole first claim
concerns one matrix. That the limit consists of points, with their overlaps, is contained in `edge_process_exists` and,
for complex matrices, in `edge_law_exists` and `edge_law_proper` at `p = 0`, entry `eigenvalues`. One copy has the same
law for every `ρ`, so its limit does not depend on `τ`. The claims on `τ = 0` and `τ = ∞` follow from the definition with
`ρ_m = 1` and `ρ_m = 0`. That other correlations have the same limits is `critical_law_exists`. -/
theorem critical_law_proper {𝓔 : Family} (h𝓔 : IsCriticalFamily 𝓔) (k : ℕ) (K : Field) :
    (∀ τ, ∀ᵐ w ∂(𝓔 k K τ : Measure (Fin k → Window)), ∀ i, w i ∈ configurations K ∧
      (K = .complex → ∀ a, (w i).1.1 {a} ≤ 1)) ∧
    (∀ τ i, (𝓔 k K τ : Measure (Fin k → Window)).map (· i) = (𝓔 1 K 0 : Measure (Fin 1 → Window)).map (· 0)) ∧
    (∀ᵐ w ∂(𝓔 k K 0 : Measure (Fin k → Window)), ∀ i j, w i = w j) ∧
    (𝓔 k K ∞ : Measure (Fin k → Window)) =
      Measure.pi fun _ => (𝓔 1 K 0 : Measure (Fin 1 → Window)).map (· 0) := by sorry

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

/-- **Replaced edges.** Let `√n (1 - r_n) → h ∈ [0, ∞]`. The windows of a graph and of its redrawn copy, each on
its effective circle, converge jointly to the critical laws at `h/√c`. In the limit they are equal for `h = 0`,
independent for `h = ∞`, and those of correlated Ginibre matrices in between.

The limit for one graph is in `SparseEdge.EigenvalueLimits`, entry `eigenvalues`: `eigenvalues_perron_radius` for
nonreal limits `v_s`, with the overlaps, and `eigenvalues_all_directions` for all directions, without them. If real and
nonreal limits occur together, the joint limit with the overlaps is not contained there. The limit for one graph gives
the cases `r_n = 1` and `r_n = 0`. -/
theorem redraw_limit (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (hr : Critical r h)
    (F : (Fin 2 → Γ → Window) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F ![windows d .effective v z ω.1, windows d .effective v z (redraw ω.1 ω.2.1 ω.2.2)]
        ∂redrawLaw d (r n) n) atTop (𝓝 (∫ x, F (limitWindows d .effective x) ∂limitLaw 𝓔 d v 2 h)) := by sorry

/-- **Missing edges.** The windows of `k` completions of one known graph, each on its effective circle, converge
jointly to the critical laws at `h/√c`. A single completion has the law of the whole graph. So for `k = 1` this is the
limit for one graph, with the sources given at `redraw_limit`. -/
theorem completion_limit_effective (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (hr : Critical r h)
    (k : ℕ) (F : (Fin k → Γ → Window) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (fun i => windows d .effective v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, F (limitWindows d .effective x) ∂limitLaw 𝓔 d v k h)) := by sorry

/-- **Completions on either circle, with their Perron eigenvalues.** Suppose in addition that eventually
`√n (1 - r_n) ≤ n^θ` with some `θ < 1/16`, which holds if `h < ∞`. Then the windows converge jointly with
the fluctuations of the Perron eigenvalues, which have the same limit for all completions.

For `k = 1` this is the limit for one graph, in `SparseEdge.EigenvalueLimits`, entry `eigenvalues`:
`eigenvalues_deterministic_shift` and `eigenvalues_perron_radius` for nonreal limits `v_s`, with the overlaps, and
`eigenvalues_all_directions` for all directions, without them. If real and nonreal limits occur together, the joint limit
with the overlaps is not contained there. -/
theorem completion_limit (C : Circle) (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (hr : Critical r h)
    {θ : ℝ} (hθ : θ < 1 / 16) (early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ)
    (k : ℕ) (F : ((Fin k → ℝ) × (Fin k → Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (fun i => perronFluctuation d (union ω.1 (ω.2 i)),
        fun i => windows d C v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, F (fun _ => x.1, limitWindows d C x) ∂limitLaw 𝓔 d v k h)) := by sorry

/-- The path sum of a graph with edge probability `p`: the sum of `n^(-1/2) d^(-k) ∏ (B_e - p)` over the
directed paths with distinct vertices and `k ≥ 1` steps `e`. -/
def pathSum (d : ℝ≥0) (p : ℝ) {n : ℕ} (B : Graph n) : ℝ :=
  ∑ k ∈ Finset.range n, (√n * (d : ℝ) ^ (k + 1))⁻¹ *
    ∑ x : Fin (k + 2) ↪ Fin n, ∏ l : Fin (k + 1), (adjacency B (x l.castSucc) (x l.succ) - p)

/-- **The effective edge is stable** if a vanishing fraction of the edges is missing or replaced, `r_n → 1`. The
path sum of the known graph and the fluctuation of the Perron eigenvalue of the whole graph differ by an error
that tends to zero in probability. So do the fluctuations for a graph and its redrawn copy. -/
theorem edge_stable (hd : 1 < d) (hr : Tendsto r atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (completionLaw d (r n) 1 n).real {ω | ε ≤ |perronFluctuation d (union ω.1 (ω.2 0)) -
      pathSum d (r n * edgeProb d n) ω.1|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (redrawLaw d (r n) n).real {ω | ε ≤ |perronFluctuation d (redraw ω.1 ω.2.1 ω.2.2) -
      perronFluctuation d ω.1|}) atTop (𝓝 0) := by sorry

/-- **A fixed fraction of the edges is replaced.** Let `r ∈ [0, 1]` be fixed. The fluctuations of the Perron eigenvalue
for a graph and its redrawn copy converge jointly to a Gaussian pair. Both have variance `1/(d-1)`, and their
correlation is `r(d-1)/(d-r)`. For `r < 1` the windows on the effective circles become independent, which is
`redraw_limit` for `h = ∞`. The limit law for one graph is part of `singular_values_deterministic_shift`,
`SparseEdge.SingularValueLimits`, entry `singular-values`. It gives the cases `r = 1` and `r = 0`. -/
theorem edge_correlated (hd : 1 < d) (r : unitInterval) (F : ℝ × ℝ →ᵇ ℝ) :
    let ρ : ℝ := r * (d - 1) / (d - r)
    Tendsto (fun n => ∫ ω, F (perronFluctuation d ω.1, perronFluctuation d (redraw ω.1 ω.2.1 ω.2.2)) ∂redrawLaw d r n)
      atTop (𝓝 (∫ x, F (x.1, ρ * x.1 + √(1 - ρ ^ 2) * x.2)
        ∂(gaussianReal 0 (1 / (d - 1))).prod (gaussianReal 0 (1 / (d - 1))))) := by sorry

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

/-- **Many missing edges.** Let `√n (1 - r_n) → ∞`. On the effective circle the conditional mean of `Y`
tends in mean square to the constant `Q`. On the unit circle, if also `r_n → 1`, it is asymptotically `Q` at the
path sum of the known graph. -/
theorem conditional_mean_lost (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r ∞) (unit : C = .unit → Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ B, (conditionalMean d (r n) (fun A => Y (windows d C v z A)) B -
        limitMean 𝓔 d v C Y (pathSum d (r n * edgeProb d n) B)) ^ 2 ∂randomGraph (r n * edgeProb d n) n)
      atTop (𝓝 0) := by sorry

/-- **A local statistic after a fixed fraction of the edges is replaced.** Let `r < 1` be fixed. Given `A`,
the mean of `Y` for the redrawn copy is asymptotically, in mean square, the mean of `Q` over a Gaussian variable. The
mean of this variable is the path sum of `A` with the additional weight `r^k` for paths with `k` steps, so `d` is
replaced by `d/r`. For `r = 0` this sum is zero. The variance is `1/(d-1) - r²/(d-r²)`. -/
theorem fixed_fraction (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) {r : unitInterval} (hr : r < 1) :
    Tendsto (fun n => ∫ A, ((∫ x, Y (windows d C v z (redraw A x.1 x.2))
          ∂(randomGraph r n).prod (randomGraph (edgeProb d n) n)) -
        ∫ p, limitMean 𝓔 d v C Y p ∂gaussianReal (pathSum (d / unitInterval.toNNReal r) (edgeProb d n) A)
          (1 / ((d : ℝ) - 1) - r ^ 2 / (d - r ^ 2)).toNNReal) ^ 2 ∂randomGraph (edgeProb d n) n)
      atTop (𝓝 0) := by sorry

/-- **The share of the known graph.** Let `√n (1 - r_n) → h ∈ [0, ∞]`. The mean square of the residual tends to
`L(0)`, and that of its conditional mean to `L(h)`. If `L(0) > 0` and `0 < h < ∞`, then `0 < L(h) < L(0)`: the
known graph determines a part of the residual, but not all of it. The first limit concerns one graph. On the effective
circle it follows from the limit for one graph, with the sources given at `redraw_limit`. -/
theorem conditional_mean_critical (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r h) :
    Tendsto (fun n => ∫ A, residual 𝓔 d v C Y z A ^ 2 ∂randomGraph (edgeProb d n) n) atTop
      (𝓝 (covariance 𝓔 d v C Y 0)) ∧
    Tendsto (fun n => ∫ B, conditionalMean d (r n) (residual 𝓔 d v C Y z) B ^ 2
      ∂randomGraph (r n * edgeProb d n) n) atTop (𝓝 (covariance 𝓔 d v C Y h)) ∧
    covariance 𝓔 d v C Y ∞ = 0 ∧ (0 < covariance 𝓔 d v C Y 0 → h ≠ 0 → h ≠ ∞ →
      0 < covariance 𝓔 d v C Y h ∧ covariance 𝓔 d v C Y h < covariance 𝓔 d v C Y 0) := by sorry

/-- **A local statistic with `L(0) > 0`** exists for any `d`, if a direction has a nonreal limit.

The proof uses the mean density of the complex windows, which is known: Byun, Forrester, arXiv:2211.16223v3, (2.28) in
Remark 2.5. It is also `edge_mean_density` at `p = 0`, `SparseEdge.EigenvalueLimits`, entry `eigenvalues`. -/
theorem exists_covariance_pos (C : Circle) (h𝓔 : IsCriticalFamily 𝓔) (nonreal : ∃ s, (v s).im ≠ 0) :
    ∃ Y, IsLocalStatistic 𝓔 d v C Y ∧ 0 < covariance 𝓔 d v C Y 0 := by sorry

/-- **The law of the conditional mean.** Let `√n (1 - r_n) → h < ∞`. The conditional mean of `Y` converges in
law. The limit is the only probability measure on `ℝ` whose `k`-th moment, for every `k`, is the mean of
the product of the values of `Y` for `k` copies at `h`. -/
theorem conditional_mean_law (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r h) (finite : h ≠ ∞) :
    ∃ π : ProbabilityMeasure ℝ, (∀ π' : ProbabilityMeasure ℝ, π' = π ↔ ∀ k : ℕ,
        Integrable (· ^ k) (π' : Measure ℝ) ∧ ∫ y, y ^ k ∂(π' : Measure ℝ) =
          ∫ x, ∏ i, Y (limitWindows d C x i) ∂limitLaw 𝓔 d v k h) ∧
      ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ B, F (conditionalMean d (r n) (fun A => Y (windows d C v z A)) B)
        ∂randomGraph (r n * edgeProb d n) n) atTop (𝓝 (∫ y, F y ∂(π : Measure ℝ))) := by sorry

/-- The mean square of the part of degree `k` of a function of the graph: the sum of the squares of its
coefficients for the products of `k` distinct normalized entries `(A_e - p)/√(p(1-p))`. -/
def degreeMass (p : unitInterval) {n : ℕ} (f : Graph n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n × Fin n) with S.card = k,
    (∫ A, f A * ∏ e ∈ S, (adjacency A e.1 e.2 - p) / √(p * (1 - p)) ∂randomGraph p n) ^ 2

/-- **The degrees of the residual are of order `√n`.** The measures with the mean square of its part of
degree `k` at the points `k/√n` converge weakly on `[0, ∞]` to a measure `σ` with no mass at `0` and
`∞`. The covariance `L(h)` is its Laplace transform. -/
theorem degree_law (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) :
    ∃ σ : FiniteMeasure ℝ≥0∞, σ {0} = 0 ∧ σ {∞} = 0 ∧
      (∀ F : ℝ≥0∞ →ᵇ ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n ^ 2 + 1),
        degreeMass (edgeProb d n) (residual 𝓔 d v C Y z (n := n)) k * F (ENNReal.ofReal (k / √n)))
          atTop (𝓝 (∫ x, F x ∂(σ : Measure ℝ≥0∞)))) ∧
      ∀ h : ℝ≥0, ∫ x, Real.exp (-(h * x.toReal)) ∂(σ : Measure ℝ≥0∞) = covariance 𝓔 d v C Y h := by sorry

/-! ### Small singular values -/

/-- The smoothed number of singular values `σ` of `s (M - b)` below `κ`: the sum of `κ²/(σ² + κ²)`. -/
def smoothedCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) (s κ : ℝ) : ℝ :=
  let K := (s : ℂ) • (M - b • 1)
  ((κ : ℂ) ^ 2 • (K * Kᴴ + (κ : ℂ) ^ 2 • 1)⁻¹).trace.re

/-- **Small singular values.** Let `√n (1 - r_n) → h ∈ [0, ∞]`. On the unit circle suppose in addition that eventually
`√n (1 - r_n) ≤ n^θ` with some `θ < 1/16`. The smoothed counts for `k` completions converge jointly, at any widths `κ_j`
and at the points `R z + √(c/n) w_j`, with `w_j = 0` on the effective circle. The limit is that of the counts for
Ginibre matrices `G/√m` at the points `1 + v̄ w_j/√m`, with the correlations of the critical laws at `h/√c`,
independent for different directions. On the unit circle all these points are shifted by the same `-P/(2√c √m)`.

**Known part:** one Gaussian matrix, in a weaker form. For complex matrices the limit of the correlation kernel of the
squared small singular values at the edge is Forrester, Liu, arXiv:1503.07955v2, Theorem 1.2 with `r = 0` and `ν₀ = 0`.
For real matrices the limit of their density is Cipolloni, Erdős, Schröder, arXiv:2105.13720v2, Theorem 2.1.
For one offset `w` in each direction, real at `v = ±1`, the limits in law of the singular values, for one Gaussian matrix
and for one graph, are `edge_law_exists`, `singular_values_deterministic_shift` and `singular_values_perron_radius` in
`SparseEdge.SingularValueLimits`, entry `singular-values`. The joint limit for several offsets in one direction and the
limit for nonreal offsets at `±1` are not contained there. -/
theorem singular_values_limit (C : Circle) (hd : 1 < d) (hz : Directions v z) (hr : Critical r h)
    (early : C = .unit → ∃ θ < (1 / 16 : ℝ), ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ)
    (k : ℕ) {J : Type} [Fintype J] (s : J → Γ) (w : J → ℂ) (hw : C = .effective → w = 0)
    (κ : J → ℝ) (hκ : ∀ j, 0 < κ j) :
    let c : ℝ := d / (d - 1)
    ∃ μ : ProbabilityMeasure (Fin k → J → ℝ),
      (∀ ρ : ℕ → unitInterval, Critical ρ (h / ENNReal.ofReal √c) → ∀ F : (Fin k → J → ℝ) →ᵇ ℝ,
        Tendsto (fun m : ℕ => ∫ p, ∫ g, F (fun i j => smoothedCount
            ((√m : ℂ)⁻¹ • ginibre (fieldAt (v (s j))) (ρ m) (g (s j)) i)
            ((match C with | .effective => 1 | .unit => 1 - p / (2 * √c * √m)) + conj (v (s j)) * w j / √m)
            (m ^ (3 / 4 : ℝ)) (κ j))
          ∂(Measure.pi fun _ : Γ => gaussians (Fin k) m) ∂gaussianReal 0 (1 / (d - 1))) atTop
          (𝓝 (∫ y, F y ∂(μ : Measure (Fin k → J → ℝ))))) ∧
      ∀ F : (Fin k → J → ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, F (fun i j =>
          let A := union ω.1 (ω.2 i)
          let R : ℝ := match C with | .effective => √(perronRoot A / d) | .unit => 1
          smoothedCount ((√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ)) (R * z (s j) n + √(c / n) * w j)
            (c ^ (-(1 / 4) : ℝ) * n ^ (3 / 4 : ℝ)) (κ j)) ∂completionLaw d (r n) k n) atTop
        (𝓝 (∫ y, F y ∂(μ : Measure (Fin k → J → ℝ)))) := by sorry

end SparseEdge.NoiseSensitivity
