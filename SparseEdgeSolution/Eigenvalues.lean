module

public import SparseEdgeSolution.Eigenvalues.Directions
public import SparseEdgeSolution.Eigenvalues.Singular
public import SparseEdgeSolution.Eigenvalues.Universality

@[expose] public section

/-!
# Eigenvalues and overlaps of sparse random directed graphs at the edge

The proofs of the theorems of the statement file. Every theorem is stated there in the same words. The
definitions are in `SparseEdgeSolution.Eigenvalues.Definitions`.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate ContDiff

-- The statement file does not import these instances. Without them Lean elaborates the statements to the same terms.
attribute [-instance] instCommCStarAlgebraComplex Complex.instFiniteDimensionalReal

/-- **The edge laws of eigenvalues and overlaps exist and are unique**, for every real `p`.

**Known part:** the eigenvalues alone. For `p = 0` the limit of their correlation kernel is in Byun, Forrester,
arXiv:2211.16223v3, Proposition 2.4, (2.19), and convergence in law follows by Soshnikov, arXiv:math/0002099v4,
Theorem 5. The other `p` differ by a translation by `p/2`. The limit with all overlaps is not in these sources. -/
theorem edge_law_exists (p : ℝ) : ∃! μ, IsEdgeLaw p μ :=
  ⟨edge p, isEdgeLaw_edge p, fun _ h => h.eq⟩

/-- **Properties of the edge laws.** Almost surely the distances of the points from the origin are strictly
increasing and tend to infinity, and all diagonal overlaps are real and positive.

**Known part:** there are infinitely many points, no two equal: Soshnikov, arXiv:math/0002099v4, Theorem 4. The proof
of the positivity uses Bourgade, Dubach, arXiv:1801.01219v2, Theorem 2.2, on overlaps at finite size. -/
theorem edge_law_proper {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) :
    ∀ᵐ x ∂(μ : Measure Window), StrictMono (fun j => ‖x.1 j‖) ∧ Tendsto (fun j => ‖x.1 j‖) atTop atTop ∧
      ∀ j, 0 < (x.2 j j).re ∧ (x.2 j j).im = 0 :=
  h.eq ▸ edge_proper p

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
        ∂(Measure.pi fun r => (𝓔 ((g.1 - Δ r) / √(edgeConst d)) : Measure Window)) ∂gaussianPair d)) :=
  deterministic_shift hd h𝓔 hz nonreal hΔ F

/-- **Eigenvalues and overlaps at the effective radius.** For `|z_r| = 1` and the eigenvalues near
`√(λ/d) z_r`, where `λ` is the Perron eigenvalue of the same graph, the limits are independent edge laws with
parameter zero, independent of the Gaussian pair. -/
theorem eigenvalues_perron_radius (hd : 1 < d) {𝓔₀ : ProbabilityMeasure Window} (h𝓔 : IsEdgeLaw 0 𝓔₀)
    (hz : Shifts v z) (nonreal : ∀ r, (v r).im ≠ 0) (unit : ∀ r n, ‖z r n‖ = 1)
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun r => window (scaled d A) √(n / edgeConst d)
        √(edgeConst d * n) (z r n) (√(perronRoot A / d) * z r n)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x) ∂(Measure.pi fun _ : Γ => (𝓔₀ : Measure Window)) ∂gaussianPair d)) :=
  perron_radius hd h𝓔 hz nonreal unit F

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
      ∫⁻ ξ : ℂ, .ofReal (meanDensity (1 + 1 / d) ξ.re) * f ξ := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [(h𝓔 p).eq, edge_points_density p hf]
    refine lintegral_congr fun ξ => ?_
    rw [Further.edgeDensity, Further.erfc, meanDensity, Complex.sub_re, Complex.ofReal_re]
  · simp only [fun p => (h𝓔 p).eq]
    exact graph_points_density (by exact_mod_cast hd) hf

/-- **Edge universality fails for the eigenvalues.** At a nonreal point `z` of the unit circle, the points
`√(n/c) z̄ (x - z)` of the graph, multiplied by any constant `a > 0`, do not converge in law to those of the
edge law `𝓔 p` of complex Gaussian matrices, for any fixed `p`. Here `F` depends on the points alone. -/
theorem edge_universality_fails (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) (nonreal : z.im ≠ 0) {a : ℝ} (ha : 0 < a)
    {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) :
    ¬ ∀ F : (ℕ → ℂ) →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ A, F (window (scaled d A) (a * √(n / edgeConst d)) 1 z z).1 ∂graphLaw d n) atTop
        (𝓝 (∫ x, F x.1 ∂(μ : Measure Window))) :=
  universality_fails hd hz nonreal ha h fun _ => 1

/-- **The edge processes of Gaussian matrices exist**, real and complex.

**Known part:** the limits of the correlation functions. Complex matrices: Borodin, Sinclair, arXiv:0805.2986v1,
Theorem C.1(2), and Byun, Forrester, arXiv:2211.16223v3, Proposition 2.4, (2.19). Convergence in law then follows by
Soshnikov, arXiv:math/0002099v4, Theorem 5. Real matrices of even size: Borodin, Sinclair, Theorem 12. Real matrices
of odd size, and convergence in law for real matrices, are not in these theorems. -/
theorem edge_process_exists (K : Field) : ∃ ξ, IsEdgeProcess K ξ :=
  ⟨process K, isEdgeProcess_process K⟩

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
        ∂gaussianPair d)) :=
  all_directions hd hξ hz unit r effective sub hf F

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
      ∀ i ∉ giant A, (component A i).ncard ≤ C * Real.log n} :=
  giant_component' hd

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
      s ≤ C * (n : ℝ) ^ (-β) → k < (giant A).card ∧ (g - ε) * s ≤ σ ∧ σ ≤ (g + ε) * s}) atTop (𝓝 1) :=
  giant_singular_values' hd hα hβ hε C hz

end SparseEdge.EigenvalueLimits
