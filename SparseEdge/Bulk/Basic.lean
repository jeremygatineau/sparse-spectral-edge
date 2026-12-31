module

public import SparseEdge.Limit.Space
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


/-! # The plane Ginibre kernel and Laplace functional

Use Lebesgue area throughout. The spatial scale gives intensity `1/π`.
The k-point determinant is integrated over ordered tuples, hence `k!`
in the series for the Laplace functional. -/

noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped Real ComplexConjugate
namespace SparseEdge.Bulk
open Eigen Assembly Limit

/-- One factor of the real Gaussian weight. -/
def weight (z : ℂ) : ℝ := Real.exp (-(‖z‖^2)/2) / √π

/-- Orthogonal projection onto the first `m` Gaussian monomials. -/
def truncKernel (m : ℕ) (z w : ℂ) : ℂ :=
  (weight z : ℂ) * (weight w : ℂ) *
    ∑ j ∈ Finset.range m, (z * conj w)^j / (j.factorial : ℂ)

/-- The kernel of the infinite complex Ginibre process with respect to area. -/
def kernel (z w : ℂ) : ℂ :=
  (weight z : ℂ) * (weight w : ℂ) * Complex.exp (z * conj w)

/-- Density of ordered distinct k-tuples. -/
def corr (K : ℂ → ℂ → ℂ) {k : ℕ} (z : Fin k → ℂ) : ℝ :=
  (Matrix.of fun i j => K (z i) (z j)).det.re

/-- The continuous compactly supported factor in the Laplace expansion. -/
def factor (f : ℂ → ℝ) (z : ℂ) : ℝ := Real.exp (-f z) - 1

/-- One term of the Fredholm series, with the test included. -/
def term (K : ℂ → ℂ → ℂ) (f : ℂ → ℝ) (k : ℕ) : ℝ :=
  (∫ z : Fin k → ℂ, (∏ i, factor f (z i)) * corr K z) / (k.factorial : ℝ)

/-- The Laplace functional of the infinite plane Ginibre process. -/
def ginibre (f : ℂ → ℝ) : ℝ := ∑' k, term kernel f k

/-- The Laplace observable on a finite multiset, retaining multiplicity. -/
def laplace (f : ℂ → ℝ) (Z : Multiset ℂ) : ℝ := Real.exp (-statistic f Z)

/-- A point process with the plane Ginibre Laplace functional. -/
def IsGinibre (P : ProbabilityMeasure Configuration) : Prop :=
  ∀ f : ℂ → ℝ, Test f → (∀ z, 0 ≤ f z) →
    (∫ x, Real.exp (-(∫ z, f z ∂points x)) ∂(P : Measure Configuration)) = ginibre f

/-- Convergence of all finite vectors of smooth compactly supported linear
statistics on the plane. Samples at different sizes may use different spaces. -/
def PointsLimit {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Multiset ℂ) (P : ProbabilityMeasure Configuration) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℂ → ℝ), (∀ i, Test (f i)) →
    TendstoInDistribution
      (fun n ω i => statistic (f i) (Z n ω)) atTop
      (fun x i => ∫ z, f i z ∂points x) μ (P : Measure Configuration)

end SparseEdge.Bulk
