module

public import SparseEdge.Bulk.Frame

@[expose] public section


/-! # Ordered selections with a weight on the points left over

The last argument is the entire multiset. Marking one point removes a
single occurrence. The remaining weight accumulates the determinants
from the earlier Schur steps. -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Real
namespace SparseEdge.Bulk

/-- Weighted sum over all ordered choices of k distinct occurrences in a multiset. -/
def orderedSum : (k : ℕ) → ((Fin k → ℂ) → ℝ≥0∞) → (ℂ → ℝ≥0∞) → Multiset ℂ → ℝ≥0∞
  | 0, g, h, Z => g Fin.elim0 * (Z.map h).prod
  | k+1, g, h, Z => markedSum
      (fun z V => orderedSum k (fun w => g (Fin.cons z w)) h V) Z

/-- The product over one marked root and the whole remaining spectrum. -/
def distances (z : ℂ) (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z - u‖^2)

/-- The Schur Jacobian, divided by the product of normalization constants. -/
def jac (n : ℕ) {k : ℕ} (z : Fin k → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (deltaSq z / schurDen n k)

/-- Expected weighted product of squared characteristic polynomials. -/
def residualMean {n k : ℕ} (z : Fin k → ℂ) (h : ℂ → ℝ≥0∞) (M : Square n) : ℝ≥0∞ :=
  ∫⁻ G, let A := M + Matrix.of G
    (∏ i, ENNReal.ofReal (‖A.charpoly.eval (z i)‖^2)) *
      ((Assembly.eigenvalues A).map h).prod ∂gaussMat (Fin n) (Fin n)

/-- Density factor after the ordered tuple has been fixed. -/
def schurAverage {n k : ℕ} (M : Square (n+k)) (z : Fin k → ℂ) (h : ℂ → ℝ≥0∞) :=
  ∫⁻ U, ENNReal.ofReal (Real.exp (-schurEnergy M z U)) *
      residualMean z h (reduced M U) ∂frameLaw n k

end SparseEdge.Bulk
