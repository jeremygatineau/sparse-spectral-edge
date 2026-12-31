module

public import SparseEdge.Bulk.MatrixGinibre
public import SparseEdge.Bulk.EdgePositiveProduct
public import SparseEdge.Eigen.Projector

@[expose] public section


/-! # The conditional law of a diagonal overlap: definitions

Bourgade and Dubach, *The distribution of overlaps between eigenvectors of
Ginibre matrices* (arXiv 1801.01219v2), Theorem 2.2. For the triangular matrix
with first row (z,r) and lower block A the diagonal overlap at z is
1+‖r(z-A)⁻¹‖². Their recursion multiplies this quantity by one independent
factor 1+|g|²/|z-w|² for every further eigenvalue w. -/

noncomputable section
open MeasureTheory Matrix
namespace SparseEdge.Bulk.Overlap

/-- One plus the squared norm of the row r(l-A)⁻¹. -/
def excess {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (r : ι → ℂ) (l : ℂ) : ℝ :=
  1 + ∑ j, ‖(r ᵥ* (l • (1 : Matrix ι ι ℂ) - A)⁻¹) j‖^2

/-- The product of Bourgade and Dubach for the point l and the other points w. -/
def factors {k : ℕ} (l : ℂ) (w g : Fin k → ℂ) : ℝ :=
  ∏ j, (1 + (‖w j - l‖^2)⁻¹ * ‖g j‖^2)

end SparseEdge.Bulk.Overlap
