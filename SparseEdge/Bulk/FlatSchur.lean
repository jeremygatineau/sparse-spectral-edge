module

public import SparseEdge.Bulk.FlatSchurColumns
public import SparseEdge.Bulk.Roots
public import SparseEdge.Bulk.ScalarSchur

@[expose] public section


/-! # Partial Schur decomposition for product Lebesgue measure -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι

/-- Integrate a weight over all marked eigenvalues, counted with multiplicity,
using the marked root, its affine eigenvector chart and the images of the
remaining orthonormal frame vectors. -/
theorem lintegral_flatSchur {F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ A : J → J → ℂ, ((Matrix.of A).charpoly.roots.map (F (Matrix.of A))).sum) =
      ∫⁻ z : ℂ, ∫⁻ x : ι → ℂ,
        ENNReal.ofReal ((1 + ∑ i, ‖x i‖ ^ 2)⁻¹) ^ (Fintype.card ι + 1) *
          ∫⁻ b : J → ι → ℂ, ENNReal.ofReal (‖((chartV x)ᴴ * Matrix.of b).charpoly.eval z‖ ^ 2) *
            F (chartMatrix x z (Matrix.of b)) z := by
  refine (lintegral_scalarSchur hF (measurable_marked_sum hF)).trans ?_
  exact lintegral_congr fun z => lintegral_congr fun x => lintegral_flatSchur_columns hF z x

end SparseEdge.Bulk
