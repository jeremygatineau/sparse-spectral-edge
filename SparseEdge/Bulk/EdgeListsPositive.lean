module

public import SparseEdge.Bulk.BourgadeDubach

@[expose] public section


/-! # Strictly positive diagonal overlaps in the chosen lists

The finite conditional law is Theorem 2.2 of Bourgade and Dubach
(arXiv 1801.01219v2), proved in `Bulk/BourgadeDubach.lean`. -/

open MeasureTheory Filter
noncomputable section
namespace SparseEdge.Bulk.EdgeLists
open EdgeCanonical EdgePositive

/-- Simultaneous strict positivity in the actual chosen countable family. -/
theorem chosen_positive {I : Type} [Countable I] (R : I → ℝ) (hr : ∀ i, 0 < R i)
    (hc : ∀ i, Clear (R i)) :
    ∀ᵐ x ∂(chosen R hr hc : Measure (I → ListSpace)), ∀ i : I,
      ∀ j, 0 < ((x i).2.2 j j).re := by
  apply EdgeLists.positive
  intro i
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact finiteLaw hn (Overlap.disintegration n hn) _

end SparseEdge.Bulk.EdgeLists
