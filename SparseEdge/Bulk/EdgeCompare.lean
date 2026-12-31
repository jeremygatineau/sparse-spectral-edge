module

public import SparseEdge.Bulk.EdgeSimple
public import SparseEdge.Limit.EdgeWindow
public import SparseEdge.Limit.GraphScores
public import SparseEdge.Limit.MarkMeasGinibre

@[expose] public section


/-! # Marked comparison at the moving graph edge

Coordinates may refer to the two scores, to any zero sums or regularized
counts, and to entire overlap matrices at the circular directions.
In the unrotated pencil variable w the two normalizations are O/√n
and (T/m)O. Applying the common factor 1/√c to the matrices gives the
edge units.
-/
open MeasureTheory Filter Topology Metric Set
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeCompare
open Limit Eigen Assembly MicroLaw MicroLaw.Closing WindowPencil

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m)

abbrev graphRecord (d : ℝ≥0) (z : ℕ → Γ → ℂ) :=
  Probe.record (fun n => graphPencil d (z n) n) graphSlope (scores d)

abbrev referenceRecord (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) :=
  Probe.record (modelPencil d 1 v (level m)) (levelSlope v m) (modelScores d v m)

inductive Coordinate (d : ℝ≥0) (v : Γ → ℂ) : (Record Γ (Fin 2) → ℝ) → Prop
  | basic (p : Probe Γ (Fin 2)) : Coordinate d v p.read
  | marks (r : Γ) (nonreal : (v r).im ≠ 0) (R : ℝ) (pos : 0 < R)
      (clear : ∀ᵐ x ∂EdgeWindow.law d v, EdgeWindow.process d v r x (sphere 0 R) = 0)
      (g : MarkFamily) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g) :
      Coordinate d v (fun x => markedTest g R (x.2 r))

include hd hv distinct hz lim real size

theorem coordinate {f : Record Γ (Fin 2) → ℝ} (c : Coordinate d v f) :
    MarkedCoordinate (graphLaw d) (modelLaw d v m) (graphRecord d z) (referenceRecord d v m) f := by
  cases c with
  | basic p => exact .basic p
  | marks r nr R pos clear g cg sym =>
    exact .marks r R g cg sym
      (EdgeWindow.graph_probable hd hv distinct z hz lim real r nr edgeLaw_simple pos clear)
      (EdgeWindow.model_probable hd hv distinct size (norm_one (α := ℂ)) r nr edgeLaw_simple pos clear)

/-- The marked graph and its independent-noise model agree on all finite test lists.
The first score is the actual Perron fluctuation on the graph side. -/
theorem graph_model [Nonempty Γ] {I : Type*} [Fintype I] [Nonempty I]
    (f : I → Record Γ (Fin 2) → ℝ) (hf : ∀ i, Coordinate d v (f i))
    (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ A, F (fun i => f i (graphRecord d z n A)) ∂graphLaw d n-
      ∫ ω, F (fun i => f i (referenceRecord d v m n ω)) ∂modelLaw d v m n) atTop (𝓝 0) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  exact marked_transfer h h' (fun _ => .of_discrete) (modelScores_measurable d v m)
    (graph_scores_tight hd hv distinct) (model_scores_tight hd v m)
    (fun w κ hκ F _ _ => graph_compare_counts hd hv distinct z hz lim real size w κ hκ F) f
    (fun i => coordinate hd hv distinct z hz lim real size (hf i)) F hF

end SparseEdge.Bulk.EdgeCompare
