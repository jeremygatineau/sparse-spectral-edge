module

public import SparseEdge.Prediction.Statement
public import SparseEdge.Bulk.EdgeFamily

@[expose] public section


/-! # The graph retained at a power of n

The scaled matrix and the number P of the graph retained at the time n^θ, and the coupling of this graph with the original
one. The proof uses θ = 1/16 and θ = 1/64. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open SingularValues hiding scale
open Walks hiding power
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process Assembly Bulk Perron Resolvent

/-- The scaled matrix at the shift v + w/√n of the graph retained at the time n^θ. At θ = 1/16 it is
`Nearby.nearby`. -/
def nearbyAt (θ d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  (Closing.scale n:ℂ)⁻¹ • tiltedQ d (power θ n) (v+w/√n) A

/-- The number P = T² Tr JJ* - T at T = n^θ. At θ = 1/16 it is `Nearby.common`. -/
def commonAt (θ d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) : ℝ :=
  (Pencil.gramT (power θ n) (fun w => nearbyAt θ d u w n A) 0 0).re-power θ n

/-- The coupling of the graph and the graph retained at the time n^θ. -/
abbrev coupledAt (θ : ℝ) (d : ℝ≥0) (n : ℕ) : Measure (Sample n × Sample n) :=
  PathCoupling.joint n (edgeProb d n) (tilt d (power θ n) n)

/-- Each copy keeps its direction. -/
abbrev spread' {Γ ι : Type*} (v : Γ → ℂ) : Γ × ι → ℂ := fun r => v r.1

end SparseEdge.Prediction
