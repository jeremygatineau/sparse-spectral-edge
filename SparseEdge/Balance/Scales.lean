module

public import SparseEdge.Tools.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! The scales of the process law. In units of x = `cap n` = n^(1/1024) the time is x⁶⁴. The errors x⁻¹⁶
and x⁸ of the refined identity, and the inequalities between the scales, are in `Balance/Budgets`. The values at
n = 0 only keep the scales positive. -/
noncomputable section
namespace SparseEdge.MicroLaw.Closing

/-- A time n^θ with a free exponent. -/
def power (θ : ℝ) (n : ℕ) : ℝ := max 1 ((n:ℝ)^θ)
/-- The final time of the tilt, n^(1/16). -/
def time (n : ℕ) : ℝ := max 1 ((n:ℝ)^(1/16:ℝ))
/-- The scale n^(-3/4) of the noise and of the least singular values. -/
def scale (n : ℕ) : ℝ := if n = 0 then 1 else ((n:ℝ)^(-(1/4):ℝ))^3
/-- The unit x = n^(1/1024) in which the scales are written. -/
def cap (n : ℕ) : ℝ := (n:ℝ)^(1/1024:ℝ)

end SparseEdge.MicroLaw.Closing
