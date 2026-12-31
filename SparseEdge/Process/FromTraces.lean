module

public import SparseEdge.Noise.TypicalRates
public import SparseEdge.Process.Sparse

@[expose] public section


/-! # Correlation at a finite family of widths

The replacement with walk counts uses the same decorrelation estimate for
every finite family of positive widths. -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Process
open Drift Replace

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Only the decorrelation estimate varies with the finite family of widths. -/
def Correlation (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (Z : Γ → Noise) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ), (∀ j, 0 < η j) →
    ∃ μ : ℕ → ℝ, (∀ n, 0 ≤ μ n) ∧ Tendsto (fun n => T n*μ n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n),
        noisy d (a n) (fun r => z r n) Z n s (skew (fun _ => η) Z) ≤ μ n

end SparseEdge.MicroLaw.Process
