module

public import SparseEdge.TraceLaw.Window
public import SparseEdge.Noise.Diagonal

@[expose] public section


/-! # The centered matrix and the two-width estimate with Gaussian noise

Both widths use the same sample of bits and Gaussian coordinates. The variance
of the added entry, multiplied by the full dimension, is σ/√(size n). -/
noncomputable section
open MeasureTheory Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw Resolvent MicroLaw.Signed MicroLaw.Drift Green Green.Micro SingularValues

abbrev law (n : ℕ) (d : ℝ≥0) (s : ℝ) (F : Noise) : Measure (Sample (n+1) × Gauss (n+1) F) :=
  (fullLaw n d s).prod (std _)

def Q (d : ℝ≥0) (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) {n : ℕ} (x : Sample (n+1) × Gauss (n+1) F) :=
  core d (tilt d s (n+1)) z x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2

def trace (d : ℝ≥0) (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) {n : ℕ} (η : ℝ)
    (x : Sample (n+1) × Gauss (n+1) F) := normTrace (size n) η (Q d s z F σ x)

def drift (n : ℕ) (d : ℝ≥0) (s : ℝ) (z : ℂ) (σ : ℝ) :=
  TraceLaw.drift n d s z - σ/√(size n)/‖z‖^2

/-- The two-width proposition at a prescribed separation exponent. -/
def StepAt (d : ℝ≥0) (O α : ℝ) : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) → ∀ η u r : ℝ, 0 < η →
    size n^α*η ≤ u → u^(4/3:ℝ) ≤ size n^(-α)*η →
    |drift n d s z σ| ≤ size n^(-α)*u^(2/3:ℝ) → -η^(2/3:ℝ) ≤ drift n d s z σ →
    Root d η (drift n d s z σ) r →
    (law n d s F).real {x | K*u^(1/3:ℝ) < trace d s z F σ u x} ≤ size n^(-α) →
    (law n d s F).real {x | ε < |trace d s z F σ η x/r-1|} ≤
      (law n d s F).real {x | K*u^(1/3:ℝ) < trace d s z F σ u x} + C/(size n*η*r)

/-- The fixed separation used in the chain of widths. -/
abbrev Step (d : ℝ≥0) (O : ℝ) := StepAt d O (1/1000)

/-- The upper bound propagated down the chain. -/
def Upper (d : ℝ≥0) (O x : ℝ) : Prop :=
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) →
    ∀ v, size n^(-x) ≤ v → size n^(-(3/4):ℝ) ≤ v → v ≤ size n^(-(1/30):ℝ) →
    ∀ r, -v^(2/3:ℝ) ≤ drift n d s z σ → Root d v (drift n d s z σ) r →
      (law n d s F).real {A | K*v^(1/3:ℝ) < trace d s z F σ v A} ≤ C/(size n*v*r)+size n^(-(3/4):ℝ)

abbrev Start (d : ℝ≥0) (O : ℝ) := Upper d O (1/24)

/-- Uniformity includes the Gaussian field and noise intensity. -/
def Sharp (d : ℝ≥0) (O : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) →
    ∀ η, size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) →
    ∀ r, -η^(2/3:ℝ) ≤ drift n d s z σ → Root d η (drift n d s z σ) r →
      (law n d s F).real {x | ε < |trace d s z F σ η x/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ)

end SparseEdge.TraceLaw.Noisy
