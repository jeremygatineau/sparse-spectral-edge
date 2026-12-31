module

public import SparseEdge.Nearby.FirstCount
public import SparseEdge.Balance.Budgets
public import SparseEdge.Matrix.Tilt

@[expose] public section


/-! # The first moment at nearby shifts: definitions

The matrices are Q_w = A/√d-z_w with z_w = z+w/√n, thinned at the time s n (`tiltedQ`). With a = n^(-3/4) let
P_w = Q_w/a (`units`). The numbers of the first moment are the resolvent M of the Hermitization of P_w at the width κ,

    Y_w = (count at the width κ)/κ,   Tr M₂₁,   X = 1ᵀM₂₁1,   t = Tr M₂₁M₂₁ᵀ.

`TailBound` is the tail bound for Y_w on the event that the count at the auxiliary width u = n^(-9/16-α) is of the
order of its typical value. It is proved elsewhere and is a hypothesis of the first moment. `Regime` lists the tilts
and widths, and `Weighs` collects what is proved about the weight. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace SparseEdge.Nearby.First
open MicroLaw MicroLaw.Drift Resolvent

/-- The nearby shift z+w/√n. -/
def shiftAt (z w : ℂ) (n : ℕ) : ℂ := z+w/((√n : ℝ) : ℂ)

/-- The thinned matrix at the shift z in units of n^(-3/4). -/
def units (d s : ℝ) (z : ℂ) {n : ℕ} (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  ((Closing.scale n : ℝ) : ℂ)⁻¹ • tiltedQ d s z A

/-- The count at the width κ divided by κ. In the text this is Y. -/
def height (d s κ : ℝ) (z : ℂ) {n : ℕ} (A : Sample n) : ℝ := reg κ (units d s z A)/κ

/-- The trace of the lower left block. -/
def crossTrace (κ : ℝ) {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, cell κ P i i
/-- The sum of the entries of the lower left block. -/
def crossSum (κ : ℝ) {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, cell κ P i j
/-- The sum of the squares of the entries of the lower left block. -/
def crossSquare (κ : ℝ) {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, cell κ P i j^2

/-- The auxiliary width u = n^(-9/16-α). -/
def thin (α : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-(9/16)-α)

/-- **The tail bound** for Y_w. For every small α, on the event that the trace per vertex at the width
u = n^(-9/16-α) is at most K u^(1/3), the mean of 1+Y² over Y > y is at most C/y+n^(-α'), uniformly in |w| ≤ ρ. -/
def TailBound (d : ℝ) (s κ : ℕ → ℝ) (z : ℂ) : Prop :=
  ∃ α₀ > (0:ℝ), ∀ α ∈ Set.Ioo 0 α₀, ∀ K ρ : ℝ, 0 < K → 0 < ρ → ∃ C y₀ α' : ℝ, 0 < α' ∧ ∀ᶠ n : ℕ in atTop,
    ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ y ≥ y₀,
      ∫ A, {A : Sample n | y < height d (s n) (κ n) (shiftAt z w n) A ∧
          normTrace n (thin α n) (tiltedQ d (s n) (shiftAt z w n) A) ≤ K*thin α n^(1/3:ℝ)}.indicator
        (fun A => 1+height d (s n) (κ n) (shiftAt z w n) A^2) A ∂tiltedLaw d s n ≤ C/y+(n:ℝ)^(-α')

/-- The tilts and widths of the first moment: a tilt 0 ≤ s ≤ T = n^(1/16), and a width which is either fixed or T. The
width T is allowed only if the tilt is of the order of T, since without tilt Y is of the order κ^(1/3) and the tail bound
fails. -/
structure Regime (s κ : ℕ → ℝ) : Prop where
  tilt : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n
  width : (∃ k, 1 ≤ k ∧ ∀ n, κ n = k) ∨ κ = Closing.time
  slow : ∃ K, ∀ n, κ n ≤ K*(1+s n)

/-- The weight W is a function of the matrix only, tends to one in probability, and controls the trace at the width u
for all |w| ≤ ρ. -/
structure Weighs (d : ℝ) (s : ℕ → ℝ) (z : ℕ → ℂ) (ρ α K : ℝ) (W : ∀ n, Sample n → ℝ) : Prop where
  nonneg : ∀ n A, 0 ≤ W n A
  le_one : ∀ n A, W n A ≤ 1
  lim : Tendsto (fun n => (tiltedLaw d s n).real {A | W n A ≠ 1}) atTop (𝓝 0)
  tame : ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ A, W n A ≠ 0 →
    normTrace n (thin α n) (tiltedQ d (s n) (shiftAt (z n) w n) A) ≤ K*thin α n^(1/3:ℝ)

end SparseEdge.Nearby.First
