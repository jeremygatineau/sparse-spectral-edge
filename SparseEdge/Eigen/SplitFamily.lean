module

public import SparseEdge.Eigen.SplitWidth
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The assumptions for the comparison of two families of pencils

For each n let K_w = Q_n^r - l_n^r w be random pencils, one for each direction r of a finite type, let H_n be a random
variable, and let 0 ≤ W_n^r ≤ 1 be weights which tend to one in probability. `SplitInput` collects what is assumed about
one sequence: (2) the squares of the normalized counts are uniformly integrable under the weight, (3) very small singular
values are negligible (`SoftSmall`, proved in `SoftCompact`), and (4) the error ξ_κ of the split `count_split` is small
for large κ, uniformly in n. `SameCounts` is assumption (1): two sequences have asymptotically the same counts at
finitely many shifts and widths, jointly with H_n. The conclusion, `zeros_same_functional` in `SplitLimit`, is that their
zeros have the same limits in law, jointly with H_n. -/

open MeasureTheory Matrix Filter Topology Metric Set
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen

/-- The factor 1/z_w with z_w = z + t w. For the graph t = n^(-1/2), for the Ginibre model t = 1/T. -/
def invShift (z t w : ℂ) : ℂ := (z+t*w)⁻¹

section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]

/-- **Very small singular values are negligible**: lim_{ε→0} limsup_n P(∫_{|w| ≤ ρ} Λ_ε(w) dw > δ) = 0 for all ρ and δ.
At the finitely many w with det K_w = 0, where Λ = ∞, the function `pencilPot` is zero. This does not change the
integral. -/
def SoftSmall (Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ) (l : ℕ → ℂ) : Prop :=
  ∀ ρ : ℝ, ∀ δ > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    (P n).real {ω | δ < ∫ w in closedBall 0 ρ, pencilPot ε (Q n ω) (l n) w} ≤ η

variable {ι : Type*}

/-- **The assumptions on one sequence of families of pencils** `Q n r - l n r w`, r ∈ ι, with a further random variable
`H n`, weights `W n r` and shifts z_w = `center n r + t n * w`.

Measurability is assumed for the matrices `Q n r`, the variables `H n` and the weights `W n r`, and for nothing else: that
of the counts, of ξ_κ, of the integrals and of the sums over the zeros is proved. All means are Bochner integrals. -/
structure SplitInput (Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ) (l : ℕ → ι → ℂ) (H : ∀ n, Ω n → ℝ)
    (W : ∀ n, ι → Ω n → ℝ) (z : ι → ℂ) (t : ℕ → ℂ) (center : ℕ → ι → ℂ := fun _ => z) : Prop where
  /-- The actual centers can approach the limiting directions at any speed. -/
  converges : ∀ r, Tendsto (fun n => center n r) atTop (𝓝 (z r)) := by exact fun _ => tendsto_const_nhds
  measurable_pencil : ∀ n r, Measurable (Q n r)
  measurable_score : ∀ n, Measurable (H n)
  measurable_weight : ∀ n r, Measurable (W n r)
  /-- The slopes are not zero for large n. -/
  slope : ∀ᶠ n in atTop, ∀ r, l n r ≠ 0
  /-- The directions are not zero. In the application |z| = 1. -/
  direction : ∀ r, z r ≠ 0
  /-- z_w tends to z, uniformly for bounded w. -/
  shift : Tendsto t atTop (𝓝 0)
  /-- The variables H_n are tight. This holds if they converge in law. -/
  tight_score : BoundedInLaw P H
  weight_nonneg : ∀ n r ω, 0 ≤ W n r ω
  weight_le_one : ∀ n r ω, W n r ω ≤ 1
  /-- The weights tend to one in probability. -/
  weight_one : ∀ r, ∀ δ > 0, Tendsto (fun n => (P n).real {ω | W n r ω ≤ 1-δ}) atTop (𝓝 0)
  /-- (2) Uniform integrability: for fixed κ ≥ 1 and ρ, limsup_n sup_{|w| ≤ ρ} E W (Y_w² - k)₊ → 0 as k → ∞. -/
  tail : ∀ r, ∀ κ ≥ (1:ℝ), ∀ ρ : ℝ, ∀ ε > 0, ∃ k : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
    ∫ ω, W n r ω*max (pencilLevel κ (Q n r ω) (l n r) w^2-k) 0 ∂P n ≤ ε
  /-- (3) The conclusion of `soft_compact`. -/
  soft : ∀ r, SoftSmall P (fun n => Q n r) (fun n => l n r)
  /-- (4) Rigidity: lim_{κ→∞} limsup_n E W min(|ξ_κ|, |ξ_κ|²) = 0 for each test function. -/
  rigid : ∀ r f, Test f → ∀ ε > 0, ∀ᶠ κ in atTop, ∀ᶠ n in atTop,
    ∫ ω, W n r ω*min ‖splitError κ (Q n r ω) (l n r) (invShift (center n r) (t n)) f‖
      (‖splitError κ (Q n r ω) (l n r) (invShift (center n r) (t n)) f‖^2) ∂P n ≤ ε

/-- The form of (4) with a rate: the bound C_f β(κ) with β(κ) → 0, for instance κ^(-2/3). -/
lemma rigid_of_rate {X : ℝ → ℕ → ℝ} {β : ℝ → ℝ} (hβ : Tendsto β atTop (𝓝 0))
    (h : ∀ κ ≥ 1, ∀ δ > 0, ∀ᶠ n in atTop, X κ n ≤ β κ+δ) : ∀ ε > 0, ∀ᶠ κ in atTop, ∀ᶠ n in atTop, X κ n ≤ ε :=
  fun ε hε => by
    filter_upwards [hβ.eventually_le_const (half_pos hε), eventually_ge_atTop 1] with κ a b
    filter_upwards [h κ b (ε/2) (half_pos hε)] with n hn
    linarith
end

/-- **(1) The counts of two sequences have the same limits**, jointly with H_n and H'_n, at finitely many shifts w_i and
widths κ_i, the same for all directions. The shifts are closed under conjugation at equal widths, so that at a real
direction nothing is needed about lists which are not symmetric. This is no restriction, since a list can be enlarged. It
is enough to know the statement for smooth tests F with compact support. -/
def SameCounts {ι : Type*} [Fintype ι] {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    {N N' : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)] [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]
    (Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ) (Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ)
    (l l' : ℕ → ι → ℂ) (H : ∀ n, Ω n → ℝ) (H' : ∀ n, Ω' n → ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℂ) (κ : Fin k → ℝ), (∀ i, 0 < κ i) → (∀ i, ∃ j, w j = conj (w i) ∧ κ j = κ i) →
    ∀ F : (ι × Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → ∀ τ : ℝ, Tendsto (fun n =>
      ∫ ω, Complex.exp (τ*H n ω*Complex.I)*F (fun q => Resolvent.reg (κ q.2) (pencil (Q n q.1 ω) (l n q.1) (w q.2))) ∂P n-
      ∫ ω, Complex.exp (τ*H' n ω*Complex.I)*F (fun q => Resolvent.reg (κ q.2) (pencil (Q' n q.1 ω) (l' n q.1) (w q.2)))
        ∂P' n) atTop (𝓝 0)

end SparseEdge.Eigen
