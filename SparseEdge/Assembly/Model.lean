module

public import SparseEdge.Eigen.SplitFamily
public import SparseEdge.Nearby.Data
public import SparseEdge.Nearby.Noise
public import SparseEdge.Rate.Microscopic

@[expose] public section


/-! # The two sequences of the final comparison

The proof for the eigenvalues compares two sequences of families of pencils, one pencil for each direction v_r, |v_r| = 1.

*Graph.* The matrix is A with independent Bernoulli(d/n) entries, the pencil is n^(3/4) (A/√d - v_r - n^(-1/2) w)
(`graphPencil`, `graph_pencil`) and the score is H_n (`graphScore`).

*Model.* Take the thinned matrix A_T, T = n^(1/16), its score S and P_n = T² Tr J J* - T (`Nearby.common`), and
independent standard Gaussian matrices N_r, real if v_r is real and circular otherwise. Let p_n = P_n if |P_n| ≤ M_n and
p_n = 0 otherwise (`radial`). The pencil is B_r(p_n) + √T N_r - l_r w (`modelPencil`) with deterministic matrices B_r(p)
and slopes l_r. The properties of B_r and l_r which are used are collected in `Levels`. For the Ginibre matrix at a random
radius B_r(p) is a multiple of the identity.

The level M_n is the largest integer K ≤ T^(1/4) with E min(P_n², K²) ≤ 1/(d-1)+1 (`cutoff`). It tends to infinity, and
the second moments of p_n are bounded (`Assembly/Radius`). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen Nearby Pencil
open SingularValues hiding scale

variable {Γ : Type*}

/-! ### The graph -/

/-- The law of the adjacency matrix. -/
abbrev graphLaw (d : ℝ≥0) (n : ℕ) : Measure (Sample n) := bernoulliMatrix n (edgeProb d n)

/-- The scaled matrix n^(3/4) (A/√d - v_r), the value at w = 0 of the pencil. -/
def graphPencil (d : ℝ) (v : Γ → ℂ) (n : ℕ) (r : Γ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  (scale n:ℂ)⁻¹ • shifted d (v r) A

/-- The slope n^(1/4), the same for all directions. -/
def graphSlope (n : ℕ) (_ : Γ) : ℂ := slopeOf n

/-- The score H_n: the number of edges, centered and divided by √(nd). -/
def graphScore (d : ℝ) (n : ℕ) (A : Sample n) : ℝ := score d (d/n) A

/-- At the point w the shift is v_r + w/√n. -/
lemma graph_pencil (d : ℝ) (v : Γ → ℂ) (n : ℕ) (r : Γ) (A : Sample n) (w : ℂ) :
    pencil (graphPencil d v n r A) (graphSlope n r) w = (scale n:ℂ)⁻¹ • shifted d (v r+w/√n) A := by
  ext i j
  by_cases h : i = j <;> simp [pencil, graphPencil, graphSlope, shifted, slopeOf, h]; ring

/-! ### The radius -/

/-- The largest integer K ≤ T^(1/4) for which E min(P_n², K²) ≤ 1/(d-1)+1. The variance of the limit of P_n is
1/(d-1). -/
def cutoff (d : ℝ) (u : ℂ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun K => ∫ A, min (common d u n A^2) ((K:ℝ)^2) ∂tiltedLaw d time n ≤ 1/(d-1)+1)
    ⌊time n^(1/4:ℝ)⌋₊

/-- The truncated variable p_n. -/
def radial (d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) : ℝ :=
  if |common d u n A| ≤ cutoff d u n then common d u n A else 0

/-! ### The model -/

/-- The noises, one for each direction. -/
abbrev Noises (v : Γ → ℂ) (m : ℕ) : Type _ := ∀ r, Fin m × Fin m × Fin (symmetry (v r)).c → ℝ

variable [Fintype Γ]

/-- The law of the thinned matrix and of independent noises of size m_n. -/
def modelLaw (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Measure (Sample n × Noises v (m n)) :=
  (tiltedLaw d time n).prod (Measure.pi fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))

instance (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (n : ℕ) : IsProbabilityMeasure (modelLaw d v m n) := by
  unfold modelLaw; infer_instance

omit [Fintype Γ] in
/-- The matrix B_r(p_n) + √T N_r, the value at w = 0 of the pencil. -/
def modelPencil (d : ℝ) (u : ℂ) (v : Γ → ℂ) {m : ℕ → ℕ} (B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ) (n : ℕ)
    (r : Γ) (ω : Sample n × Noises v (m n)) : Matrix (Fin (m n)) (Fin (m n)) ℂ :=
  B n r (radial d u n ω.1)+√(time n) • (symmetry (v r)).mat (ω.2 r)

omit [Fintype Γ] in
/-- **What is assumed about the deterministic part of the model.** All estimates are uniform for |p| ≤ T^(1/4). With
Δ_w = B_r(p) - l_r w and J_w = Δ_w⁻¹ the traces T² Tr J_w J_{w'}* and T⁴ Tr J J* J J* are those of the thinned matrix
(`Nearby.DataOn`), with p in place of P_n. -/
structure Levels (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ)
    (l : ℕ → Γ → ℂ) : Prop where
  measurable : ∀ n r, Measurable (B n r)
  slope : ∀ᶠ n in atTop, ∀ r, l n r ≠ 0
  /-- At a real direction the family is closed under conjugation. -/
  closed : ∀ n r, (v r).im = 0 → ∀ p w, pencil (B n r p) (l n r) (conj w) = (pencil (B n r p) (l n r) w).map conj
  admissible : ∀ r {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℂ), ∀ᶠ n in atTop, ∀ p : ℝ, |p| ≤ time n^(1/4:ℝ) →
    Admissible (time n) (1/48) fun q => pencil (B n r p) (l n r) (w q)
  gram : ∀ r (w w' : ℂ), ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ, |p| ≤ time n^(1/4:ℝ) →
    ‖gramT (time n) (pencil (B n r p) (l n r)) w w'-(time n+p-conj (v r)*w-v r*conj w')‖ ≤ ε
  quart : ∀ r (w₁ w₂ w₃ w₄ : ℂ), ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ, |p| ≤ time n^(1/4:ℝ) →
    ‖quartT (time n) (pencil (B n r p) (l n r)) w₁ w₂ w₃ w₄-((d/(d-1) : ℝ) : ℂ)‖ ≤ ε

omit [Fintype Γ] in
/-- Subtracting l w commutes with adding the noise. -/
lemma model_pencil (d : ℝ) (u : ℂ) (v : Γ → ℂ) {m : ℕ → ℕ} (B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ)
    (l : ℕ → Γ → ℂ) (n : ℕ) (r : Γ) (ω : Sample n × Noises v (m n)) (w : ℂ) :
    pencil (modelPencil d u v B n r ω) (l n r) w =
      pencil (B n r (radial d u n ω.1)) (l n r) w+√(time n) • (symmetry (v r)).mat (ω.2 r) := by
  rw [pencil, pencil, modelPencil]; abel

end SparseEdge.Assembly
