module

public import SparseEdge.Rate.Process

@[expose] public section


/-! # The microscopic edge law

The final statements in terms of the shifts alone. A real limiting direction uses the real
Gaussian law and is approached along the real line. `microscopic_process` allows shifts at distance O(1/√n)
from the unit circle, `microscopic_process_fixed` is the case of fixed shifts.

In words, the limit is the edge law of a Ginibre matrix at a random radius. Given the Gaussian pair
(P,H), the configuration at the shift r has the law L(P-w_r,c) of `gaussLaw`. Up to the factor c^(1/4)
this is the edge law of a Ginibre matrix G/√m at a point of squared modulus 1 - (P-w_r)/√(cm), and one
P serves all shifts. This is a theorem in
`Rate/Ginibre` (`random_edge_limit`, `random_edge_joint`). -/
open Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
set_option autoImplicit false
namespace SparseEdge.MicroLaw.Closing
open Process Replace
variable {Γ : Type*}

variable [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]

/-- Joint microscopic convergence of the singular-value configurations and least singular values
with the edge count, for separated limiting directions. -/
theorem microscopic_process {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) :
    Tendsto (fun n => sparseLaw d n (sparseState d scale z n)) atTop
      (𝓝 (sparseLimit p (fun r => symmetry_kind (v r)) hd)) ∧
    Tendsto (fun n => sparseLaw d n fun w =>
      ((fun r => ⨅ j, SingularValues.singularValues (scaled d scale z n r w) j, score d (d/n) w) :
        (Γ → ℝ) × ℝ)) atTop
      (𝓝 ((sparseLimit p (fun r => symmetry_kind (v r)) hd).map
        fun y => (fun r => (y.1 r).first, y.2))) := by
  have tests := Rate.sparse_tests hd z v hv converges distinct real lim
  exact ⟨sparse_process (fun r => symmetry_kind (v r)) hd tests,
    sparse_first (fun r => symmetry_kind (v r)) hd tests⟩

/-- At fixed unit shifts the radial offsets are all zero. -/
theorem microscopic_process_fixed {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    Tendsto (fun n => sparseLaw d n (sparseState d scale (fun r _ => v r) n)) atTop
      (𝓝 (sparseLimit (fun _ => 0) (fun r => symmetry_kind (v r)) hd)) ∧
    Tendsto (fun n => sparseLaw d n fun w =>
      ((fun r => ⨅ j, SingularValues.singularValues (scaled d scale (fun r _ => v r) n r w) j,
        score d (d/n) w) :
        (Γ → ℝ) × ℝ)) atTop
      (𝓝 ((sparseLimit (fun _ => 0) (fun r => symmetry_kind (v r)) hd).map
        fun y => (fun r => (y.1 r).first, y.2))) := by
  refine microscopic_process hd (fun r _ => v r) v hv (fun _ => tendsto_const_nhds)
    distinct (fun _ h _ => h) (fun r => ?_)
  suffices offset (fun r _ => v r) r = (fun _ => 0) by rw [this]; exact tendsto_const_nhds
  funext n
  simp [offset, hv]

end SparseEdge.MicroLaw.Closing
