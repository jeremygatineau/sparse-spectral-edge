module

public import SparseEdge.Process.Endpoint

@[expose] public section


/-! # Shifts in the microscopic window

The rate and the process limit use the same symmetry and radial offsets.
The final statements are in `Rate/Microscopic`. -/
open Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
set_option autoImplicit false
namespace SparseEdge.MicroLaw.Closing
open Process Replace
variable {Γ : Type*}

/-- The noise of a direction: real Gaussian on the real line, complex Gaussian elsewhere. -/
def symmetry (v : ℂ) : Noise := if v.im = 0 then realNoise else complexNoise

/-- The noise of a direction has the matching symmetry. -/
lemma symmetry_kind (v : ℂ) : Kind (symmetry v) (if v.im = 0 then 1 else 0) := by
  unfold symmetry
  split
  · exact kind_real
  · exact kind_complex

/-- The distance of the shift from the unit circle in the edge window, √n(|z|² - 1). -/
def offset (z : Γ → ℕ → ℂ) (r : Γ) (n : ℕ) : ℝ := √n * (‖z r n‖^2 - 1)

/-- The squared modulus in terms of the offset. -/
lemma radial_eq (z : Γ → ℕ → ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+offset z r n/√n := by
  filter_upwards [eventually_gt_atTop 0] with n hn r
  unfold offset
  field_simp
  ring

variable [Fintype Γ]

lemma offset_bound {z : Γ → ℕ → ℂ} {p : Γ → ℝ}
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) :
    ∃ O : ℝ, ∀ r n, |offset z r n| ≤ O := by
  obtain ⟨O, hO⟩ := (tendsto_pi_nhds.2 lim).norm.bddAbove_range
  exact ⟨O, fun r n => (norm_le_pi_norm (fun r => offset z r n) r).trans (hO ⟨n, rfl⟩)⟩

end SparseEdge.MicroLaw.Closing
