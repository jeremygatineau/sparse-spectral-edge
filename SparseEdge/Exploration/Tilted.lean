module

public import SparseEdge.Exploration.Bound
public import SparseEdge.Matrix.Tilt

@[expose] public section


/-! # The diagonal bound for the tilted matrix

Tilting lowers the intensity of the Bernoulli matrix, and `tiltedQ` adds a constant to every entry so that
the mean stays d/n. So the tilted matrix is an exploration matrix with a bounded shift of the mean
(`tilted_explore`), and the row bound `adaptive_perturbed` of `Exploration/Bound` applies uniformly in the tilt.
The theorem `tilted_perturbed` allows a fixed perturbation of the matrix. In `Noise/Diagonal` this is the Gaussian
noise. -/
noncomputable section
open Filter MeasureTheory Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Drift
open Green.Micro SingularValues Resolvent

variable {d α : ℝ}

/-- The tilted matrix is an exploration matrix with a shift of size at most √d. -/
lemma tilted_explore {n : ℕ} (hd : 0 < d) (hn : d ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    n*(tilt d s n).val ≤ d ∧ ∃ τ : ℂ, ‖τ‖ ≤ √d ∧
      ∀ (z : ℂ) (A : Sample n), tiltedQ d s z A = exploreShift d n z τ A := by
  have np := hd.trans_le hn
  have q0 : 0 ≤ (tilt d s n).val := (tilt d s n).2.1
  have qd : n*(tilt d s n).val ≤ d := by rw [mul_comm]; exact (le_div_iff₀ np).mp (tilt_le hd hn hs)
  refine ⟨qd, (((d-n*(tilt d s n).val)/√d : ℝ) : ℂ), ?_, fun z A => ?_⟩
  · rw [Complex.norm_real, norm_of_nonneg (by have := sub_nonneg.mpr qd; positivity),
      div_le_iff₀ (sqrt_pos.mpr hd), mul_self_sqrt hd.le]
    linarith [mul_nonneg np.le q0]
  · have e : (d/n-(tilt d s n).val)/√d = (d-n*(tilt d s n).val)/√d/n := by field_simp
    ext i j : 1
    simp only [tiltedQ, exploreShift, Matrix.add_apply, Matrix.of_apply, e, Complex.ofReal_div,
      Complex.ofReal_natCast]

/-- The rows of the tilted matrix with a fixed perturbation. -/
theorem tilted_perturbed (hd : 1 < d) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ s : ℝ, 0 ≤ s → ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α → ∀ η : ℝ, 0 < η →
    ∀ W : Matrix (Fin n) (Fin n) ℂ, (bernoulliMatrix n (tilt d s n)).real
      {A | RowControl W (tiltedQ d s z A + W) η n ∧ HighRow (tiltedQ d s z A + W) η n (c n)} ≤ c n/n := by
  have dp := zero_lt_one.trans hd
  lift d to ℝ≥0 using dp.le
  obtain ⟨c, hc, h⟩ := adaptive_perturbed hd (√d) α hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn nd
  refine ⟨hn.1, fun s hs z v hv hz η he W => ?_⟩
  obtain ⟨q, τ, ht, e⟩ := tilted_explore dp nd hs
  simpa only [e] using hn.2 n le_rfl _ q z v τ hv hz ht η he W

end SparseEdge.MicroLaw.Drift
