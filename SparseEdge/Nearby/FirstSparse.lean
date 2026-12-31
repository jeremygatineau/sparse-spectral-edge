module

public import SparseEdge.Nearby.FirstGraph

@[expose] public section


/-! # The weight for the sparse matrix without tilt

`sparse_weight` and `sparse_mass` are `count_weight` and `mass_tight` for the matrix A of the graph, whose entries are
independent bits of mean d/n, and the pencil K_w = n^(3/4) (A/√d - z_w), z_w = z+w/√n (`sparseUnits`), at every z with
|z| = 1. For n ≥ d the law and the matrix are those of the tilt s = 0. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped ComplexConjugate Real
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen SingularValues

/-- The matrix n^(3/4) (A/√d - z) of the graph. -/
def sparseUnits (d : ℝ) (z : ℂ) {n : ℕ} (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  ((Closing.scale n : ℝ) : ℂ)⁻¹ • shifted d z A

variable {d : NNReal} (hd : 1 < (d:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)

include hd in
/-- For large n the law and the matrix are those of the tilt zero. -/
lemma sparse_tilt (z : ℕ → ℂ) : ∀ᶠ n : ℕ in atTop, tiltedLaw d (fun _ => 0) n = bernoulliMatrix n (edgeProb d n) ∧
    ∀ A : Sample n, units d 0 (z n) A = sparseUnits d (z n) A := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hn
  obtain ⟨a, b⟩ := TraceLaw.tilt_zero (by linarith : 0 < (d:ℝ)) hn (z n)
  exact ⟨congrArg _ a.symm, fun A => congrArg _ (b A)⟩

include hd hz

/-- **One weight for the count and its error** for the sparse matrix. -/
theorem sparse_weight : ∃ W : ∀ n, Sample n → ℝ, (∀ n A, 0 ≤ W n A) ∧ (∀ n A, W n A ≤ 1) ∧
    (∀ δ > 0, Tendsto (fun n => (bernoulliMatrix n (edgeProb d n)).real {A | W n A ≤ 1-δ}) atTop (𝓝 0)) ∧
    (∀ κ ≥ (1:ℝ), ∀ ρ : ℝ, ∀ ε > 0, ∃ k : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ A, W n A*max (pencilLevel κ (sparseUnits d (z n) A) (slopeOf n) w^2-k) 0 ∂bernoulliMatrix n (edgeProb d n) ≤ ε) ∧
    ∀ f, Test f → ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ κ ≥ (1:ℝ), ∀ ε > 0, ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
      ∫ A, W n A*min ‖splitError κ (sparseUnits d (z n) A) (slopeOf n) (invShift (z n) (((√n : ℝ) : ℂ)⁻¹)) f‖
        (‖splitError κ (sparseUnits d (z n) A) (slopeOf n) (invShift (z n) (((√n : ℝ) : ℂ)⁻¹)) f‖^2)
          ∂bernoulliMatrix n (edgeProb d n) ≤
      C*(κ^(-(2/3):ℝ)+κ^(-(4/3):ℝ)*∫ w in closedBall 0 ρ,
        (∫ A, min (pencilLevel κ (sparseUnits d (z n) A) (slopeOf n) w^2) k ∂bernoulliMatrix n (edgeProb d n)))+ε := by
  obtain ⟨W, W0, W1, one, tail, rigid⟩ := count_weight hd (s := fun _ => 0) (fun n => ⟨le_rfl, (Closing.time_pos n).le⟩) hz
  have e := sparse_tilt hd z
  refine ⟨W, W0, W1, fun δ hδ => (one δ hδ).congr' (e.mono fun n h => by rw [h.1]), fun κ k1 ρ ε hε => ?_, fun f tf => ?_⟩
  · obtain ⟨k, h⟩ := tail κ k1 ρ ε hε
    refine ⟨k, ?_⟩
    filter_upwards [h, e] with n h e
    simpa only [e.1, e.2] using h
  · obtain ⟨C, ρ, C0, ρ0, h⟩ := rigid f tf
    refine ⟨C, ρ, C0, ρ0, fun κ k1 ε hε => ?_⟩
    obtain ⟨k, k0, h⟩ := h κ k1 ε hε
    refine ⟨k, k0, ?_⟩
    filter_upwards [h, e] with n h e
    simpa only [e.1, e.2] using h

/-- **The smoothed zeros of the sparse matrix in a disk are bounded in law.** -/
theorem sparse_mass {κ : ℝ} (k1 : 1 ≤ κ) (ρ : ℝ) : BoundedInLaw (fun n => bernoulliMatrix n (edgeProb d n))
    fun n A => (pencilMass κ (sparseUnits d (z n) A) (slopeOf n)).real (closedBall 0 ρ) := fun ε hε => by
  obtain ⟨C, h⟩ := mass_tight hd (s := fun _ => 0) (fun n => ⟨le_rfl, (Closing.time_pos n).le⟩) hz k1 ρ ε hε
  refine ⟨C, ?_⟩
  filter_upwards [h, sparse_tilt hd z] with n h e
  simpa only [e.1, e.2] using h

end SparseEdge.Nearby.First
