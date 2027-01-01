module

public import SparseEdge.Prediction.PencilData
public import SparseEdge.Prediction.EarlyPerron

@[expose] public section


/-! # The retained graph has the data of a Ginibre pencil

At the points of a finite list and their conjugates the scaled matrices of the graph retained at n^θ satisfy `PencilData`
with p = P_n, for the limits v_r of the directions z_r and with an error which tends to zero in probability
(`retained_data`). As P_n is tight, a bounded function of the retained graph has a small mean if it is small for all graphs
with such data and with a bounded P_n (`retained_small`). -/
open MeasureTheory Filter Topology Metric
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Pencil
open SingularValues hiding scale

/-- The points of a list and their conjugates. -/
def points {I : Type*} (w : I → ℂ) : Set ℂ := {x | ∃ q, x = w q ∨ x = conj (w q)}

/-- For a real direction the matrices at conjugate points are conjugate. -/
lemma nearbyAt_conj {z : ℂ} (hz : conj z = z) (θ d : ℝ) (w : ℂ) (n : ℕ) (A : Sample n) :
    nearbyAt θ d z (conj w) n A = (nearbyAt θ d z w n A).map conj := by
  ext i j
  by_cases h : i = j <;> cases hA : A i j <;> simp [nearbyAt, tiltedQ, shifted, h, hA, hz, mul_add]

variable {θ : ℝ} (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {Γ I : Type} [Fintype Γ] [Fintype I]
  {v : Γ → ℂ} {z : ℕ → Γ → ℂ} (dir : Directions v z) (w : I → ℂ)
include θ0 θ16 hd dir

/-- **The data of the retained graph** at the points of a list and their conjugates. -/
theorem retained_data {η : ℝ} (hη : 0 < η) : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, ∀ r,
    PencilData (points w) (power θ x.1) (1/4) ((d:ℝ)/(d-1)) (commonAt θ d 1 x.1 x.2) η (v r)
      fun w => nearbyAt θ d (z x.1 r) w x.1 x.2 := by
  classical
  let R := ∑ q, ‖w q‖
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ball {x} (hx : x ∈ points w) : ‖x‖ ≤ R := by
    obtain ⟨q, rfl | rfl⟩ := hx
    · exact Finset.single_le_sum (f := fun q => ‖w q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
    · rw [RCLike.norm_conj]
      exact Finset.single_le_sum (f := fun q => ‖w q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  let w' (q : Bool × I) : ℂ := if q.1 then w q.2 else conj (w q.2)
  have adm := eventually_all.2 fun r => admissible_at θ0 θ16 hd (v := z) dir.norm r w' (le_refl (1/4:ℝ))
  have near : ∀ᶠ n in atTop, ∀ r, ‖z n r-v r‖*(2*R) ≤ η/2 := eventually_all.2 fun r => by
    have := ((dir.lim r).sub_const (v r)).norm.mul_const (2*R)
    rw [sub_self, norm_zero, zero_mul] at this
    exact this.eventually_le_const (half_pos hη)
  filter_upwards [data_at θ0 θ16 hd (v := z) dir.norm (norm_one (α := ℂ)) R0 (half_pos hη), adm,
    tendsto_index.eventually near] with x data adm near r
  have mem {y} (hy : y ∈ points w) : y ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.2 (ball hy)
  refine ⟨fun y hy => data.unit r y (mem hy), fun y hy => ?_, fun y hy y' hy' => ?_, fun a ha b hb c hc e he =>
    (data.quart r a (mem ha) b (mem hb) c (mem hc) e (mem he)).trans (by linarith)⟩
  · obtain ⟨q, rfl | rfl⟩ := hy
    · simpa [w'] using (adm r).small (true, q)
    · simpa [w'] using (adm r).small (false, q)
  · have a := data.gram r y (mem hy) y' (mem hy')
    have e (g t : ℂ) : g-(t-conj (v r)*y-v r*conj y') =
        (g-(t-conj (z x.1 r)*y-z x.1 r*conj y'))-(conj (z x.1 r-v r)*y+(z x.1 r-v r)*conj y') := by
      rw [map_sub]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add a ((norm_add_le _ _).trans ?_)).trans (add_halves η).le)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    refine le_trans ?_ (near r)
    have := mul_le_mul_of_nonneg_left (add_le_add (ball hy) (ball hy')) (norm_nonneg (z x.1 r-v r))
    linarith

/-- **A bounded function of the retained graph has a small mean**, if it is small for all graphs with the data of a
Ginibre pencil and with a bounded P_n. -/
theorem retained_small {φ : ∀ n, Sample n → ℝ} {B : ℝ} (hB : ∀ n A, |φ n A| ≤ B)
    (h : ∀ M : ℝ, 0 ≤ M → ∀ ε > 0, ∃ η > 0, ∀ᶠ n in atTop, ∀ A : Sample n, |commonAt θ d 1 n A| ≤ M →
      (∀ r, PencilData (points w) (power θ n) (1/4) ((d:ℝ)/(d-1)) (commonAt θ d 1 n A) η (v r)
        fun w => nearbyAt θ d (z n r) w n A) → |φ n A| ≤ ε) :
    Tendsto (fun n => ∫ A, |φ n A| ∂tiltedLaw d (power θ) n) atTop (𝓝 0) := by
  refine mean_small (P := tiltedLaw d (power θ)) (f := fun x => |φ x.1 x.2|) (B := B)
    (common_law θ0 (θ16.trans (by norm_num)) hd (norm_one (α := ℂ)))
    (fun x => by rw [abs_abs]; exact hB _ _) fun K hK => ?_
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, η0, H⟩ := h (max M 0) (le_max_right _ _) (ε/2) (half_pos hε)
  refine eventually_inf_principal.2 ?_
  filter_upwards [retained_data θ0 θ16 hd dir w η0, tendsto_index.eventually H] with x data H hx
  rw [dist_zero_right, Real.norm_eq_abs, abs_abs]
  exact (H x.2 (((norm_fst_le _).trans (hM _ hx)).trans (le_max_left _ _)) data).trans_lt (half_lt_self hε)

end SparseEdge.Prediction
