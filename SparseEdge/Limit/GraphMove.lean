module

public import SparseEdge.Limit.TraceMove
public import SparseEdge.Assembly.Rigid

@[expose] public section


/-! # Uniform continuity estimates for the graph pencil away from its zeros

The exceptional event is chosen before the two offsets and the trace width.
In particular all three may depend on the graph. -/

open MeasureTheory Filter Topology Metric Set
open scoped NNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Closing Assembly Eigen Nearby Resolvent

variable {Γ : Type*} {d : ℝ≥0} {v : Γ → ℂ}

lemma graph_log_integral (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (i : Γ)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ n in atTop, (graphLaw d n).real
      {A | M < ∫ w in closedBall 0 R, pencilPot 1 (graphPencil d (z n) n i A) (graphSlope n i) w} ≤ ε := by
  have h := (soft_compact (Q := fun n => graphPencil d (z n) n i) (l := fun n => graphSlope n i)
    one_pos (fun _ => .of_discrete) ((eventually_gt_atTop 0).mono fun n hn => slope_ne hn)
    (moving_graph_log hd hv z hz converges real i one_pos) (First.sparse_mass hd (fun n => hz n i) le_rfl)).1
  obtain ⟨C, hC⟩ := h R ε hε
  refine ⟨volume.real (closedBall (0:ℂ) R) + C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with n hn n0
  refine le_trans (measureReal_mono fun A hA => ?_) hn
  rintro ⟨int, le⟩
  have g := girko_pencil one_pos (show graphSlope n i ≠ 0 from slope_ne n0) (graphPencil d (z n) n i A)
  have c : IntegrableOn (fun _ : ℂ => (1:ℝ)) (closedBall 0 R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [mem_ofPred_eq] at hA
  refine hA.not_ge ?_
  refine (integral_mono (g.integrableOn R) (c.add int) fun x => ?_).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (pencilPot 1 (graphPencil d (z n) n i A) (graphSlope n i) x - 1)]
  · simp only [Pi.add_apply]
    rw [integral_add c int, setIntegral_const, smul_eq_mul, mul_one]
    gcongr

/-- With high probability, every displacement of length at most r from a point
in the L-disk at distance at least 3r from the zeros costs at most b²C times
its length in the regularized count at width b. -/
theorem graph_move (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (i : Γ)
    (L : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (graphLaw d n).real {A | ¬ ∀ u : ℂ, ‖u‖ ≤ L →
      (∀ w ∈ pencilZeros (graphPencil d (z n) n i A) (graphSlope n i), 3*r ≤ ‖w-u‖) →
      ∀ w : ℂ, ‖w-u‖ ≤ r → ∀ b : ℝ, 0 < b →
      |reg b (pencil (graphPencil d (z n) n i A) (graphSlope n i) w) -
        reg b (pencil (graphPencil d (z n) n i A) (graphSlope n i) u)| ≤ b^2*C*‖w-u‖} ≤ ε := by
  obtain ⟨M, hM⟩ := graph_log_integral hd hv z hz converges real i (L+2*r+r) hε
  let B := Real.exp (Real.exp 4/r^2*M/kerMass)
  have B0 : 0 < B := Real.exp_pos _
  refine ⟨(B+B)*(B/r), by positivity, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hn n0
  refine le_trans (measureReal_mono fun A hA => ?_) hn
  by_contra bad
  apply hA
  intro u hu far w hw b hb
  have bound := inverse_disk (show graphSlope n i ≠ 0 from slope_ne n0) hr
    (add_le_add_left hu (2*r)) far (not_lt.1 bad)
  obtain ⟨dw, bw⟩ := bound w (mem_closedBall_iff_norm.2 (by linarith))
  obtain ⟨du, bu⟩ := bound u (mem_closedBall_self (by positivity))
  refine (reg_move hb dw du).trans ?_
  rw [mul_assoc (b^2), mul_assoc (B+B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add bw bu) (inverse_move hr bound hw)
    (norm_nonneg _) (add_nonneg B0.le B0.le)) (sq_nonneg _)

end SparseEdge.Limit
