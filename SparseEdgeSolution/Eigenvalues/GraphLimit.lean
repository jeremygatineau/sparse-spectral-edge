module

public import SparseEdgeSolution.Eigenvalues.Graph

@[expose] public section

/-!
# Limits of the windows of the graph

The limit theorems for the windows at deterministic points and at the effective radius.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Bulk.JointEdge Limit Limit.WindowPencil MicroLaw Eigen Assembly
open scoped ComplexConjugate Matrix BoundedContinuousFunction NNReal
set_option synthInstance.maxSize 1024

variable {d : ℝ≥0} {n : ℕ} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

section
variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- **Windows of the graph with parameters.** -/
theorem graph_limit (hd : 1 < (d : ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) (nonreal : ∀ r, (v r).im ≠ 0)
    {u : ℕ → Γ → ℂ} (hu : ∀ n r, ‖u n r‖ = 1) (lim : ∀ r, Tendsto (fun n => u n r) atTop (𝓝 (v r)))
    (w : ∀ n, Graph n → Γ → ℂ) (W : ∀ n, Graph n → Γ → Window) {θ : ℕ → Θ} {θ₀ : Θ} (hθ : Tendsto θ atTop (𝓝 θ₀))
    (κ : Γ → (ℝ × ℝ) × Θ → ℝ × ℂ) (cont : ∀ r g, ContinuousAt (κ r) (g, θ₀)) (pos : ∀ r g, 0 < (κ r (g, θ₀)).1)
    (ord : ∀ n A r, Orders (κ r (fluctuations d A, θ n)) (W n A r) fun _ => graphList d (u n r) (w n A r) A)
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (fluctuations d A, W n A) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x) ∂(Measure.pi fun r => (((circularLaw disks).map (order (κ r (g, θ₀))) :
        ProbabilityMeasure Window) : Measure Window)) ∂gaussianPair d)) := by
  have mw := measurable_windows cont
  have main := windows_graph hd hv distinct nonreal hu lim w W hθ κ cont pos ord
  have t := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 main.tendsto)
    (F.compContinuous ⟨fun y : ((ℝ × ℝ) × Θ) × (Γ → Window) => (y.1.1, y.2), by fun_prop⟩)
  simp only [ProbabilityMeasure.coe_mk] at t
  rw [integral_map main.aemeasurable_limit (BoundedContinuousFunction.continuous _).aestronglyMeasurable] at t
  refine (t.congr fun n => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · exact integral_map (main.forall_aemeasurable n) (BoundedContinuousFunction.continuous _).aestronglyMeasurable
  have mF : Measurable fun x : (ℝ × ℝ) × (Γ → Lists) => F (x.1, fun r => order (κ r (x.1, θ₀)) (x.2 r)) :=
    F.continuous.measurable.comp (measurable_fst.prodMk mw)
  have int : Integrable (fun x : (ℝ × ℝ) × (Γ → Lists) => F (x.1, fun r => order (κ r (x.1, θ₀)) (x.2 r))) (limitData d Γ) :=
    Integrable.of_bound mF.aestronglyMeasurable ‖F‖ (.of_forall fun x => F.norm_coe_le_norm _)
  refine Eq.trans (integral_prod _ int) ?_
  rw [gaussianPair_eq (by exact_mod_cast hd)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have e : (Measure.pi fun r => (((circularLaw disks).map (order (κ r (g, θ₀))) : ProbabilityMeasure Window) :
      Measure Window)) = (Measure.pi fun _ : Γ => (circularLaw disks : Measure Lists)).map
        fun L r => order (κ r (g, θ₀)) (L r) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.pi_map_pi fun r => (measurable_order_fixed _).aemeasurable).symm
  simp only [e]
  have ml : Measurable fun (L : Γ → Lists) r => order (κ r (g, θ₀)) (L r) :=
    measurable_pi_iff.2 fun r => (measurable_order_fixed _).comp (measurable_pi_apply r)
  have cF : Continuous fun x : Γ → Window => F (g, x) := F.continuous.comp (by fun_prop)
  exact (integral_map ml.aemeasurable cF.aestronglyMeasurable).symm
end

/-! ### The two theorems -/

/-- The direction of a point, and `v` for the point zero. -/
def direction (v z : ℂ) : ℂ := if z = 0 then v else z / ‖z‖

lemma norm_direction {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) : ‖direction v z‖ = 1 := by
  unfold direction
  split_ifs with h
  · exact hv
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma direction_eq (v z : ℂ) : (‖z‖ : ℂ) * direction v z = z := by
  unfold direction
  split_ifs with h
  · simp [h]
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    field_simp

lemma direction_tendsto {v : ℂ} (hv : ‖v‖ = 1) {z : ℕ → ℂ} (h : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun n => direction v (z n)) atTop (𝓝 v) := by
  have v0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have t := h.div ((Complex.continuous_ofReal.tendsto _).comp h.norm) (by rw [hv]; simp)
  rw [hv, Complex.ofReal_one, div_one] at t
  refine t.congr' ?_
  filter_upwards [h.eventually_ne v0] with n hn
  simp [direction, hn]

/-- The distance of the two centres in the coordinate of the window. -/
lemma centre_shift (hd : 1 < (d : ℝ)) (A : Graph n) {s : ℝ} (hs : 0 ≤ s) :
    √(n / edgeConst d) * (√(perronRoot A / d) - s) =
      ((fluctuations d A).1 - √n * (s ^ 2 - 1)) /
        (√(edgeConst d) * (√(1 + (fluctuations d A).1 * (√n)⁻¹) + s)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fluctuations]
  have c0 : 0 < edgeConst d := div_pos (by linarith) (by linarith)
  have n0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : 1 + (fluctuations d A).1 * (√n)⁻¹ = perronRoot A / d := by simp only [fluctuations]; field_simp; ring
  have p0 : 0 ≤ perronRoot A / d := div_nonneg ENNReal.toReal_nonneg d.2
  rw [e, Real.sqrt_div (Nat.cast_nonneg n)]
  have sq := Real.sq_sqrt p0
  have top : (fluctuations d A).1 - √n * (s ^ 2 - 1) = √n * ((√(perronRoot A / d) - s) * (√(perronRoot A / d) + s)) := by
    simp only [fluctuations]; linear_combination (-√n) * sq
  rw [top]
  rcases (add_nonneg (Real.sqrt_nonneg (perronRoot A / d)) hs).eq_or_lt with h | h
  · have a : √(perronRoot A / d) = 0 := by linarith [Real.sqrt_nonneg (perronRoot A / d)]
    have b : s = 0 := by linarith
    simp [a, b]
  · have := (Real.sqrt_pos.2 c0).ne'
    have := h.ne'
    field_simp

variable {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

omit [Fintype Γ] [DecidableEq Γ] in
/-- **Eigenvalues and overlaps near deterministic points.** -/
theorem deterministic_shift [Fintype Γ] (hd : 1 < d) {𝓔 : ℝ → ProbabilityMeasure Window}
    (h𝓔 : ∀ p, IsEdgeLaw p (𝓔 p)) (hz : Shifts v z) (nonreal : ∀ r, (v r).im ≠ 0)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun r =>
        window (scaled d A) √(n / edgeConst d) √(edgeConst d * n) (z r n) (z r n)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓔 ((g.1 - Δ r) / √(edgeConst d)) : Measure Window)) ∂gaussianPair d)) := by
  classical
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have c0 : 0 < edgeConst d := div_pos (by linarith) (by linarith)
  have s0 := Real.sqrt_pos.2 c0
  let κ (r : Γ) (x : (ℝ × ℝ) × ((Γ → ℝ × ℝ) × ℝ)) : ℝ × ℂ := ((x.2.1 r).1,
    (((x.1.1 - (x.2.1 r).2) / (√(edgeConst d) * (√(1 + x.1.1 * x.2.2) + (x.2.1 r).1)) : ℝ) : ℂ))
  let θ (n : ℕ) : (Γ → ℝ × ℝ) × ℝ := (fun r => (‖z r n‖, √n * (‖z r n‖ ^ 2 - 1)), (√n)⁻¹)
  let θ₀ : (Γ → ℝ × ℝ) × ℝ := (fun r => (1, Δ r), 0)
  have root : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hθ : Tendsto θ atTop (𝓝 θ₀) := by
    refine (tendsto_pi_nhds.2 fun r => Tendsto.prodMk_nhds ?_ (hΔ r)).prodMk_nhds root.inv_tendsto_atTop
    simpa only [hz.unit r] using (hz.tendsto r).norm
  have cont (r : Γ) (g : ℝ × ℝ) : ContinuousAt (κ r) (g, θ₀) := by
    have a : ContinuousAt (fun x : (ℝ × ℝ) × ((Γ → ℝ × ℝ) × ℝ) => (x.1.1 - (x.2.1 r).2) /
        (√(edgeConst d) * (√(1 + x.1.1 * x.2.2) + (x.2.1 r).1))) (g, θ₀) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [θ₀, mul_zero, add_zero, Real.sqrt_one]
      positivity
    exact ContinuousAt.prodMk (by fun_prop) (Complex.continuous_ofReal.continuousAt.comp a)
  have t := graph_limit hd' hz.unit hz.distinct nonreal (u := fun n r => direction (v r) (z r n))
    (fun n r => norm_direction (hz.unit r) _) (fun r => direction_tendsto (hz.unit r) (hz.tendsto r))
    (fun n A r => z r n) (fun n A r => window (scaled d A) √(n / edgeConst d) √(edgeConst d * n) (z r n) (z r n))
    hθ κ cont (fun r g => one_pos) (fun n A r => ?_) F
  · refine t.trans (le_of_eq (congrArg 𝓝 (integral_congr_ae (.of_forall fun g => ?_))))
    have e (r : Γ) : (circularLaw disks).map (order (κ r (g, θ₀))) = 𝓔 ((g.1 - Δ r) / √(edgeConst d)) := by
      rw [(h𝓔 _).eq, edge]
      congr 2
      simp only [κ, θ₀, mul_zero, add_zero, Real.sqrt_one]
      congr 2
      field_simp
      norm_num
    simp only [e]
  · have o := graph_orders d (norm_direction (hz.unit r) (z r n)) ‖z r n‖ ‖z r n‖ A
    rw [direction_eq, centre_shift hd' A (norm_nonneg _)] at o
    exact o

omit [Fintype Γ] [DecidableEq Γ] in
/-- **Eigenvalues and overlaps at the effective radius.** -/
theorem perron_radius [Fintype Γ] (hd : 1 < d) {𝓔₀ : ProbabilityMeasure Window} (h𝓔 : IsEdgeLaw 0 𝓔₀)
    (hz : Shifts v z) (nonreal : ∀ r, (v r).im ≠ 0) (unit : ∀ r n, ‖z r n‖ = 1)
    (F : ((ℝ × ℝ) × (Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun r => window (scaled d A) √(n / edgeConst d)
        √(edgeConst d * n) (z r n) (√(perronRoot A / d) * z r n)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x) ∂(Measure.pi fun _ : Γ => (𝓔₀ : Measure Window)) ∂gaussianPair d)) := by
  classical
  have t := graph_limit (Θ := Unit) (by exact_mod_cast hd) hz.unit hz.distinct nonreal (u := fun n r => z r n)
    (fun n r => unit r n) hz.tendsto (fun n A r => √(perronRoot A / d) * z r n)
    (fun n A r => window (scaled d A) √(n / edgeConst d) √(edgeConst d * n) (z r n) (√(perronRoot A / d) * z r n))
    (θ := fun _ => ()) (θ₀ := ()) tendsto_const_nhds (fun _ _ => (1, 0)) (fun _ _ => continuousAt_const)
    (fun _ _ => one_pos) (fun n A r => ?_) F
  · have e : (circularLaw disks).map (order (1, 0)) = 𝓔₀ := by rw [h𝓔.eq, edge]; simp
    simpa only [e] using t
  · simpa using graph_orders d (unit r n) 1 √(perronRoot A / d) A

end SparseEdge.EigenvalueLimits
