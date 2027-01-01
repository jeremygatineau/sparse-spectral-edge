module

public import SparseEdge.Assembly.Regular
public import SparseEdge.Assembly.Model
public import SparseEdge.LeastSingular

@[expose] public section


/-! # Step 2 for the graph

By the process limit `microscopic_process` at the single shift z_n = v + w/√n, the singular values of the pencil at the point w
converge in law to a configuration without mass at infinity and with a positive first point. Therefore they are regular
(`graph_regular`): the count at a fixed width is tight, and if the least singular value is above b, then

    R(c) ≤ c² (1+b⁻²) R(1)                                                                              (`count_small`).

Hence Λ_κ(w) is tight for each κ > 0 (`graph_log`). At v = ±1 the point w has to be real, which is all that is needed for
`soft_compact`. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open Resolvent MicroLaw MicroLaw.Process MicroLaw.Closing Eigen
open SingularValues hiding scale

/-- If no singular value is below b, the count at a small width c is of order c². -/
lemma count_small {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : ∀ j, b ≤ singularValues A j) : reg c A ≤ c^2*(1+(b^2)⁻¹)*reg 1 A := by
  rw [← cloud_trace _ hc, ← cloud_trace _ one_pos, cloud, config_trace, config_trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have s : b^2 ≤ singularValues A j^2 := pow_le_pow_left₀ hb.le (h j) 2
  generalize singularValues A j^2 = x at s
  have b2 : 0 < b^2 := by positivity
  have x0 : 0 < x := b2.trans_le s
  have e : 1+x ≤ (1+(b^2)⁻¹)*x := by
    have : 1 ≤ (b^2)⁻¹*x := by rw [inv_mul_eq_div, one_le_div b2]; exact s
    linarith
  calc c^2/(x+c^2) ≤ c^2/x := by gcongr; nlinarith [sq_nonneg c]
    _ ≤ c^2*((1+(b^2)⁻¹)/(x+1)) := by
        rw [div_eq_mul_inv]; gcongr
        rw [inv_eq_one_div, div_le_div_iff₀ x0 (by linarith)]; linarith
    _ = _ := by ring

attribute [local irreducible] reg pencil graphPencil cloud scaled

variable {d : ℝ≥0}

/-- The probability of an event of the graph, in a model with all sizes on one space. -/
lemma model_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : BernoulliModel P d) (n : ℕ) (E : Set (Sample n)) :
    (graphLaw d n).real E = P.real {ω | M.A n ω ∈ E} := by
  rw [graphLaw, ← M.law n, map_measureReal_apply (M.measurable n) (Set.toFinite _).measurableSet]; rfl

/-- The distance of v + w/√n from the unit circle in the edge window converges to 2 Re v̄w. -/
lemma moving_offset_near {v : ℂ} {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (lim : Tendsto z atTop (𝓝 v)) (w : ℂ) :
    Tendsto (offset (fun (_ : Unit) n => z n+w/√n) ()) atTop (𝓝 (2*(conj v*w).re)) := by
  have root : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => 2*(conj (z n)*w).re+‖w‖^2/√(n:ℝ)) atTop (𝓝 (2*(conj v*w).re+0)) :=
    (Tendsto.const_mul 2 ((Complex.continuous_re.tendsto _).comp
      (((Complex.continuous_conj.tendsto _).comp lim).mul_const w))).add (root.const_div_atTop _)
  rw [add_zero] at lim
  refine lim.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have s : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : ‖z n+w/√n‖^2 = 1+2*(conj (z n)*w).re/√n+‖w‖^2/√n^2 := by
    have q : z n+w/√n = z n+((√n)⁻¹ : ℝ)*w := by push_cast; ring
    rw [q, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, hz, Complex.normSq_eq_norm_sq,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_mul, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  rw [offset, e]
  field_simp
  ring

variable {Γ : Type*} {v : Γ → ℂ} (hd : 1 < (d:ℝ))
include hd

/-- **The singular values of the graph are regular** at each point w, which is real if v_r is real. -/
theorem moving_graph_regular (hv : ∀ r, ‖v r‖ = 1)
    (u : ℕ → Γ → ℂ) (hu : ∀ n r, ‖u n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => u n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (u n r).im = 0) (r : Γ) {w : ℂ} (hw : (v r).im = 0 → w.im = 0) :
    Regular (graphLaw d) (fun n => graphPencil d (u n) n r) (fun n => graphSlope n r) w := by
  obtain ⟨Ω, _, P, _, ⟨M⟩⟩ := exists_bernoulliModel d
  let z (_ : Unit) (n : ℕ) : ℂ := u n r+w/√n
  have root : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have conv : Tendsto (z ()) atTop (𝓝 (v r)) := by
    have : Tendsto (fun n : ℕ => (((√(n:ℝ))⁻¹ : ℝ):ℂ)) atTop (𝓝 0) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp root)
    have := (lim r).add (this.const_mul w)
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [z]; push_cast; ring
  obtain ⟨law, first⟩ := microscopic_process hd z (fun _ : Unit => v r) (fun _ => hv r) (fun _ => conv)
    (fun _ _ ne => (ne rfl).elim) (fun _ h n => by
      have e : z () n = u n r+((√(n:ℝ))⁻¹ : ℝ)*w := by simp only [z]; push_cast; ring
      change (z () n).im = 0
      rw [e, Complex.add_im, Complex.im_ofReal_mul, real r h n, hw h]; simp) (fun _ => moving_offset_near (fun n => hu n r) (lim r) w)
  have pen (n : ℕ) (A : Sample n) : pencil (graphPencil d (u n) n r A) (graphSlope n r) w = scaled d scale z n () A := by
    rw [graph_pencil, scaled]
  have bound (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) (hε : 0 < ε) : ∃ K, 0 < K ∧ ∀ᶠ n in atTop,
      (graphLaw d n).real {A | K < reg κ (pencil (graphPencil d (u n) n r A) (graphSlope n r) w)} ≤ ε := by
    obtain ⟨K, K0, h⟩ := Green.near_infinity M law (f := fun y => (y.1 ()).trace κ)
      ((Cloud.continuous_trace κ).comp ((continuous_apply ()).comp continuous_fst)) hε
    refine ⟨K, K0, h.mono fun n hn => ?_⟩
    rw [model_real M]
    simp only [sparseState, cloud_trace _ hκ] at hn
    simpa only [Set.mem_ofPred_eq, pen] using hn
  constructor
  · intro κ hκ ε hε
    obtain ⟨K, -, h⟩ := bound κ hκ ε hε
    refine ⟨K, h.mono fun n hn => ?_⟩
    simpa only [abs_of_nonneg (reg_nonneg hκ _)] using hn
  · intro θ hθ ε hε
    obtain ⟨K, K0, hK⟩ := bound 1 one_pos (ε/2) (half_pos hε)
    have cont : Continuous fun x : (Unit → ℝ) × ℝ => x.1 () := (continuous_apply ()).comp continuous_fst
    have mf : Measurable Cloud.first := ((Cloud.continuous_pt 0).measurable.inv.sub_const 1).sqrt
    have pos := (sparseLimit_ae (fun _ : Unit => symmetry_kind (v r)) hd (o := fun _ => 2*(conj (v r)*w).re)).mono
      fun y hy => (hy ()).2.2.1
    obtain ⟨b, b0, hb⟩ := Green.near_zero M first cont (half_pos hε) ((ae_map_iff
      (by fun_prop) (measurableSet_lt measurable_const cont.measurable)).2 pos)
    have D : 0 < (1+(b^2)⁻¹)*K := by positivity
    refine ⟨√(θ/((1+(b^2)⁻¹)*K)), Real.sqrt_pos.2 (div_pos hθ D), ?_⟩
    filter_upwards [hK, hb] with n h1 h2
    rw [← add_halves ε]
    have h3 : (graphLaw d n).real {A | ⨅ j, singularValues (scaled d scale z n () A) j ≤ b} ≤ ε/2 := by
      rw [model_real M]; exact h2
    refine ((measureReal_mono fun A hA => ?_).trans (measureReal_union_le _ _)).trans (add_le_add h1 h3)
    by_contra o
    rw [Set.mem_union, not_or] at o
    have o1 : reg 1 (pencil (graphPencil d (u n) n r A) (graphSlope n r) w) ≤ K := not_lt.1 o.1
    have o2 : b < ⨅ j, singularValues (scaled d scale z n () A) j := not_le.1 o.2
    have hA : θ < reg _ (pencil (graphPencil d (u n) n r A) (graphSlope n r) w) := hA
    rw [pen] at hA o1
    refine hA.not_ge ((count_small b0 (Real.sqrt_pos.2 (div_pos hθ D)) fun j => o2.le.trans
      (ciInf_le (Set.finite_range _).bddBelow j)).trans ?_)
    rw [Real.sq_sqrt (div_pos hθ D).le]
    calc _ ≤ θ/((1+(b^2)⁻¹)*K)*(1+(b^2)⁻¹)*K := by gcongr
      _ = θ := by field_simp

/-- **Step 2 for the graph**: the regularized logarithm is tight at each real point. -/
theorem moving_graph_log (hv : ∀ r, ‖v r‖ = 1)
    (u : ℕ → Γ → ℂ) (hu : ∀ n r, ‖u n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => u n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (u n r).im = 0) (r : Γ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    TightLog (graphLaw d) κ (fun n => graphPencil d (u n) n r) (fun n => graphSlope n r) t :=
  (moving_graph_regular hd hv u hu lim real r fun _ => Complex.ofReal_im t).tightLog hκ

theorem graph_regular (hv : ∀ r, ‖v r‖ = 1) (r : Γ) {w : ℂ} (hw : (v r).im = 0 → w.im = 0) :
    Regular (graphLaw d) (fun n => graphPencil d v n r) (fun n => graphSlope n r) w :=
  moving_graph_regular hd hv (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds) (fun _ h _ => h) r hw

theorem graph_log (hv : ∀ r, ‖v r‖ = 1) (r : Γ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    TightLog (graphLaw d) κ (fun n => graphPencil d v n r) (fun n => graphSlope n r) t :=
  (graph_regular hd hv r fun _ => Complex.ofReal_im t).tightLog hκ

end SparseEdge.Assembly
