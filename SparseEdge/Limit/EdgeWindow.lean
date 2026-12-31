module

public import SparseEdge.Limit.EdgeWindowGraph
public import SparseEdge.Limit.WindowBounds

@[expose] public section


/-! # High probability windows for both pencils at nonreal directions -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.EdgeWindow
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Own WindowPencil

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m) {u : ℂ} (hu : ‖u‖ = 1)
omit [DecidableEq Γ] in
/-- One arbitrarily large radius works simultaneously in all the pencil coordinates. -/
theorem clear_radius (d : ℝ) (v : Γ → ℂ) (L : ℝ) :
    ∃ R > L, ∀ i, ∀ᵐ x ∂law d v, process d v i x (sphere 0 R) = 0 := by
  let Q := law d v
  let g (i : Γ) (n j : ℕ) (x : (ℝ × ℝ) × (Γ → Configuration)) :=
    ‖affine d (v i) x.1.1 (((x.2 i n).2 j) : ℂ)‖
  have mg (i n j) : Measurable (g i n j) := by unfold g affine; fun_prop
  have c : (⋃ i, ⋃ n, ⋃ j, {t | 0 < Q {x | g i n j x = t}}).Countable :=
    countable_iUnion fun i => countable_iUnion fun n => countable_iUnion fun j =>
      Measure.countable_meas_level_set_pos (μ := Q) (mg i n j)
  obtain ⟨R,hR,lo,_⟩ := (c.dense_compl ℝ).exists_between (lt_add_one L)
  refine ⟨R,lo,fun i => ?_⟩
  have h (n j) : ∀ᵐ x ∂Q, g i n j x ≠ R := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact nonpos_iff_eq_zero.1 (not_lt.1 fun t => hR (mem_iUnion.2 ⟨i,mem_iUnion₂.2 ⟨n,j,t⟩⟩))
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (h n)] with x hx
  have ma : Measurable (affine d (v i) x.1.1) := by unfold affine; fun_prop
  rw [process, Measure.map_apply ma isClosed_sphere.measurableSet,
    points_apply (x.2 i) (ma isClosed_sphere.measurableSet), tsum_eq_zero_iff]
  exact fun n => Finset.sum_eq_zero fun j _ =>
    indicator_of_notMem (s := affine d (v i) x.1.1 ⁻¹' sphere 0 R) (fun e => hx n j (mem_sphere_zero_iff_norm.1 e)) _

include hd hv distinct

lemma model_limit (i : Γ) (size : Sized d m) (hu : ‖u‖ = 1) :
    TestLimit (fun n ω => pencilZeros (modelPencil d u v (level m) n i ω) (levelSlope v m n i))
      (modelLaw d v m) (law d v) (process d v i) := by
  intro k f tf
  have graph := graph_limit hd hv distinct (fun _ => v) (fun _ => hv)
    (fun _ => tendsto_const_nhds) (fun _ h _ => h) i f tf
  let Y (n) (ω : Sample n × Noises v (m n)) (j : Fin k) :=
    statistic (f j) (pencilZeros (modelPencil d u v (level m) n i ω) (levelSlope v m n i))
  have my (n) : Measurable (Y n) := by
    refine Measurable.of_eval fun j => ?_
    by_cases l : levelSlope v m n i = 0
    · simp only [Y,pencilZeros,l,inv_zero,zero_smul]
      exact measurable_const
    exact measurable_zeros ((model_input hd hv distinct size hu 0 0 0).measurable_pencil n i) l (tf j)
  refine ⟨fun n => (my n).aemeasurable, graph.aemeasurable_limit,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F ⟨C,hC⟩ ⟨L,hL⟩
  let G : ℝ × (Fin k → ℝ) →ᵇ ℝ := ⟨⟨fun x => F x.2,hL.continuous.comp continuous_snd⟩,
    C,fun x y => hC x.2 y.2⟩
  have merge := zeros_merge hd hv distinct size hu 0 0 0 (fun _ => v) (fun _ => hv)
    (fun _ => tendsto_const_nhds) (fun _ h _ => h) (fun _ => i) f tf G
    (hL.comp (LipschitzWith.prod_snd (α := ℝ) (β := Fin k → ℝ)))
  have t := tendsto_iff_forall_lipschitz_integral_tendsto.1 graph.tendsto F ⟨C,hC⟩ ⟨L,hL⟩
  have a := t.sub merge
  rw [sub_zero] at a
  refine a.congr fun n => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map (graph.forall_aemeasurable n) hL.continuous.aestronglyMeasurable,
    integral_map (my n).aemeasurable hL.continuous.aestronglyMeasurable]
  exact sub_sub_cancel _ _

variable (i : Γ) (hi : (v i).im ≠ 0)
  (hs : ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration), ∀ y, points x {y} ≤ 1)
  {R : ℝ} (hr : 0 < R) (clear : ∀ᵐ x ∂law d v, process d v i x (sphere 0 R) = 0)
include hi hs hr clear

include size hu in
theorem model_probable :
    Probable (modelLaw d v m) (sample (modelPencil d u v (level m)) (levelSlope v m) i) R :=
  probable (model_input hd hv distinct size hu 0 0 0) i hr fun _ he =>
    separation (model_limit hd hv distinct i size hu) (finite hd hv i) (simple hd hv i hi hs) hr clear he

include hz lim real in
theorem graph_probable :
    Probable (graphLaw d) (sample (fun n => graphPencil d (z n) n) graphSlope i) R := by
  have size := even_sized hd
  have hu := norm_one (α := ℂ)
  have h' := model_input hd hv distinct size hu 0 0 0
  have same := same_counts 0 0 0 hd hv hu distinct z hz lim real (ginibre_levels hd hv size)
  obtain ⟨_,h,_⟩ := graph_rate hd hv z hz lim real h' (graph_stat 0 0 0 (by linarith)) same fun r ρ hρ => by
    obtain ⟨A,A1,b⟩ := (ginibre_model hd hv size 1).third r hρ
    exact ⟨A, by linarith, b⟩
  exact probable h i hr fun _ he =>
    separation (graph_limit hd hv distinct z hz lim real i) (finite hd hv i) (simple hd hv i hi hs) hr clear he

end SparseEdge.Limit.EdgeWindow
