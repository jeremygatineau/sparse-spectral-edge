module

public import SparseEdge.Bulk.EdgeMixSplit
public import SparseEdge.Bulk.EdgeMixBase
public import SparseEdge.Bulk.EdgeMixLaw

@[expose] public section


/-! # Joint limit of real windows and circular windows with all their marks

The two observations in each window use the same copy of its process.
The base vector retains the two graph scores and the unmarked real
observations. Each nonreal direction reads the independent circular lists
with translation determined by the same limiting Perron coordinate.

See `EdgeMarks.graph_values` for the literal eigenvalue and overlap
formula and `EdgeMarks.graph_entries` for joint tightness within disks.
-/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare EdgeCanonical EdgeIndependent EdgeMarks
open scoped EdgePositive

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {k : ℕ}

abbrev mixed (d : ℝ) (v : Γ → ℂ) (D : Disks) :=
  ((gaussPair (1/(d-1)) (1/√d)).prod (edgeProduct v)).prod (copies Γ D)

def result (d : ℝ) (a : Fin k → Γ) (g : Fin k → ℂ → ℝ) (b : Fin k → Bool)
    (r : I → Γ) (f : I → TestFn) (S : I → ℝ) (own : I → Bool)
    (x : (Score × (Γ → Configuration)) × (Γ → Lists)) : Data (Fin k) I :=
  extend d r f S own (pointLimit d a g b x.1,x.2)

set_option maxHeartbeats 500000 in
theorem compact_pairs [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (a : Fin k → Γ) (ha : ∀ j, (v (a j)).im = 0)
    {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
    (D : Disks) (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (sf : ∀ i, HasCompactSupport (f i))
    (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i)) (own : I → Bool) :
    TendstoInDistribution (fun n A => (graphBase d z a g b n A,graphValues d z r f own n A))
      atTop (result d a g b r f S own) (graphLaw d) (mixed d v D) := by
  have mx := measurable_pointLimit (d := d) a tg b
  have mo : Measurable (result d a g b r f S own) := (measurable_extend d r cf S own).comp
    ((mx.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable,mo.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro G ⟨C,hC⟩ ⟨L,hL⟩
  let F : Data (Fin k) I →ᵇ ℝ := ⟨⟨G,hL.continuous⟩,C,hC⟩
  have size := even_sized hd
  have c := compare hd hv distinct z hz lim real size a tg b r cf sf own nr F hL
  have l := base_limit hd hv distinct z hz lim real size a tg b
  have t := average_limit (model_meas hd hv distinct size a tg b) mx l (sized_large hd size)
    D d r cf sf S out own F hL
  have u := c.add t
  rw [zero_add] at u
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map mo.aemeasurable hL.continuous.aestronglyMeasurable]
  refine u.congr fun n => ?_
  rw [integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable,
    split_model hd hv distinct size a tg b r cf own ha nr F n]
  exact sub_add_cancel _ _

set_option maxHeartbeats 500000 in
theorem mixed_edge_limit [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (a : Fin k → Γ) (ha : ∀ j, (v (a j)).im = 0)
    {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
    (D : Disks) (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (out : ∀ i, tsupport (f i) ⊆ closedBall 0 (S i)) (own : I → Bool) :
    TendstoInDistribution (fun n A => (graphBase d z a g b n A,graphValues d z r f own n A))
      atTop (result d a g b r f S own) (graphLaw d) (mixed d v D) := by
  have sf (i) : HasCompactSupport (f i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (out i)
  exact compact_pairs hd hv distinct z hz lim real a ha tg b D r nr cf sf S
    (fun i => spatial_of (out i)) own

end SparseEdge.Bulk.EdgeMixed
