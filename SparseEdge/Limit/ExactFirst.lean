module

public import SparseEdge.Process.Firsts
public import SparseEdge.Limit.Exact

@[expose] public section


/-! # First points at the unrounded radius

The cloud coordinates are the ordered weights t = 1/(1+x²), with zero
padding, together with total mass. The limit has no lost mass at t = 0.
Retaining the least singular values uses continuity at positive top weight. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Perron

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}

omit [DecidableEq Γ] in
lemma central_proper (d : ℝ) (v : Γ → ℂ) :
    ∀ᵐ x ∂pairEdge d v, ∀ r, (x.2 r).loss = 0 ∧ 0 < (x.2 r).pt 0 ∧ (x.2 r).pt 0 < 1 := by
  rw [ae_all_iff]
  intro r
  have k := symmetry_kind (v r)
  have h := (gaussLaw_loss k one_pos 0).and ((gaussLaw_nonempty k one_pos 0).and (gaussLaw_pos k one_pos 0))
  exact (Measure.quasiMeasurePreserving_snd (μ := pairLaw d)).ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun i => (ginibreEdge (symmetry (v i)) 0 : Measure Cloud)) r).ae h)

/-- The same convergence, retaining all the configurations and their least points. -/
theorem moving_exact_radius_first (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) :
    TendstoInDistribution (fun n A => (((perron d A, graphScore d n A), exactOwn d (z n) n A),
      fun r => ⨅ j, SingularValues.singularValues
        (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*z n r) A) j)) atTop
      (fun x : Triple Γ => (x, fun r => (x.2 r).first)) (graphLaw d) (pairEdge d v) := by
  have h := (moving_exact_radius hd hv distinct z hz converges real).tendsto
  have hc : Continuous fun x : Triple Γ => x.2 := continuous_snd
  have m := measurable_with_firsts hc
  have full := (central_proper d v).mono fun x hx r => (hx r).2.1
  have t := (continuousAt_with_firsts hc (by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id']; exact full)).tendsto.comp h
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable, m.aemeasurable, ?_⟩
  simp only [Measure.map_id'] at t
  refine t.congr fun n => ?_
  refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
  simp only [Function.comp_def, cloud_first]; rfl

/-- Fixed-direction convergence, retaining all the configurations and their least points. -/
theorem exact_radius_first (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    TendstoInDistribution (fun n A => (((perron d A, graphScore d n A), exactOwn d v n A),
      fun r => ⨅ j, SingularValues.singularValues
        (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*v r) A) j)) atTop
      (fun x : Triple Γ => (x, fun r => (x.2 r).first)) (graphLaw d) (pairEdge d v) :=
  moving_exact_radius_first hd hv distinct (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds) (fun _ h _ => h)

end SparseEdge.Limit
