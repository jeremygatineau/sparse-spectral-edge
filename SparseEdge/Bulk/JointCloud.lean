module

public import SparseEdge.Bulk.JointLimit
public import SparseEdge.Limit.CloudCoordinates

@[expose] public section


/-! # The joint edge theorem, including all the exact-radius singular configurations -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

open CloudCoordinates
variable {Γ I : Type*} [Fintype Γ] [Fintype I]

def observed (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : I → Γ) (q : I → View) (n : ℕ) (A : Sample n) :
    CloudCoordinates.State Γ I := (graph d z a q n A,exactOwn d (z n) n A)

def outcome (d : ℝ) (a : I → Γ) (q : I → View) (x : Score × (Γ → Window)) :
    CloudCoordinates.State Γ I := (data d a q x,fun i => (x.2 i).1)

omit [Fintype Γ] [Fintype I] in
lemma outcome_meas (d : ℝ) (a : I → Γ) (q : I → View) : Measurable (outcome d a q) :=
  (data_meas d q a).prodMk (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).fst)

omit [Fintype I] in
lemma proper (d : ℝ) (v : Γ → ℂ) (D : Disks) :
    ∀ᵐ x ∂experiment d v D, ∀ r, 0 < (x.2 r).1.pt 0 := by
  rw [ae_all_iff]
  intro r
  have h := gaussLaw_nonempty (symmetry_kind (v r)) one_pos 0
  have t : ∀ᵐ x ∂(joint (Limit.symmetry_cases (v r)) D : Measure Window), 0 < x.1.pt 0 := by
    have e := joint_cloud (Limit.symmetry_cases (v r)) D
    have p : ∀ᵐ y ∂(ginibreEdge (symmetry (v r)) 0 : Measure Cloud), 0 < y.pt 0 := h
    rw [← e,ProbabilityMeasure.toMeasure_map] at p
    exact ae_of_ae_map measurable_fst.aemeasurable p
  exact Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun i => (joint (Limit.symmetry_cases (v i)) D : Measure Window)) r).ae t)

variable [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (D : Disks) (a : I → Γ) (q : I → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
include hd hv distinct hz lim real ok

theorem clouds :
    TendstoInDistribution (observed d z a q) atTop (outcome d a q)
      (graphLaw d) (experiment d v D) := by
  refine CloudCoordinates.of_traces (fun _ => .of_discrete) (outcome_meas d a q) ?_
  intro k w p
  have h := probes hd hv distinct z hz lim real D (Sum.elim a Prod.fst)
    (Sum.elim q (fun j : Γ × Option (Fin k) => View.trace (w j.2) (p j.2))) (Sum.rec ok (fun _ => trivial))
  refine h.congr (fun _ => .of_forall fun _ => ?_) (.of_forall fun _ => ?_)
  all_goals apply Prod.ext; · rfl
  all_goals funext i; cases i <;> rfl

/-- Both centre flags can be used arbitrarily often in a list of views.
The clouds and least singular values in the same sample are at the exact
Perron radius. Only the marked views require a nonreal limiting direction. -/
theorem joint_edge :
    TendstoInDistribution (fun n A => (observed d z a q n A,
      fun r => ⨅ j, SingularValues.singularValues
        (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*z n r) A) j)) atTop
      (fun x => (outcome d a q x,fun r => (x.2 r).1.first))
      (graphLaw d) (experiment d v D) := by
  have t := CloudCoordinates.with_firsts (fun _ => Measurable.of_discrete) (outcome_meas d a q)
    (clouds hd hv distinct z hz lim real D a q ok) (proper d v D)
  simpa only [observed,exactOwn,cloud_first] using! t

end SparseEdge.Bulk.JointEdge
