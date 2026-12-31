module

public import SparseEdge.Bulk.JointSpatial

@[expose] public section


/-! # Full-sequence canonical experiment with independent common scores

The finite and limiting sides of the graph comparison have the very same
observation space. The only randomness within a given finite window is
one array of Gaussian coordinates. -/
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

variable {Γ I : Type*} [Fintype Γ] [Fintype I] (d : ℝ) (v : Γ → ℂ)
    (D : Disks) (a : I → Γ) (q : I → View) (ok : ∀ i, ViewFits (v (a i)) (q i))

abbrev gaussian (d : ℝ) (v : Γ → ℂ) (m : ℕ) := (Limit.pairLaw d).prod (mixedLaw v m)

def generate (v : Γ → ℂ) (D : Disks) (m : ℕ) (x : Score × Noises v m) : Source Γ :=
  (x.1,fun r => sample (symmetry (v r)) D m (x.2 r))

omit [Fintype Γ] in
lemma generate_meas (m : ℕ) : Measurable (generate v D m) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun r => ?_)
  exact (sample_meas (symmetry (v r)) D m).comp ((measurable_pi_apply r).comp measurable_snd)

include ok in
lemma canonical_probes :
    TendstoInDistribution (fun m => data d a q ∘ generate v D m) atTop (data d a q)
      (gaussian d v) (experiment d v D) := by
  have mx (m) := (data_meas d q a).comp (generate_meas v D m)
  have my := data_meas d q a
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun m => (mx m).aemeasurable) my.aemeasurable).mpr fun F => ?_
  have l : Tendsto (fun m => ∫ y, avg v d a q F m y ∂Limit.pairLaw d)
      atTop (𝓝 (∫ x, F (data d a q x) ∂experiment d v D)) := by
    rw [experiment,integral_prod (fun x => F (data d a q x))
      (.of_bound (F.continuous.measurable.comp my).aestronglyMeasurable ‖F‖
        (.of_forall fun _ => F.norm_coe_le_norm _))]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun m => (avg_meas v d a q F m).aestronglyMeasurable) (integrable_const _)
      (fun m => .of_forall (avg_bound v d a q F m))
      (.of_forall (fixed D d q v a (fun i => valid (ok i)) F))
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [gaussian,integral_prod (fun x => F ((data d a q ∘ generate v D m) x))
    (.of_bound (F.continuous.measurable.comp (mx m)).aestronglyMeasurable ‖F‖
      (.of_forall fun _ => F.norm_coe_le_norm _))]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun g => ?_))
  apply congrArg F; apply Prod.ext
  · rfl
  exact funext fun i => (sample_eq D d y.1 hm (g (a i)) (q i) (valid (ok i))).symm

include ok in
/-- The same joint law as in `joint_edge`, now along all Gaussian sizes,
with every cloud, its least point and both centre flags retained. -/
theorem ginibre_joint :
    TendstoInDistribution (fun m => fullLimit d a q ∘ generate v D m) atTop (fullLimit d a q)
      (gaussian d v) (experiment d v D) := by
  have mx (m) := (outcome_meas d a q).comp (generate_meas v D m)
  have my := outcome_meas d a q
  refine CloudCoordinates.with_firsts mx my (CloudCoordinates.of_traces mx my ?_) (proper d v D)
  intro k w p
  have h := canonical_probes d v D (Sum.elim a Prod.fst)
    (Sum.elim q (fun j : Γ × Option (Fin k) => View.trace (w j.2) (p j.2))) (Sum.rec ok (fun _ => trivial))
  refine h.congr (fun _ => .of_forall fun _ => ?_) (.of_forall fun _ => ?_)
  all_goals apply Prod.ext; · rfl
  all_goals funext i; cases i <;> rfl

end SparseEdge.Bulk.JointEdge
