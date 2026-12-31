module

public import SparseEdge.Bulk.JointAverage
public import SparseEdge.Bulk.JointCompare
public import SparseEdge.Limit.Exact

@[expose] public section


/-! # The joint graph limit for all finite probe lists -/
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

variable {I : Type*} [Fintype I] {Γ : Type*} [Fintype Γ]

abbrev experiment (d : ℝ) (v : Γ → ℂ) (D : Disks) := (Limit.pairLaw d).prod (product v D)

lemma valid {w : ℂ} {q : View} (h : ViewFits w q) : q.allowed (symmetry w) := by
  cases q with
  | mark => exact ite_eq_right (show ¬ w.im = 0 from h)
  | _ => trivial

lemma mean_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (D : Disks)
    (a : I → Γ) (q : I → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (F : Score × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (lip : LipschitzWith L F)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ∫ ω, F (model d v m a q n ω) ∂modelLaw d v m n) atTop
      (𝓝 (∫ x, F (data d a q x) ∂experiment d v D)) := by
  let φ := fun n => avg v d a q F (m n)
  have law : TendstoInDistribution (EdgeIndependent.score d) atTop id (tiltedLaw d time)
      (Limit.pairLaw d) := trace_law hd (norm_one (α := ℂ))
  have merge := law_merge (φ := φ) (ψ := φ) law (fun _ => .of_discrete)
    (fun n => avg_meas v d a q F (m n)) (fun _ => .of_discrete)
    (fun n => avg_bound v d a q F (m n)) (fun n => avg_bound v d a q F (m n))
    (fun _ _ hp => .of_forall fun _ _ _ => by simpa using hp.le)
    (fun R _ he => by
      obtain ⟨δ,hδ,t⟩ := equi v d a q F lip R he
      exact ⟨δ,hδ,hm.eventually t⟩)
  have t : Tendsto (fun n => ∫ y, φ n y ∂Limit.pairLaw d)
      atTop (𝓝 (∫ x, F (data d a q x) ∂experiment d v D)) := by
    rw [experiment,integral_prod (fun x => F (data d a q x)) (.of_bound (F.continuous.measurable.comp
      (data_meas d q a)).aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (avg_meas v d a q F (m n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (avg_bound v d a q F (m n)))
      (.of_forall fun y => (fixed D d q v a (fun i => valid (ok i)) F y).comp hm)
  have u := merge.add t
  rw [zero_add] at u
  refine u.congr fun n => ?_
  rw [sub_add_cancel]
  exact (integral_prod (fun ω => F (model d v m a q n ω))
    (.of_bound (F.continuous.measurable.comp (meas_model d v m a q n)).aestronglyMeasurable
      ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))).symm

variable [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include hd hv distinct hz lim real

theorem probes (D : Disks) (a : I → Γ) (q : I → View)
    (ok : ∀ i, ViewFits (v (a i)) (q i)) :
    TendstoInDistribution (graph d z a q) atTop (data d a q) (graphLaw d) (experiment d v D) := by
  have mx := data_meas d q a
  rcases isEmpty_or_nonempty Γ with h | h
  · have e : IsEmpty I := ⟨fun i => isEmptyElim (a i)⟩
    have p := (moving_exact_radius hd hv distinct z hz lim real).continuous_comp continuous_fst
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => Measurable.of_discrete.aemeasurable) mx.aemeasurable).mpr fun F => ?_
    let G := F.compContinuous ⟨fun y : Score => (y,0),by fun_prop⟩
    have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ p.forall_aemeasurable
      p.aemeasurable_limit).mp p G
    have b (x : Score × (I → ℝ)) : F x = G x.1 := congrArg F (Prod.ext rfl (Subsingleton.elim _ _))
    simp_rw [b]
    change Tendsto _ _ (𝓝 (∫ x, G x.1 ∂(Limit.pairLaw d).prod (product v D)))
    change Tendsto _ _ (𝓝 (∫ x, G x.1 ∂(Limit.pairLaw d).prod (plainEdge v : Measure (Γ → Cloud)))) at t
    rw [integral_fun_fst,probReal_univ,one_smul] at t ⊢
    exact t
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable,mx.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  let F : Score × (I → ℝ) →ᵇ ℝ := ⟨⟨f,hL.continuous⟩,C,hC⟩
  have size := even_sized hd
  have h := compare hd hv distinct z hz lim real size a q ok F hL
  have t := h.add (mean_limit hd D a q ok F hL (sized_large hd size))
  rw [zero_add] at t
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map mx.aemeasurable hL.continuous.aestronglyMeasurable]
  refine t.congr fun n => ?_
  rw [integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable]
  exact sub_add_cancel _ _

end SparseEdge.Bulk.JointEdge
