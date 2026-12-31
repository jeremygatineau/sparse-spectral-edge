module

public import Mathlib.Probability.Kernel.Composition.Prod
public import SparseEdge.Limit.JointCoupling

@[expose] public section


/-! # The limit law at moving deterministic shifts

Draw (P,H) once. Conditional on this pair take independent Ginibre clouds
of parameters (P-wᵣ)/√c, retaining both coordinates of the pair. -/

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Process MicroLaw.Closing Perron

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ)

lemma joint_measurable_pair : Measurable fun x : ℝ × ℝ =>
    (Measure.dirac x.1).prod
      ((Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x.1-w r)/√(d/(d-1))) : Measure Cloud)).prod
        (Measure.dirac x.2)) := by
  let K : Kernel (ℝ × ℝ) (State Γ) := ⟨_, joint_measurable v w (d/(d-1))⟩
  have : IsMarkovKernel K := ⟨fun x => by
    change IsProbabilityMeasure ((Measure.pi fun r =>
      (ginibreEdge (symmetry (v r)) ((x.1-w r)/√(d/(d-1))) : Measure Cloud)).prod (Measure.dirac x.2))
    infer_instance⟩
  have m := ((Kernel.deterministic Prod.fst measurable_fst).prod K).measurable
  convert m using 1
  funext x
  rw [Kernel.prod_apply]
  rfl

/-- The joint law of P, the moving-shift clouds and H. -/
def jointEdge (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) : ProbabilityMeasure (ℝ × State Γ) :=
  ⟨(gaussPair (1/(d-1)) (1/√d)).bind fun x => (Measure.dirac x.1).prod
    ((Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x.1-w r)/√(d/(d-1))) : Measure Cloud)).prod
      (Measure.dirac x.2)),
    isProbabilityMeasure_bind (joint_measurable_pair d v w).aemeasurable (.of_forall fun _ => inferInstance)⟩

lemma jointEdge_score : (jointEdge d v w).map Prod.snd = randomEdgeJoint d v w := by
  refine Subtype.ext ((Measure.map_bind (joint_measurable_pair d v w).aemeasurable
    measurable_snd.aemeasurable).trans ?_)
  simp only [Measure.map_snd_prod, measure_univ, one_smul]
  rfl

lemma jointEdge_pair : (jointEdge d v w : Measure (ℝ × State Γ)).map (fun y => (y.1,y.2.2)) =
    gaussPair (1/(d-1)) (1/√d) := by
  refine (Measure.map_bind (joint_measurable_pair d v w).aemeasurable
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable).trans ?_
  refine Eq.trans ?_ Measure.bind_dirac
  refine congrArg _ (funext fun x => ?_)
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left,
    Measure.prod_dirac, Measure.map_map (by fun_prop) measurable_prodMk_right]
  simp only [Function.comp_def, Measure.map_const, measure_univ, one_smul]

variable {d}

lemma jointEdge_perron (hd : 1 < d) : (jointEdge d v w).map (fun y => (y.2.1,y.1)) =
    randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ)) := by
  refine Subtype.ext ((Measure.map_bind (joint_measurable_pair d v w).aemeasurable
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).aemeasurable).trans ?_)
  change _ = ((radiusLaw d).map (fun x => (x,x))).bind _
  rw [Measure.bind_map (by fun_prop) (joint_measurable v w _).aemeasurable, radiusLaw, ← gaussPair_fst hd,
    Measure.bind_map measurable_fst.aemeasurable (by
      exact ((joint_measurable v w _).comp (measurable_id.prodMk measurable_id)).aemeasurable)]
  refine congrArg _ (funext fun x => ?_)
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left,
    Measure.prod_dirac, Measure.map_map (by fun_prop) measurable_prodMk_right, Measure.prod_dirac]
  rfl

/-- Almost surely each limiting cloud has no mass at infinity and a finite, positive first point. -/
theorem jointEdge_ae (hd : 1 < d) :
    ∀ᵐ y ∂(jointEdge d v w : Measure (ℝ × State Γ)), ∀ r,
      (y.2.1 r).loss = 0 ∧ 0 < (y.2.1 r).pt 0 ∧ 0 < (y.2.1 r).first := by
  have a := randomEdgeJoint_ae hd v w
  rw [← jointEdge_score] at a
  exact ae_of_ae_map measurable_snd.aemeasurable a

/-- Gluing the two state limits needs only a single direction, even for a moving shift. -/
theorem jointEdge_of_marginals [Nonempty Γ] (hd : 1 < d) {μ : ℕ → ProbabilityMeasure (ℝ × State Γ)}
    (hs : Tendsto (fun n => (μ n).map Prod.snd) atTop (𝓝 (randomEdgeJoint d v w)))
    (hp : Tendsto (fun n => (μ n).map (fun y => (y.2.1,y.1))) atTop
      (𝓝 (randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ))))) :
    Tendsto μ atTop (𝓝 (jointEdge d v w)) := by
  rw [← jointEdge_score] at hs
  rw [← jointEdge_perron v w hd] at hp
  let r := Classical.arbitrary Γ
  have h : 0 < √(d/(d-1)) := Real.sqrt_pos.2 (ratio_pos hd)
  refine tendsto_of_recovery hs hp (f := fun y => w r + Radius.param (y r)*√(d/(d-1)))
    (((Radius.measurable_param.comp (measurable_pi_apply r)).mul_const _).const_add _) ?_
  rw [jointEdge_perron v w hd]
  filter_upwards [Radius.perron_excess d v w] with y hy
  rw [Radius.param_eq (hy r), div_mul_cancel₀ _ h.ne']
  ring

end SparseEdge.Limit
