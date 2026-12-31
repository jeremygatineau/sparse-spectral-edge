module

public import SparseEdge.Bulk.EdgeMixCompare
public import SparseEdge.Bulk.EdgeResample

@[expose] public section


/-! # The model with only real observations retained in the base vector -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift EdgeCompare EdgeCanonical EdgeIndependent Perron Own Nearby

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {k : ℕ} {d : ℝ≥0} {v : Γ → ℂ}
  [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m) (a : Fin k → Γ) {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
  (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (own : I → Bool)

def pointLimit (d : ℝ) (a : Fin k → Γ) (g : Fin k → ℂ → ℝ) (b : Fin k → Bool)
    (x : Score × (Γ → Configuration)) : Base (Fin k) :=
  (x.1,fun j => ∫ y, g j (y+(if b j then 0 else x.1.1/(2*√(d/(d-1))) : ℝ)) ∂points (x.2 (a j)))

include tg in
omit [DecidableEq Γ] [Fintype Γ] in
lemma measurable_pointLimit : Measurable (pointLimit d a g b) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_translate Limit.measurable_points points_finite (tg i)).comp
      (f := fun x : Score × (Γ → Configuration) =>
        (if b i then (0:ℝ) else x.1.1/(2*√((d:ℝ)/(d-1))),x.2 (a i))) ?_)
  split <;> fun_prop

include hd hv distinct size tg

include hz lim real in
theorem base_limit [Nonempty Γ] :
    TendstoInDistribution (modelBase d v m a g b) atTop (pointLimit d a g b)
      (modelLaw d v m) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) := by
  have h := moving_centers_limit hd hv distinct z hz lim real a g tg b
  have my := model_meas hd hv distinct size a tg b
  refine ⟨fun n => (my n).aemeasurable,h.aemeasurable_limit,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro G ⟨C,hC⟩ ⟨L,hL⟩
  let F : Base (Fin k) →ᵇ ℝ := ⟨⟨G,hL.continuous⟩, C,hC⟩
  let H : Data (Fin k) (Fin 0) →ᵇ ℝ := F.compContinuous ⟨Prod.fst,continuous_fst⟩
  have lip : LipschitzWith (L*1) H := hL.comp LipschitzWith.prod_fst
  have c := compare hd hv distinct z hz lim real size a tg b (Fin.elim0 : Fin 0 → Γ)
    (f := fun _ => 0) (fun _ => continuous_const) (fun _ => HasCompactSupport.zero)
    (fun _ => false) (fun i => i.elim0) H lip
  change Tendsto (fun n => ∫ A, G (graphBase d z a g b n A) ∂graphLaw d n -
    ∫ ω, G (modelBase d v m a g b n ω) ∂modelLaw d v m n) atTop (𝓝 0) at c
  have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h F
  change Tendsto (fun n => ∫ A, G (graphBase d z a g b n A) ∂graphLaw d n) atTop
    (𝓝 (∫ x, G (pointLimit d a g b x) ∂(gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v))) at t
  have u := t.sub c
  rw [sub_zero] at u
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map (measurable_pointLimit (d := d) a tg b).aemeasurable hL.continuous.aestronglyMeasurable]
  refine u.congr fun n => ?_
  rw [integral_map (my n).aemeasurable hL.continuous.aestronglyMeasurable]
  exact sub_sub_cancel _ _

end SparseEdge.Bulk.EdgeMixed
