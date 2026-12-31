module

public import SparseEdge.Bulk.EdgeMixBase
public import SparseEdge.Limit.ScoreCount
public import SparseEdge.Limit.Remove

@[expose] public section


/-! # A common modulus near the predicted Perron centre -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process

open ScoreCount

lemma near_zero {Γ : Type*} {v : Γ → ℂ} {i : Γ}
    {d : ℝ≥0} (hd : 1 < (d:ℝ)) (hv : ‖v i‖ = 1)
    {f : ℂ → ℝ} {r : ℝ} (pos : ∀ z, 0 ≤ f z) (major : ∀ z, ‖z‖ ≤ 3*r → f z = 1)
    (x : Record Γ (Fin 2)) (bad : ∃ w ∈ (x.2 i).roots, ‖w-center (v i) (x.1 0)‖ < 3*r) :
    1 ≤ realAt d v i f true x := by
  obtain ⟨w,hw,e⟩ := bad
  have c : 1 ≤ √((d:ℝ)/(d-1)) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  have a : conj (v i)*w/(√((d:ℝ)/(d-1)):ℂ) - base d true (x.1 0) =
      conj (v i)*(w-center (v i) (x.1 0))/(√((d:ℝ)/(d-1)):ℂ) := by
    have one : conj (v i)*v i = 1 := by rw [mul_comm,Complex.mul_conj',hv]; norm_num
    simp only [EdgeMixed.base,↓reduceIte,ScoreCount.center,mul_sub,mul_div_assoc',← mul_assoc,one]
    push_cast
    ring
  obtain ⟨Z,hZ⟩ := Multiset.exists_cons_of_mem hw
  rw [realAt,oriented,statistic_map,statistic,hZ,Multiset.map_cons,Multiset.sum_cons,a,major]
  · exact le_add_of_nonneg_right (Multiset.sum_nonneg (by simpa using fun y (_ : y ∈ Z) => pos _))
  rw [norm_div,norm_mul,Complex.norm_conj,hv,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) c).trans e.le

private lemma capped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : Measurable X) :
    P.real {x | 1 ≤ X x} ≤ ∫ x, edgeCap (fun _ => X x) ∂P := by
  have a := measurableSet_le (measurable_const (a := (1:ℝ))) m
  rw [← integral_indicator_one a]
  refine integral_mono ((integrable_const _).indicator a)
    (.of_bound (edgeCap.continuous.measurable.comp (Measurable.of_eval fun _ => m)).aestronglyMeasurable
      ‖edgeCap‖ (.of_forall fun _ => edgeCap.norm_coe_le_norm _)) fun x => ?_
  by_cases h : 1 ≤ X x
  · rw [indicator_of_mem h]
    exact le_max_of_le_right (le_min le_rfl h)
  rw [indicator_of_notMem h]
  exact le_max_left _ _

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct hz lim real size

set_option maxHeartbeats 600000 in
theorem safe (i : Γ) :
    Stable (graphLaw d) (graphRecord d z) i (v i) ∧
    Stable (modelLaw d v m) (referenceRecord d v m) i (v i) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  have small (ε : ℝ) (he : 0 < ε) :
      ∃ r > 0, ∀ᶠ n in atTop,
        (graphLaw d n).real {A | ∃ w ∈ ((graphRecord d z n A).2 i).roots,
          ‖w-center (v i) (scores d n A 0)‖ < 3*r} ≤ ε ∧
        (modelLaw d v m n).real {x | ∃ w ∈ ((referenceRecord d v m n x).2 i).roots,
          ‖w-center (v i) (modelScores d v m n x 0)‖ < 3*r} ≤ ε := by
    obtain ⟨r,hr,f,tf,pos,major,mean⟩ := edge_cap (Limit.symmetry_cases (v i)) (half_pos he)
    let u := realAt d v i f true
    have mu := measurable_real hd hv distinct size i tf true
    have t := (base_limit hd hv distinct z hz lim real size (fun _ : Fin 1 => i)
      (g := fun _ => f) (fun _ => tf) (fun _ => true)).continuous_comp continuous_snd
    have l := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ t.forall_aemeasurable
      t.aemeasurable_limit).mp t edgeCap
    let P := (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)
    have mp := (measurePreserving_eval (fun j => (edgeLaw (symmetry (v j)) : Measure Configuration)) i).comp
      (measurePreserving_snd (μ := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))))
    have me : Measurable fun x => edgeCap (fun _ => ∫ z, f z ∂points x) :=
      edgeCap.continuous.measurable.comp (Measurable.of_eval fun _ =>
        Assembly.measurable_points Limit.measurable_points points_finite tf)
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable me.aestronglyMeasurable] at mean
    simp only [Function.comp_def,pointLimit,↓reduceIte,Complex.ofReal_zero,add_zero,modelBase] at l
    have lip : LipschitzWith 1 edgeCap := by
      change LipschitzWith 1 (fun x : Fin 1 → ℝ => max 0 (min 1 (x 0)))
      have h0 : LipschitzWith 1 (fun x : Fin 1 → ℝ => x 0) := LipschitzWith.eval _
      simpa using (LipschitzWith.const (0:ℝ)).max ((LipschitzWith.const 1).min h0)
    have a := transfer_tests h h' (fun _ => .of_discrete) (modelScores_measurable d v m)
      (graph_compare_counts hd hv distinct z hz lim real size) (fun _ : Fin 1 => u)
      (fun _ _ => .of_discrete) (fun n _ => mu n)
      (fun _ => read_real hd hv distinct z hz lim real size i tf true) edgeCap lip
    have c := a.add l
    rw [zero_add] at c
    refine ⟨r,hr,?_⟩
    filter_upwards [l.eventually_le_const (mean.trans_lt (half_lt_self he)),
      c.eventually_le_const (mean.trans_lt (half_lt_self he))] with n m₁ m₂
    rw [sub_add_cancel] at m₂
    exact ⟨(measureReal_mono (fun A => near_zero hd (hv i) pos major (graphRecord d z n A))).trans
      ((capped (P := graphLaw d n) (X := u ∘ graphRecord d z n) .of_discrete).trans m₂),
      (measureReal_mono (fun x => near_zero hd (hv i) pos major (referenceRecord d v m n x))).trans
      ((capped (P := modelLaw d v m n) (mu n)).trans m₁)⟩
  constructor
  · refine stable h (hv i) (graph_scores_tight hd hv distinct 0) fun ε he => ?_
    obtain ⟨r,p,t⟩ := small ε he
    exact ⟨r,p,t.mono fun _ h => h.1⟩
  refine stable h' (hv i) (model_scores_tight hd v m 0) fun ε he => ?_
  obtain ⟨r,p,t⟩ := small ε he
  exact ⟨r,p,t.mono fun _ h => h.2⟩

end SparseEdge.Bulk.JointEdge
