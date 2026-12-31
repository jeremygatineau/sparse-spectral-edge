module

public import SparseEdge.Bulk.JointRead

@[expose] public section


/-! # Identification by fixed-translation experiments

All finite lists of regularized counts, smooth zero sums and marked pair
reads are observed on a single matrix before taking the size limit. -/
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

variable {I : Type*} [Fintype I] {N : Noise}
    (kind : N = complexNoise ∨ N = realNoise) (D : Disks)
    (d p : ℝ) (q : I → View) (ok : ∀ i, (q i).allowed N)

include kind ok in
theorem canonical :
    TendstoInDistribution (fun m g i => (q i).observe d p (pencilAt N m g)) atTop
      (fun x i => (q i).read d p x) (distLaw N) (joint kind D : Measure Window) := by
  let X (m : ℕ) (g : space N m) (i : I) := (q i).observe d p (pencilAt N m g)
  let Y (x : Window) (i : I) := (q i).read d p x
  have mx (m) : Measurable (X m) := Measurable.of_eval fun i => observe_meas kind _ _ _ _
  have c : Continuous Y := continuous_pi fun i => (q i).continuous d p
  refine ⟨fun m => (mx m).aemeasurable,c.measurable.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F₀ ⟨C,hC⟩ ⟨L,hL⟩
  let F : (I → ℝ) →ᵇ ℝ := ⟨⟨F₀,hL.continuous⟩,C,hC⟩
  have cauchy : CauchySeq (fun m => ∫ g, F (X m g) ∂distLaw N m) := by
    rcases isEmpty_or_nonempty I with e|e
    · have h (m g) : X m g = 0 := Subsingleton.elim _ _
      simp only [h,integral_const,probReal_univ,one_smul]
      exact cauchySeq_const (β := ℕ) (F 0)
    refine cauchy_of_pairs fun a b ha hb => ?_
    have l := edge_input kind ha
    have r := edge_input kind hb
    exact transfer_tests l r (X := fun _ _ (_ : Unit) => (0:ℝ)) (X' := fun _ _ (_ : Unit) => (0:ℝ))
      (fun _ => measurable_const) (fun _ => measurable_const)
      (fun w κ hk G => (edge_same kind ha hb).merge l r w κ hk
        (G.compContinuous ⟨fun x => (0,x.2),continuous_const.prodMk continuous_snd⟩))
      (fun i x => (q i).observe d p (x.2 ()))
      (fun n i => observe_meas kind d p (a n) _) (fun n i => observe_meas kind d p (b n) _)
      (fun i => view_readable ha hb d p (q i) (ok i)) F hL
  obtain ⟨s,hs,t,_⟩ := (extract kind D).choose_spec
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t (F.compContinuous ⟨Y,c⟩)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete cauchy
  have h : Tendsto (fun n => ∫ g, F (X (s n) g) ∂distLaw N (s n)) atTop
      (𝓝 (∫ x, F (Y x) ∂(joint kind D : Measure Window))) := by
    refine l.congr' ?_
    filter_upwards [hs.tendsto_atTop.eventually_gt_atTop 0] with n hn
    refine (integral_map (sample_meas N D (s n)).aemeasurable
      (F.continuous.comp c).aestronglyMeasurable).trans ?_
    exact integral_congr_ae (.of_forall fun g => congrArg F (funext fun i => sample_eq D d p hn g _ (ok i)))
  rw [tendsto_nhds_unique (hy.comp hs.tendsto_atTop) h] at hy
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map c.measurable.aemeasurable hL.continuous.aestronglyMeasurable]
  exact hy.congr fun m => (integral_map (mx m).aemeasurable F.continuous.aestronglyMeasurable).symm

variable {Γ : Type*} [Fintype Γ] (v : Γ → ℂ) (a : I → Γ)

abbrev product (v : Γ → ℂ) (D : Disks) := Measure.pi fun r =>
  (joint (Limit.symmetry_cases (v r)) D : Measure Window)

def data (d : ℝ) (a : I → Γ) (q : I → View) (x : Score × (Γ → Window)) : Score × (I → ℝ) :=
  (x.1,fun i => (q i).read d x.1.1 (x.2 (a i)))

omit [Fintype I] [Fintype Γ] in
private lemma gather {E : Type*} [MeasurableSpace E] (r : I → Γ)
    (f : I → ℝ × E → ℝ) (m : ∀ i, Measurable (f i)) :
    Measurable (fun x : Score × (Γ → E) => (x.1, fun i => f i (x.1.1,x.2 (r i)))) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (m i).comp (measurable_fst.fst.prodMk ((measurable_pi_apply (r i)).comp measurable_snd)))

omit [Fintype I] [Fintype Γ] in
lemma data_meas : Measurable (data d a q) :=
  gather a (fun i (x : ℝ × Window) => (q i).read d x.1 x.2) (fun i => (q i).measurable d)

def frozen (v : Γ → ℂ) (d : ℝ) (a : I → Γ) (q : I → View) (m : ℕ)
    (y : Score) (g : Noises v m) : Score × (I → ℝ) :=
  (y,fun i => (q i).observe d y.1 (pencilAt _ m (g (a i))))

omit [Fintype Γ] [Fintype I] in
lemma frozen_meas (m : ℕ) (y : Score) : Measurable (frozen v d a q m y) :=
  measurable_const.prodMk (Measurable.of_eval fun i => (observe_meas (Limit.symmetry_cases (v (a i))) d y.1 m (q i)).comp
    (measurable_pi_apply _))

theorem fixed (valid : ∀ i, (q i).allowed (symmetry (v (a i))))
    (F : Score × (I → ℝ) →ᵇ ℝ) (y : Score) :
    Tendsto (fun m => ∫ g, F (frozen v d a q m y g) ∂mixedLaw v m) atTop
      (𝓝 (∫ x, F (data d a q (y,x)) ∂product v D)) := by
  classical
  let Q (r : Γ) (i : I) := if a i = r then q i else View.trace 1 one_pos
  have ok (r i) : (Q r i).allowed (symmetry (v r)) := by
    unfold Q; split
    · next e => rw [← e]; exact valid _
    exact trivial
  have t (r) := canonical (Limit.symmetry_cases (v r)) D d y.1 (Q r) (ok r)
  have vlim := ((ProbabilityMeasure.continuous_pi (α := fun _ : Γ => I → ℝ)).tendsto _).comp
    (tendsto_pi_nhds.mpr fun r => (t r).tendsto)
  let G := F.compContinuous ⟨fun w : Γ → I → ℝ => (y,fun i => w (a i) i),by fun_prop⟩
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp vlim G
  have m (r) : Measurable (fun x i => (Q r i).read d y.1 x) :=
    (continuous_pi fun i => (Q r i).continuous d y.1).measurable
  change Tendsto (fun n => ∫ w, G w ∂Measure.pi (fun r => (distLaw (symmetry (v r)) n).map
    (fun g i => (Q r i).observe d y.1 (pencilAt _ n g)))) atTop
      (𝓝 (∫ w, G w ∂Measure.pi fun r => (joint (Limit.symmetry_cases (v r)) D : Measure Window).map
        (fun x i => (Q r i).read d y.1 x))) at l
  rw [pi_mean _ m] at l
  have c (n r) : Measurable (fun g i => (Q r i).observe d y.1 (pencilAt (symmetry (v r)) n g)) :=
    Measurable.of_eval fun i => observe_meas (Limit.symmetry_cases _) _ _ _ _
  simp_rw [pi_mean _ (c _)] at l
  simpa only [G,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk,Q,↓reduceIte]
    using! l

end SparseEdge.Bulk.JointEdge
