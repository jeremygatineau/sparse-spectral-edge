module

public import SparseEdge.Limit.PathNoise

@[expose] public section


/-! # Test integrals of the conditional product

Retain the full mark vector, and rescale each Gaussian cloud to the
normalization of the singular values in the statement. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate ContDiff BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks Perron MicroLaw MicroLaw.Process MicroLaw.Closing MicroLaw.Replace
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ} {p : Γ → ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ}

abbrev JointSpace (Γ : Type*) := Marks × (Γ → Cloud)

def conditional (d : ℝ) (v : Γ → ℂ) (p : Γ → ℝ) : Kernel Marks (JointSpace Γ) :=
  ⟨fun x => ((diracProba x).prod (clouds d v p x.1.1) : Measure (JointSpace Γ)),
    measurable_of_weak (ProbabilityMeasure.continuous_prod.comp
      (continuous_diracProba.prodMk ((clouds_continuous d v p).comp continuous_fst.fst)))⟩

instance (d : ℝ) (v : Γ → ℂ) (p : Γ → ℝ) : IsMarkovKernel (conditional d v p) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure
    ((diracProba x).prod (clouds d v p x.1.1) : Measure (JointSpace Γ)))⟩

private lemma mix_integral {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (k : X → ProbabilityMeasure Y) (hk : Measurable fun x => (k x : Measure Y))
    (f : Y → ℝ) (i : Integrable f (mix μ k hk : Measure Y)) :
    (∫ y, f y ∂(mix μ k hk : Measure Y)) = ∫ x, ∫ y, f y ∂(k x : Measure Y) ∂(μ : Measure X) := by
  let K : Kernel X Y := ⟨_,hk⟩
  let : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (k x : Measure Y))⟩
  have e : (mix μ k hk : Measure Y) = (K ∘ₖ Kernel.const Unit (μ : Measure X)) () :=
    by rw [Kernel.comp_apply,Kernel.const_apply]; rfl
  rw [e] at i ⊢
  rw [Kernel.integral_comp i,Kernel.const_apply]
  rfl

lemma limit_integral (d : ℝ) (v : Γ → ℂ) (p : Γ → ℝ) (μ : ProbabilityMeasure Marks)
    (f : Marks →ᵇ ℝ) (φ : (Γ → Cloud) →ᵇ ℝ) :
    (∫ y, f y.1*φ y.2 ∂(limit d v p μ : Measure (JointSpace Γ))) =
      ∫ x, f x*(∫ c, φ c ∂(clouds d v p x.1.1 : Measure (Γ → Cloud))) ∂(μ : Measure Marks) := by
  unfold limit
  rw [mix_integral]
  case i =>
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖f‖*‖φ‖) ?_
    exact .of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (φ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∫ y, f y.1*φ y.2 ∂(Measure.dirac x).prod (clouds d v p x.1.1 : Measure (Γ → Cloud))) = _
  rw [integral_prod_mul (fun a => f a) (fun b => φ b),integral_dirac]

/-- The same conditional law governs the first points and has no lost mass. -/
lemma limit_ae (d : ℝ) (v : Γ → ℂ) (p : Γ → ℝ) (μ : ProbabilityMeasure Marks) :
    ∀ᵐ y ∂(limit d v p μ : Measure (JointSpace Γ)), ∀ r,
      (y.2 r).loss = 0 ∧ 0 < (y.2 r).pt 0 ∧ (y.2 r).pt 0 < 1 := by
  rw [ae_all_iff]
  intro r
  have ms : MeasurableSet {w : Cloud | w.loss = 0 ∧ 0 < w.pt 0 ∧ w.pt 0 < 1} := by
    have m := (Cloud.continuous_pt 0).measurable
    exact (measurableSet_eq_fun Cloud.measurable_loss (measurable_const (a := 0))).inter
      ((measurableSet_lt (measurable_const (a := 0)) m).inter (measurableSet_lt m (measurable_const (a := 1))))
  have pr : Measurable fun y : JointSpace Γ => y.2 r := (measurable_pi_apply r).comp measurable_snd
  refine Measure.ae_comp_of_ae_ae (κ := conditional d v p) (μ := (μ : Measure Marks)) (pr ms)
    (.of_forall fun x => ?_)
  let t := fun j => (x.1.1-p j)/√(d/(d-1))
  have k := symmetry_kind (v r)
  have a := (gaussLaw_loss k one_pos (t r)).and
    ((gaussLaw_nonempty k one_pos (t r)).and (gaussLaw_pos k one_pos (t r)))
  exact (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x)).ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun j =>
      (ginibreEdge (symmetry (v j)) (t j) : Measure Cloud)) r).ae a)

def dilation (d : ℝ) := (d/(d-1))^(-(1/4):ℝ)

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq J] in
lemma good_widths (hd : 1 < (d:ℝ)) (good : Good η F g) :
    Good (fun j => η j/dilation d) F g :=
  ⟨fun j => div_pos (good.pos j) (Real.rpow_pos_of_pos (ratio_pos hd) _),
    good.smooth,good.supp,good.flat⟩

omit [DecidableEq Γ] in
lemma cloud_test (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (p : Γ → ℝ) (good : Good η F g) (x : ℝ) :
    (∫ y, test η F g (y,0) ∂(clouds d v p x : Measure (Γ → Cloud))) =
      g 0*∏ r, atPath d v p (fun j => η j/dilation d) F r x := by
  have l0 : 0 < dilation d := Real.rpow_pos_of_pos (ratio_pos hd) _
  simp only [test,integral_const_mul]
  change g 0 * (∫ y, _ ∂Measure.pi fun r =>
    (ginibreEdge (symmetry (v r)) ((x-p r)/√((d:ℝ)/(d-1))) : Measure Cloud)) = _
  rw [integral_fintype_prod_eq_prod (fun r (w : Cloud) => F r fun j => w.trace (η j))]
  refine congrArg (g 0 * ·) (prod_congr rfl fun r _ => ?_)
  have e := congrArg Subtype.val (gaussLaw_ginibre (v r) (x-p r) (ratio_pos hd))
  have c : Continuous fun w : Cloud => F r fun j => w.trace (η j) :=
    (good.smooth r).continuous.comp (continuous_pi fun _ => Cloud.continuous_trace _)
  change Measure.map (Cloud.dilate (dilation d)) _ = (ginibreEdge _ _ : Measure Cloud) at e
  rw [← e, integral_map (Cloud.continuous_dilate _).measurable.aemeasurable c.aestronglyMeasurable]
  simp only [Cloud.dilate_trace _ l0]
  exact gaussLaw_test (symmetry_kind _) (ratio_pos hd) _ (fun j => div_pos (good.pos j) l0)
    (good.smooth r) (good.supp r)

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq J] in
lemma scaled_test (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (good : Good η F g)
    (n : ℕ) (A : Sample n) (r : Γ) :
    F r (fun j => (cloud (edgeMatrix d (z r n) A)).trace (η j)) =
      F r (fun j => Resolvent.reg (η j/dilation d)
        (((scale n:ℂ)⁻¹) • SingularValues.shifted d (z r n) A)) := by
  have l0 : 0 < dilation d := Real.rpow_pos_of_pos (ratio_pos hd) _
  refine congrArg (F r) (funext fun j => ?_)
  unfold dilation at l0 ⊢
  rw [edgeMatrix_eq, cloud_dilate l0, Cloud.dilate_trace _ l0, cloud_trace _ (div_pos (good.pos j) l0)]
  rfl

end SparseEdge.Limit.PathRound
