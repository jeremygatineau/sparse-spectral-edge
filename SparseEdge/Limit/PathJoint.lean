module

public import SparseEdge.Limit.PathMixture
public import SparseEdge.Limit.PathTests

@[expose] public section


/-! # Singular configurations jointly with the sequence of walk ratios

Apply the conditional comparison to bounded continuous functions of all
the retained coordinates. Convert the product of the limiting means into
the conditional product kernel. Marginal tightness suffices to conclude. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks Perron Perron.PathTransfer Perron.PathCoupling
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Closing
open SingularValues hiding scale test

variable {d : ℝ≥0} {μ : ProbabilityMeasure WalkVector} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
  {z : Γ → ℕ → ℂ} {v : Γ → ℂ} {p : Γ → ℝ}

private lemma weight_swap (h : WalkLimit d id μ) (f : Marks →ᵇ ℝ) (W : ∀ n, Sample n → ℝ)
    {B : ℝ} (bd : ∀ n A, |W n A| ≤ B) :
    Tendsto (fun n => (∫ A, f (marks d n A)*W n A ∂Perron.graph d n) -
      ∫ A, f (record d (vector d n A.2))*W n A.1 ∂Perron.PathCoupling.law d n) atTop (𝓝 0) := by
  have a := retained_marks h
  rw [← project_snd] at a
  let D := fun w : Pair => f (marks d w.1 w.2.1)-f (record d (vector d w.1 w.2.2))
  have c : Tendsto D (coupled d) (𝓝 0) := by
    have u := PathTransfer.small a (original_near h.degree)
      (g := fun x => f (x.1+x.2)-f x.2) (by fun_prop) (by simp)
    simpa only [sub_add_cancel,D] using u
  have b : ∀ w, abs |D w| ≤ ‖f‖+‖f‖ := fun w => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have t := (mean_of_probability b (by simpa only [abs_zero] using c.abs)).mul_const B
  rw [zero_mul] at t
  refine squeeze_zero_norm (fun n => ?_) t
  have m : Perron.graph d n = (Perron.PathCoupling.law d n).map Prod.fst := (PathCoupling.fst_map _ _).symm
  rw [m, integral_map measurable_fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    ← FiniteMean.sub, ← integral_mul_const]
  refine FiniteMean.norm_le fun A => ?_
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (bd n A.1) (abs_nonneg _)

def graphCloud (d : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) (r : Γ) :=
  cloud (edgeMatrix d (z r n) A)

set_option maxHeartbeats 600000 in
private lemma cloud_tight (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) :
    IsTightMeasureSet (Set.range fun n => (Perron.graph d n).map (graphCloud d z n)) := by
  rcases isEmpty_or_nonempty Γ with h | h
  · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ =>
      ⟨Set.univ, (Set.subsingleton_univ).isCompact, fun _ _ => by simp⟩
  have a : Tendsto (distLaw (Perron.graph d) (perronEdge d z)) atTop
      (𝓝 (randomEdgeOf d v p (doubled d : Measure (ℝ × ℝ)))) :=
    perron_edge hd z hv conv distinct real lim
  have t := tight_of_tendsto (push a continuous_fst)
  exact t

set_option maxHeartbeats 800000 in
private lemma joint_test (h : WalkLimit d id μ) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r)))
    (f : Marks →ᵇ ℝ) {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ}
    {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ} (good : Good η F g) :
    Tendsto (fun n => ∫ A, f (marks d n A)*test η F g (graphCloud d z n A,0) ∂Perron.graph d n)
      atTop (𝓝 (∫ x, f x.1*test η F g (x.2,0) ∂(limit d v p (markLaw d μ) : Measure (JointSpace Γ)))) := by
  have hd := h.degree
  obtain ⟨φ,eq⟩ := good.exists_eq
  let ψ := φ.compContinuous (⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩ :
    C(Γ → Cloud,State Γ))
  have ps (x : Γ → Cloud) : ψ x = test η F g (x,0) := congrFun eq _
  let m := fun x : Marks => ∫ y, ψ y ∂(clouds d v p x.1.1 : Measure (Γ → Cloud))
  have cm : Continuous m := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
    ((clouds_continuous d v p).comp continuous_fst.fst)
  let G : Marks →ᵇ ℝ := f * .ofNormedAddCommGroup m cm ‖ψ‖ fun _ => ψ.norm_integral_le_norm _
  let W := fun n (A : Sample n) => f (record d (vector d n A))*g 0
  have ga := good_widths hd good
  have bound (n A) : |W n A| ≤ ‖f‖ * |g 0| := by
    unfold W; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (abs_nonneg _)
  have a := weight_swap h f (fun n A => ψ (graphCloud d z n A)) (fun _ _ => ψ.norm_coe_le_norm _)
  have b := noisy_weight h hv conv distinct real lim ga bound
  have c := weak_iff.1 (retained_marks h) G
  have gm (x : Marks) : G x = f x*(g 0*∏ r, atPath d v p (fun j => η j/dilation d) F r x.1.1) := by
    change f x*m x = _
    simp only [m,ps,cloud_test hd v p good]
  have e (n : ℕ) (A : Sample n) :
      ψ (graphCloud d z n A) = g 0 * ∏ r, F r (fun j => Resolvent.reg (η j/dilation d)
        (((scale n:ℂ)⁻¹) • SingularValues.shifted d (z r n) A)) := by
    rw [ps,test]
    exact congrArg (g 0 * ·) (prod_congr rfl fun r _ => scaled_test hd z good n A r)
  rw [show (∫ x, f x.1*test η F g (x.2,0) ∂(limit d v p (markLaw d μ) : Measure (JointSpace Γ))) =
    ∫ x, G x ∂(markLaw d μ : Measure Marks) from by
      have t := limit_integral d v p (markLaw d μ) f ψ
      simp only [ps] at t
      exact t.trans (integral_congr_ae (.of_forall fun x => by
        change f x*_ = f x*m x
        simp only [m,ps]))]
  have u := (a.add b).add c
  rw [zero_add,zero_add] at u
  refine u.congr fun n => ?_
  simp only [← ps, e, W, gm, record, ← mul_assoc]
  ring

set_option maxHeartbeats 600000 in
/-- The conditional product given all walk coordinates, for every moving family. -/
theorem path_joint (h : WalkLimit d id μ) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    Joint d v (markLaw d μ) := by
  intro z conv real p lim
  let Y := fun n (A : Sample n) => (marks d n A,graphCloud d z n A)
  change Tendsto (distLaw (Perron.graph d) Y) atTop (𝓝 _)
  refine joint_tests (.prodMk ?_ ?_) ?_
  · refine (tight_of_tendsto (mark_limit h)).subset ?_
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(Measure.map_map (f := Y n) measurable_fst .of_discrete).symm⟩
  · refine (cloud_tight h.degree hv conv distinct real lim).subset ?_
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(Measure.map_map (f := Y n) measurable_snd .of_discrete).symm⟩
  · intro f J _ _ η F g good
    obtain ⟨φ,eq⟩ := good.exists_eq
    have c : Continuous (fun x : JointSpace Γ => f x.1 * test η F g (x.2,0)) := by
      rw [← eq]; fun_prop
    refine (joint_test h hv conv distinct real lim f good).congr fun n => ?_
    exact (integral_map (φ := Y n) Measurable.of_discrete.aemeasurable c.aestronglyMeasurable).symm

end SparseEdge.Limit.PathRound
