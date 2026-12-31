module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import SparseEdge.Assembly.Moved

@[expose] public section


/-! # The edge limits of Ginibre matrices as a hypothesis

`EdgeLimit` says that the points √m (λ_j(G/√m) - 1) of standard Gaussian matrices of even size converge in law to a point
process, given by its counting measure. It holds for real and for circular matrices by `Limit.edge_limit`. If
it holds for each direction, the statistics of independent matrices, moved by a fixed amount, converge jointly to those of
independent processes (`moved_limit`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Closing Eigen

/-- **The hypothesis on Gaussian matrices**: the points √m (λ_j(G/√m) - 1) of standard Gaussian matrices of even size
m = 2M converge in law, as M → ∞, to the random points with the counting measure E. This is convergence in law of the
sums of finitely many smooth test functions with compact support, jointly. -/
def EdgeLimit (N : Noise) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Measure ℂ) :
    Prop :=
  ∀ (k : ℕ) (f : Fin k → ℂ → ℝ), (∀ i, Test (f i)) →
    TendstoInDistribution (fun M (g : Fin (2*M) × Fin (2*M) × Fin N.c → ℝ) i => statistic (f i) (ginibrePoints N g))
      atTop (fun ω i => ∫ x, f i x ∂E ω) (fun _ => std _) P

/-! ### Measurability -/

section measurable
variable {Ω : Type*} [MeasurableSpace Ω] {E : Ω → Measure ℂ} (mE : Measurable E) (fE : ∀ ω, IsLocallyFiniteMeasure (E ω))
  {f : ℂ → ℝ} (tf : Test f)
include fE tf

omit [MeasurableSpace Ω] in
/-- The sum of a test function over the moved points is continuous in the translation. -/
lemma continuous_translate (ω : Ω) : Continuous fun a : ℝ => ∫ x, f (x+a) ∂E ω := by
  have := fE ω
  obtain ⟨B, hB⟩ := tf.compact.exists_bound_of_continuous tf.smooth.continuous
  obtain ⟨R, hR⟩ := tf.compact.isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.2 fun a => ?_
  let K := closedBall (0:ℂ) (R+|a|+1)
  refine continuousAt_of_dominated (bound := K.indicator fun _ => B) (.of_forall fun b =>
    (tf.smooth.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable) ?_ ?_
    (.of_forall fun x => (tf.smooth.continuous.comp (by fun_prop : Continuous fun b : ℝ => x+(b:ℂ))).continuousAt)
  · filter_upwards [Metric.ball_mem_nhds a one_pos] with b hb
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hB _
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (f := f), norm_zero]
      intro c
      have c := mem_closedBall_zero_iff.1 (hR c)
      refine hx (mem_closedBall_zero_iff.2 ?_)
      have t := norm_sub_norm_le x (-(b:ℂ))
      rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] at t
      have := abs_sub_abs_le_abs_sub b a
      rw [mem_ball, Real.dist_eq] at hb
      linarith
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

include mE

/-- The sum of a test function over random points is measurable. -/
lemma measurable_points : Measurable fun ω => ∫ x, f x ∂E ω := by
  have m := tf.smooth.continuous.measurable
  have e (ω : Ω) : ∫ x, f x ∂E ω = (∫⁻ x, .ofReal (f x) ∂E ω).toReal-(∫⁻ x, .ofReal (-f x) ∂E ω).toReal := by
    have := fE ω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact)
  simp only [e]
  exact ((Measure.measurable_lintegral m.ennreal_ofReal).comp mE).ennreal_toReal.sub
    ((Measure.measurable_lintegral m.neg.ennreal_ofReal).comp mE).ennreal_toReal

/-- It is measurable jointly in the translation and the points. -/
lemma measurable_translate : Measurable fun x : ℝ × Ω => ∫ y, f (y+x.1) ∂E x.2 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun (a : ℝ) (ω : Ω) => ∫ y, f (y+a) ∂E ω)
    (continuous_translate fE tf) fun a => (measurable_points mE fE (by simpa using tf.affine one_ne_zero (a:ℂ))
      ).stronglyMeasurable).measurable
end measurable

/-! ### Independent matrices -/

/-- The mean of a function of independent images. -/
lemma pi_mean {Γ J : Type*} [Fintype Γ] [Fintype J] {Ω : Γ → Type*} [∀ s, MeasurableSpace (Ω s)] (P : ∀ s, Measure (Ω s))
    [∀ s, IsProbabilityMeasure (P s)] {X : ∀ s, Ω s → J → ℝ} (mX : ∀ s, Measurable (X s)) (G : (Γ → J → ℝ) →ᵇ ℝ) :
    ∫ u, G u ∂Measure.pi (fun s => (P s).map (X s)) = ∫ g, G (fun s => X s (g s)) ∂Measure.pi P := by
  rw [← Measure.pi_map_pi fun s => (mX s).aemeasurable]
  exact integral_map (Measurable.of_eval fun s => (mX s).comp (measurable_pi_apply s)).aemeasurable
    G.continuous.measurable.aestronglyMeasurable

variable {Γ : Type*} [Fintype Γ] {v : Γ → ℂ} {Ω : Γ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)}
  [∀ r, IsProbabilityMeasure (P r)] {E : ∀ r, Ω r → Measure ℂ} (mE : ∀ r, Measurable (E r))
  (fE : ∀ r ω, IsLocallyFiniteMeasure (E r ω)) (edge : ∀ r, EdgeLimit (symmetry (v r)) (P r) (E r))
  {k : ℕ} (r : Fin k → Γ) {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ)
include mE fE edge tf

/-- **Independent matrices at a fixed translation.** -/
theorem moved_limit {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (y : ℝ × ℝ) :
    Tendsto (fun n => movedMean v r f F (2*M n) 1 y) atTop
      (𝓝 (∫ ω, F (y.2, fun i => ∫ x, f i (x+y.1) ∂E (r i) (ω (r i))) ∂Measure.pi P)) := by
  have tg (i) : Test fun x => f i (x+y.1) := by simpa using (tf i).affine one_ne_zero (y.1:ℂ)
  let X (n : ℕ) (s : Γ) (g : Fin (2*M n) × Fin (2*M n) × Fin (symmetry (v s)).c → ℝ) (i : Fin k) : ℝ :=
    statistic (fun x => f i (x+y.1)) (ginibrePoints (symmetry (v s)) g)
  let Y (s : Γ) (ω : Ω s) (i : Fin k) : ℝ := ∫ x, f i (x+y.1) ∂E s ω
  have mX (n s) : Measurable (X n s) := Measurable.of_eval fun i => measurable_ginibre _ (tg i)
  have mY (s) : Measurable (Y s) := Measurable.of_eval fun i => measurable_points (mE s) (fE s) (tg i)
  let G : (Γ → Fin k → ℝ) →ᵇ ℝ := F.compContinuous ⟨fun u => (y.2, fun i => u (r i) i), by fun_prop⟩
  have laws (s) := ((edge s) k _ tg).tendsto.comp hM
  have joint := ((ProbabilityMeasure.continuous_pi (α := fun _ : Γ => Fin k → ℝ)).tendsto _).comp (tendsto_pi_nhds.2 laws)
  have key := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 joint) G
  have lim : Tendsto (fun n => ∫ u, G u ∂Measure.pi (fun s => (std _).map (X n s))) atTop
    (𝓝 (∫ u, G u ∂Measure.pi (fun s => (P s).map (Y s)))) := key
  rw [pi_mean P mY] at lim
  refine lim.congr fun n => ?_
  rw [pi_mean _ (mX n)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have e : movedStat v r f 1 y.1 g = fun i => X n (r i) (g (r i)) i := by
    funext i; simp only [movedStat, X, Complex.ofReal_one, one_mul]
  change F (y.2, fun i => X n (r i) (g (r i)) i) = F (y.2, movedStat v r f 1 y.1 g)
  rw [e]

end SparseEdge.Assembly
