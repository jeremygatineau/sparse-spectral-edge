module

public import SparseEdgeSolution.Eigenvalues.Integer
public import SparseEdgeSolution.Eigenvalues.GraphLimit
public import SparseEdgeSolution.Eigenvalues.Component
public import SparseEdge.Giant.JointWindows

@[expose] public section

/-!
# All directions, for the graph and its giant component
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Limit Eigen Assembly MicroLaw MicroLaw.Closing Own
open scoped ComplexConjugate Matrix BoundedContinuousFunction ENNReal NNReal ContDiff

variable {d : ℝ≥0} {n : ℕ}

/-! ### The statistics of the statement -/

/-- The centre of a window. -/
def centre (d : ℝ≥0) (own : Bool) (A : Graph n) (z : ℂ) : ℂ := (if own then (√(perronRoot A / d) : ℂ) else 1) * z

lemma statistic_graph (d : ℝ≥0) (z : ℂ) (own : Bool) (A : Graph n) (f : ℂ → ℝ) :
    linearStatistic (scaled d A) √(n / edgeConst d) z (centre d own A z) f = statistic f (centerPoints d z own A) := by
  rw [linearStatistic, scaled_eq, centre, perronRoot_eq, centerPoints]
  cases own <;> simp [ownPoints, graphPoints, statistic, eigenvalues, edgeConst, Multiset.map_map]

lemma statistic_giant (d : ℝ≥0) (z : ℂ) (own : Bool) (A : Graph n) (f : ℂ → ℝ) :
    linearStatistic (block (scaled d A) (giant A)) √(n / edgeConst d) z (centre d own A z) f =
      statistic f (Giant.giantCenterPoints d z own A) := by
  have e : Assembly.normalized d (Giant.part A (Giant.giant A)) =
      (block (scaled d A) (Giant.giant A)).submatrix (label (Giant.giant A)) (label (Giant.giant A)) :=
    block_part (fun A => Assembly.normalized d A) A fun i j => by rw [scaled_eq]; rfl
  rw [linearStatistic, giant_eq, centre, perronRoot_eq, Giant.giantCenterPoints, e, eigenvalues, charpoly_block]
  cases own <;> simp [statistic, edgeConst, Multiset.map_map]

/-- A function sees only the points in its support. -/
lemma statistic_disk {f : ℂ → ℝ} {R : ℝ} (hf : ∀ y ∈ tsupport f, ‖y‖ ≤ R) (X : Multiset ℂ) :
    statistic f (X.filter fun y => ‖y‖ ≤ R) = statistic f X := by
  induction X using Multiset.induction with
  | empty => simp
  | cons x X ih =>
    simp only [statistic] at ih ⊢
    by_cases hx : ‖x‖ ≤ R
    · simp [hx, ih]
    · have zero := image_eq_zero_of_notMem_tsupport (f := f) (x := x) fun h => hx (hf x h)
      simp [hx, ih, zero]

/-- Two bounded observables which agree with high probability have the same limit. -/
lemma integral_agree {E : Type*} [TopologicalSpace E] (F : E →ᵇ ℝ) {X Y : ∀ n, Graph n → E} {l : ℝ}
    (h : Tendsto (fun n => ∫ A, F (X n A) ∂graphLaw d n) atTop (𝓝 l))
    (eq : ∀ᶠ x in Walks.sparse (d : ℝ), Y x.1 x.2 = X x.1 x.2) :
    Tendsto (fun n => ∫ A, F (Y n A) ∂graphLaw d n) atTop (𝓝 l) := by
  have t := (likely (S := fun n => {A | Y n A = X n A}) eq).const_mul (2 * ‖F‖)
  rw [mul_zero] at t
  have diff : Tendsto (fun n => (∫ A, F (Y n A) ∂graphLaw d n) - ∫ A, F (X n A) ∂graphLaw d n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) t
    rw [Real.norm_eq_abs]
    refine (Eigen.mean_close (P := graphLaw d n) (B := ‖F‖) (δ := 0) (X := fun A => F (Y n A)) (Y := fun A => F (X n A))
      .of_discrete .of_discrete le_rfl (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
      (s := {A | Y n A = X n A}ᶜ) (fun A hA => ?_)).trans_eq (zero_add _)
    simp [show Y n A = X n A from not_not.1 hA]
  simpa using diff.add h

/-! ### The limit -/

lemma test_shift {f : ℂ → ℝ} (h : ContDiff ℝ ∞ f ∧ HasCompactSupport f) (c : ℂ) : Test fun y => f (y + c) :=
  ⟨h.1.comp (contDiff_id.add contDiff_const), h.2.comp_homeomorph (Homeomorph.addRight c)⟩

/-- The type of the matrices at a point of the circle. -/
def kind (v : ℂ) : Field := if v.im = 0 then .real else .complex

lemma kind_noise (v : ℂ) : (kind v).noise = MicroLaw.Closing.symmetry v := by
  unfold kind MicroLaw.Closing.symmetry
  split_ifs <;> rfl

variable {Γ : Type*} [Fintype Γ]

/-- The limiting process can be replaced by any edge process. -/
lemma integral_processes {v : Γ → ℂ} {ξ : Field → ProbabilityMeasure (Measure ℂ)} (hξ : ∀ K, IsEdgeProcess K (ξ K))
    {k : ℕ} (r : Fin k → Γ) {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : (Fin k → ℝ) →ᵇ ℝ) :
    ∫ x, F (fun i => ∫ y, f i y ∂(x (r i))) ∂(Measure.pi fun r => (ξ (kind (v r)) : Measure (Measure ℂ))) =
      ∫ x, F (fun i => ∫ y, f i y ∂points (x (r i))) ∂(edgeProduct v) := by
  have m : Measurable fun (x : Measure ℂ) i => ∫ y, f i y ∂x := measurable_integrals fun i => (tf i).smooth.continuous
  have m' : Measurable fun (x : Configuration) i => ∫ y, f i y ∂points x := m.comp measurable_points
  let G : (Γ → Fin k → ℝ) → ℝ := fun y => F fun i => y (r i) i
  have cG : Continuous G := F.continuous.comp (by fun_prop)
  have law (r : Γ) : (ξ (kind (v r)) : Measure (Measure ℂ)).map (fun x i => ∫ y, f i y ∂x) =
      (edgeLaw (MicroLaw.Closing.symmetry (v r)) : Measure Configuration).map fun x i => ∫ y, f i y ∂points x := by
    rw [(hξ _).law tf, kind_noise]
  have p1 (r : Γ) : IsProbabilityMeasure ((ξ (kind (v r)) : Measure (Measure ℂ)).map fun x i => ∫ y, f i y ∂x) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have p2 (r : Γ) : IsProbabilityMeasure ((edgeLaw (MicroLaw.Closing.symmetry (v r)) : Measure Configuration).map
      fun x i => ∫ y, f i y ∂points x) := (Measure.isProbabilityMeasure_map_iff m'.aemeasurable).2 inferInstance
  have a : ∫ x, F (fun i => ∫ y, f i y ∂(x (r i))) ∂(Measure.pi fun r => (ξ (kind (v r)) : Measure (Measure ℂ))) =
      ∫ y, G y ∂(Measure.pi fun r => (ξ (kind (v r)) : Measure (Measure ℂ)).map fun x i => ∫ y, f i y ∂x) := by
    rw [← Measure.pi_map_pi fun r => m.aemeasurable]
    exact (integral_map (Measurable.aemeasurable (measurable_pi_iff.2 fun r => m.comp (measurable_pi_apply r)))
      cG.aestronglyMeasurable).symm
  have b : ∫ x, F (fun i => ∫ y, f i y ∂points (x (r i))) ∂(edgeProduct v) =
      ∫ y, G y ∂(Measure.pi fun r => (edgeLaw (MicroLaw.Closing.symmetry (v r)) : Measure Configuration).map
        fun x i => ∫ y, f i y ∂points x) := by
    rw [← Measure.pi_map_pi fun r => m'.aemeasurable]
    exact (integral_map (Measurable.aemeasurable (measurable_pi_iff.2 fun r => m'.comp (measurable_pi_apply r)))
      cG.aestronglyMeasurable).symm
  rw [a, b]
  simp only [law]

variable {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

/-- **Eigenvalues near all points of the circle, for the graph and its giant component.** -/
theorem all_directions (hd : 1 < d) {ξ : Field → ProbabilityMeasure (Measure ℂ)}
    (hξ : ∀ K, IsEdgeProcess K (ξ K)) (hz : Shifts v z) (unit : ∀ r n, ‖z r n‖ = 1)
    {k : ℕ} (r : Fin k → Γ) (own sub : Fin k → Bool) {f : Fin k → ℂ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) (F : ((ℝ × ℝ) × (Fin k → ℝ)) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun i =>
        if sub i then linearStatistic (block (scaled d A) (giant A)) √(n / edgeConst d) (z (r i) n)
          (centre d (own i) A (z (r i) n)) (f i)
        else linearStatistic (scaled d A) √(n / edgeConst d) (z (r i) n) (centre d (own i) A (z (r i) n)) (f i))
          ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, fun i =>
          ∫ y, f i (y + if own i then 0 else (g.1 / (2 * √(edgeConst d)) : ℝ)) ∂(x (r i)))
        ∂(Measure.pi fun r => (ξ (kind (v r)) : Measure (Measure ℂ))) ∂gaussianPair d)) := by
  classical
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have tf (i : Fin k) : Test (f i) := ⟨(hf i).1, (hf i).2⟩
  have h := moving_centers_limit hd' hz.unit hz.distinct (fun n r => z r n) (fun n r => unit r n) hz.tendsto
    (fun r h n => hz.real r h n) r f tf own
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto F
  simp only [ProbabilityMeasure.coe_mk] at t
  rw [integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at t
  -- the limit
  have e : ∫ x, F (x.1, fun i => ∫ y, f i (y + (if own i then 0 else x.1.1 / (2 * √((d : ℝ) / (d - 1))) : ℝ))
        ∂points (x.2 (r i))) ∂(gaussPair (1 / ((d : ℝ) - 1)) (1 / √(d : ℝ))).prod (edgeProduct v) =
      ∫ g, ∫ x, F (g, fun i => ∫ y, f i (y + if own i then 0 else (g.1 / (2 * √(edgeConst d)) : ℝ)) ∂(x (r i)))
        ∂(Measure.pi fun r => (ξ (kind (v r)) : Measure (Measure ℂ))) ∂gaussianPair d := by
    rw [gaussianPair_eq hd]
    refine Eq.trans (integral_prod _ (Integrable.of_bound (F.continuous.measurable.comp_aemeasurable
      h.aemeasurable_limit).aestronglyMeasurable ‖F‖ (.of_forall fun x => F.norm_coe_le_norm _))) ?_
    refine integral_congr_ae (.of_forall fun g => ?_)
    refine Eq.trans ?_ (integral_processes hξ r (fun i => test_shift (hf i)
      ((if own i then 0 else g.1 / (2 * √(edgeConst d)) : ℝ) : ℂ)) (F.compContinuous ⟨fun y => (g, y), by fun_prop⟩)).symm
    refine integral_congr_ae (.of_forall fun x => congrArg F (Prod.ext rfl (funext fun i => ?_)))
    refine integral_congr_ae (.of_forall fun y => congrArg (f i) (congrArg (y + ·) ?_))
    cases own i <;> simp [edgeConst]
  rw [e] at t
  have t' : Tendsto (fun n : ℕ => ∫ A, F (fluctuations d A, fun i =>
      statistic (f i) (centerPoints d (z (r i) n) (own i) A)) ∂graphLaw d n) atTop _ := t.congr fun n => by
    rw [integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable]
    simp only [fluctuations_eq]; rfl
  refine integral_agree F t' ?_
  have all : IsCompact (⋃ i, tsupport (f i)) := isCompact_iUnion fun i => (hf i).2
  obtain ⟨R, hR⟩ := all.isBounded.exists_norm_le
  filter_upwards [Giant.giant_windows hd' R] with ⟨n, A⟩ eq
  refine Prod.ext rfl (funext fun i => ?_)
  have hi (y) (hy : y ∈ tsupport (f i)) := hR y (mem_iUnion.2 ⟨i, hy⟩)
  dsimp only
  split_ifs
  · rw [statistic_giant]
    exact (statistic_disk hi _).symm.trans ((congrArg (statistic (f i)) (eq _ (unit (r i) n) (own i))).trans
      (statistic_disk hi _))
  · exact statistic_graph ..

end SparseEdge.EigenvalueLimits
