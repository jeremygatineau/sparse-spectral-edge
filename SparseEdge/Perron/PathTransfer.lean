module

public import SparseEdge.Walks.Limit

@[expose] public section


/-! # Transfer on countable products

On a Polish additive group a perturbation small in probability does not
change the weak limit. The topology need not come from a norm. We also
record the L¹ statement for each bounded continuous test. -/
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron.PathTransfer
open Walks

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ∀ i, Ω i → E} {μ : ProbabilityMeasure E}

def distLaw (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨(P n).map (X n), inferInstance⟩

omit [PolishSpace E] in
lemma weak_iff :
    Tendsto (distLaw P X) atTop (𝓝 μ) ↔ ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ w, f (X n w) ∂P n) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [distLaw, ProbabilityMeasure.coe_mk, integral_map Measurable.of_discrete.aemeasurable
    (BoundedContinuousFunction.continuous _).aestronglyMeasurable]

omit [PolishSpace E] in
lemma push {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (h : Tendsto (distLaw P X) atTop (𝓝 μ)) {g : E → F} (cg : Continuous g) :
    Tendsto (distLaw P (fun n w => g (X n w))) atTop (𝓝 (μ.map g)) :=
  (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h cg).congr fun _ =>
    Subtype.ext (Measure.map_map cg.measurable .of_discrete)

lemma small {F : Type*} [TopologicalSpace F] {Z : (Σ n, Ω n) → F} {z : F}
    (hx : Tendsto (distLaw P X) atTop (𝓝 μ)) (hz : Tendsto Z (inProbability P atTop) (𝓝 z))
    {g : F × E → ℝ} (cg : Continuous g) (zero : ∀ x, g (z,x) = 0) :
    Tendsto (fun w : Σ n, Ω n => g (Z w, X w.1 w.2)) (inProbability P atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε he => eventually_inProbability.2 ?_
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, fun η hη => ?_⟩
  obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (tight_of_tendsto hx) (ENNReal.ofReal (η/2)) (by positivity)
  have op : IsOpen {x | dist (g x) 0 < ε} := isOpen_lt (cg.dist continuous_const) continuous_const
  obtain ⟨u,v,hu,_,zu,kv,uv⟩ := generalized_tube_lemma (isCompact_singleton (x := z)) hK op
    (by rintro ⟨a,b⟩ ⟨ha,_⟩; change a = z at ha; subst a; simpa [zero])
  have t := eventually_inProbability.1 (hz.eventually (hu.mem_nhds (zu (Set.mem_singleton z))))
  filter_upwards [t.eventually_lt_const (half_pos hη)] with n hn
  have b := h _ ⟨n,rfl⟩
  change (P n).map (X n) Kᶜ ≤ _ at b
  rw [Measure.map_apply .of_discrete hK.measurableSet.compl] at b
  refine lt_of_le_of_lt (measureReal_mono (μ := P n)
    (s₂ := {w | Z ⟨n,w⟩ ∉ u} ∪ (X n ⁻¹' Kᶜ)) ?_) ((measureReal_union_le _ _).trans_lt ?_)
  · intro w hw
    by_contra bad
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_preimage, Set.mem_compl_iff, not_not] at bad
    exact hw (uv ⟨bad.1,kv bad.2⟩)
  · exact (add_lt_add_of_lt_of_le hn (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le b)).trans_eq (add_halves η)

variable [AddCommGroup E] [IsTopologicalAddGroup E]

lemma transfer (hx : Tendsto (distLaw P X) atTop (𝓝 μ))
    (h : Tendsto (fun w : Σ n, Ω n => X w.1 w.2 - Y w.1 w.2) (inProbability P atTop) (𝓝 0)) :
    Tendsto (distLaw P Y) atTop (𝓝 μ) := by
  refine weak_iff.2 fun f => ?_
  have a := small hx h (g := fun p => f (p.2-p.1)-f p.2) (by fun_prop) (by simp)
  simp only [sub_sub_cancel] at a
  have b := mean_of_probability (B := ‖f‖+‖f‖) (fun w =>
    (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) a
  simp only [FiniteMean.sub] at b
  simpa only [sub_add_cancel, zero_add] using b.add (weak_iff.1 hx f)

end SparseEdge.Perron.PathTransfer
