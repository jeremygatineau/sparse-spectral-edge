module

public import SparseEdge.Bulk.EdgeMixMean

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare EdgeCanonical EdgeIndependent EdgeMarks
open scoped EdgePositive

variable {Γ I J : Type*} [Fintype Γ] [Fintype I] [Fintype J]

def extend (d : ℝ) (r : I → Γ) (f : I → TestFn) (S : I → ℝ) (center : I → Bool)
    (x : Base J × (Γ → Lists)) : Data J I :=
  (x.1,(output d r f S center (x.1.1,x.2)).2)

omit [Fintype Γ] [Fintype I] [Fintype J] in
lemma measurable_extend (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (center : I → Bool) : Measurable (extend (J := J) d r f S center) :=
  measurable_fst.prodMk (((measurable_output d r cf S center).comp
    (measurable_fst.fst.prodMk measurable_snd)).snd)

set_option maxHeartbeats 800000 in
theorem average_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Y : ∀ n, Ω n → Base J} {X : Ω' → Base J} (mY : ∀ n, Measurable (Y n)) (mX : Measurable X)
    (h : TendstoInDistribution Y atTop X P Q) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (D : Disks) (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (sf : ∀ i, HasCompactSupport (f i)) (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i))
    (center : I → Bool) (F : Data J I →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ y, avg d r f center F (m n) (Y n y) ∂P n) atTop
      (𝓝 (∫ x, F (extend d r f S center (X x.1,x.2)) ∂Q.prod (copies Γ D))) := by
  have : IsProbabilityMeasure (Q.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  have law : TendstoInDistribution Y atTop id P (Q.map X) := by
    refine ⟨h.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    have e : (⟨(Q.map X).map id, by infer_instance⟩ : ProbabilityMeasure (Base J)) =
        ⟨Q.map X,inferInstance⟩ := Subtype.ext Measure.map_id
    rw [e]
    exact h.tendsto
  let φ := fun n => avg d r f center F (m n)
  have meas (n) : Measurable (φ n) := measurable_avg d r cf center F _
  have b (n y) : |φ n y| ≤ ‖F‖ := avg_bound d r center F f _ y
  have merge := law_merge (φ := φ) (ψ := φ) law (fun n => (meas n).comp (mY n)) meas mY b b
    (fun _ _ hp => .of_forall fun _ _ _ => by simpa using hp.le)
    (fun R _ he => by
      obtain ⟨δ,hδ,t⟩ := avg_equi d r cf sf center F hF R he
      exact ⟨δ,hδ,hm.eventually t⟩)
  have mx := F.continuous.measurable.comp ((measurable_extend d r cf S center).comp
    ((mX.comp measurable_fst).prodMk measurable_snd))
  have t : Tendsto (fun n => ∫ x, φ n (X x) ∂Q) atTop
      (𝓝 (∫ x, F (extend d r f S center (X x.1,x.2)) ∂Q.prod (copies Γ D))) := by
    rw [integral_prod (fun x : Ω' × (Γ → Lists) => F (extend d r f S center (X x.1,x.2))) (.of_bound mx.aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => ((meas n).comp mX).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => b n (X x)) (.of_forall fun x => ?_)
    have a := (fixed d r cf sf center _ (freeze_lip F hF (X x).2) (X x).1).comp hm
    rw [conditional D d r cf sf S out center _ (freeze_lip F hF (X x).2)] at a
    exact a
  have a := merge.add t
  rw [zero_add] at a
  refine a.congr fun n => ?_
  rw [integral_map mX.aemeasurable (meas n).aestronglyMeasurable,sub_add_cancel]

end SparseEdge.Bulk.EdgeMixed
