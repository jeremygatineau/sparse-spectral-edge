module

public import SparseEdge.Eigen.Velocity

@[expose] public section


/-! # Attach a conditional Gaussian draw to a random covariance matrix -/
open Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace SparseEdge.Eigen.Velocity
open MicroLaw
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [TopologicalSpace.PseudoMetrizableSpace E]

abbrev sample (G : Matrix I I ℂ) := draw (circular (root G))

omit [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] in
lemma marked_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E × Matrix I I ℂ} (mx : AEMeasurable X P) :
    (marked (⟨P.map X,(Measure.isProbabilityMeasure_map_iff mx).mpr inferInstance⟩ :
      ProbabilityMeasure (E × Matrix I I ℂ)) : Measure _) =
      (P.prod (std (I × Bool))).map (fun p => (X p.1,sample (X p.1).2 p.2)) := by
  have h := Measure.map_prod_map_of_aemeasurable P (std (I × Bool)) mx aemeasurable_id
  rw [Measure.map_id] at h
  change ((P.map X).prod (std (I × Bool))).map attach = _
  rw [h,AEMeasurable.map_map_of_aemeasurable continuous_attach.measurable.aemeasurable
    (mx.prodMap aemeasurable_id)]
  rfl

/-- In the approximating experiments the perturbation space may change with
the size. Equality of conditional laws is needed only eventually. -/
theorem mixed_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → E × Matrix I I ℂ} {Y : Ω' → E × Matrix I I ℂ}
    (h : TendstoInDistribution X atTop Y P Q)
    {U : ℕ → Type*} [∀ n, MeasurableSpace (U n)] (ν : ∀ n, Measure (U n))
    [∀ n, IsProbabilityMeasure (ν n)] (V : ∀ n, Ω n → U n → I → ℂ)
    (mx : ∀ n, Measurable (X n)) (mv : ∀ n, Measurable (Function.uncurry (V n)))
    (same : ∀ᶠ n in atTop, ∀ x, (ν n).map (V n x) = (std _).map (sample (X n x).2)) :
    TendstoInDistribution (fun n p => (X n p.1,V n p.1 p.2)) atTop
      (fun p => (Y p.1,sample (Y p.1).2 p.2))
      (fun n => (P n).prod (ν n)) (Q.prod (std (I × Bool))) := by
  have t := marked_limit h.tendsto
  have m (n) : Measurable (fun p : Ω n × U n => (X n p.1,V n p.1 p.2)) :=
    ((mx n).comp measurable_fst).prodMk (mv n)
  have l : AEMeasurable (fun p : Ω' × (I × Bool → ℝ) => (Y p.1,sample (Y p.1).2 p.2))
      (Q.prod (std _)) :=
    continuous_attach.measurable.comp_aemeasurable (h.aemeasurable_limit.prodMap aemeasurable_id)
  refine ⟨fun n => (m n).aemeasurable,l,?_⟩
  have e : marked (⟨Q.map Y,(Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure (E × Matrix I I ℂ)) =
      ⟨(Q.prod (std (I × Bool))).map (fun p => (Y p.1,sample (Y p.1).2 p.2)),
        (Measure.isProbabilityMeasure_map_iff l).mpr inferInstance⟩ :=
    Subtype.ext (marked_map h.aemeasurable_limit)
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [same] with n hn
  apply Subtype.ext
  refine (marked_map (h.forall_aemeasurable n)).trans ?_
  change _ = ((P n).prod (ν n)).map (fun p => (X n p.1,V n p.1 p.2))
  have a : Measurable (fun p : Ω n × (I × Bool → ℝ) => (X n p.1,sample (X n p.1).2 p.2)) :=
    continuous_attach.measurable.comp ((mx n).prodMap measurable_id)
  ext s hs
  rw [Measure.map_apply a hs,Measure.map_apply (m n) hs,Measure.prod_apply (a hs),Measure.prod_apply (m n hs)]
  refine lintegral_congr fun x => ?_
  have b : Measurable (V n x) := (mv n).comp (measurable_const.prodMk measurable_id)
  have e := congrArg (fun μ : Measure (I → ℂ) => μ ((fun v => (X n x,v)) ⁻¹' s)) (hn x)
  simp only [Measure.map_apply b (measurable_prodMk_left hs),
    Measure.map_apply (continuous_draw _).measurable (measurable_prodMk_left hs)] at e
  exact e.symm

end SparseEdge.Eigen.Velocity
