module

public import SparseEdge.Bulk.JointCylinder
public import SparseEdge.Limit.ReadTests

@[expose] public section


/-! # Countable families, products and restrictions

Three general facts. Convergence in law of all finite subfamilies of a countable family of real variables, jointly with
one more variable, gives the convergence of the whole family (`countable_limit`). A set of laws on a finite product is
tight if its marginals are (`tight_pi`). A test which can be read on one family of pencils can be read on any larger
family which has this family as a marginal (`readable_pull`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Limit Eigen

section countable
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {E : Type*} [TopologicalSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  {J : Type} [Countable J]

/-- **Finite subfamilies determine convergence in law** of a countable family of real variables. -/
theorem countable_limit {X : ∀ n, Ω n → E × (J → ℝ)} {Y : Ω' → E × (J → ℝ)} (mX : ∀ n, Measurable (X n))
    (mY : Measurable Y) (fin : ∀ (I : Type) [Fintype I] (w : I → J), TendstoInDistribution
      (fun n x => ((X n x).1, fun i => (X n x).2 (w i))) atTop (fun y => ((Y y).1, fun i => (Y y).2 (w i))) P Q) :
    TendstoInDistribution X atTop Y P Q :=
  Bulk.JointEdge.Disk.cylinder (T := id) mX mY Prod.fst continuous_fst Prod.snd continuous_snd fin
    (.of_forall fun _ => tendsto_comap)

omit [SecondCountableTopology E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
  [TopologicalSpace E] in
/-- Convergence in law follows from the convergence of the means of bounded Lipschitz functions. -/
lemma limit_of_lipschitz {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : ∀ n, Ω n → E} {Y : Ω' → E} (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (h : ∀ (F : E →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L F →
      Tendsto (fun n => ∫ x, F (X n x) ∂P n) atTop (𝓝 (∫ y, F (Y y) ∂Q))) : TendstoInDistribution X atTop Y P Q := by
  refine ⟨fun n => (mX n).aemeasurable, mY.aemeasurable, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map mY.aemeasurable hL.continuous.aestronglyMeasurable]
  exact (h ⟨⟨f, hL.continuous⟩, C, hC⟩ L hL).congr fun n =>
    (integral_map (mX n).aemeasurable hL.continuous.aestronglyMeasurable).symm

end countable

/-- Laws on a finite product with tight marginals are tight. -/
lemma tight_pi {ι E : Type*} [Fintype ι] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set (Measure (ι → E))} (h : ∀ i, IsTightMeasureSet ((fun μ => μ.map fun x => x i) '' S)) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε he => ?_
  have pos : 0 < ε/(Fintype.card ι+1) := ENNReal.div_pos he.ne' (by finiteness)
  choose K hK b using fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h i) _ pos
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun μ hμ => ?_⟩
  have e : (univ.pi K)ᶜ ⊆ ⋃ i, (fun x : ι → E => x i) ⁻¹' (K i)ᶜ := fun x hx => by
    simpa [Set.mem_pi] using hx
  refine (measure_mono e).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => (Measure.map_apply (measurable_pi_apply i)
    (hK i).isClosed.measurableSet.compl).symm.trans_le (b i _ ⟨μ, hμ, rfl⟩)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_left (le_add_of_nonneg_right zero_le_one) _).trans ?_
  exact ENNReal.mul_div_le

section pull
variable {Γ Γ₁ J J₁ : Type*} {Ω Ω' O O' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  [∀ n, MeasurableSpace (O n)] [∀ n, MeasurableSpace (O' n)] {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  {R : ∀ n, Measure (O n)} {R' : ∀ n, Measure (O' n)} [∀ n, IsProbabilityMeasure (R n)]
  [∀ n, IsProbabilityMeasure (R' n)]

private lemma preimage_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure ν] {f : A → B} (h : MeasurePreserving f μ ν) (s : Set B) : μ.real (f ⁻¹' s) ≤ ν.real s :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_map_apply h.measurable.aemeasurable s).trans_eq (by rw [h.map_eq]))

/-- **A test of a marginal family can be read.** The map j restricts a record, and the probes of the restricted record
are probes of the whole record. -/
theorem readable_pull {U : ∀ n, O n → Record Γ₁ J₁} {V : ∀ n, O' n → Record Γ₁ J₁} {f : Record Γ₁ J₁ → ℝ}
    (h : Readable R R' U V f) (j : Record Γ J → Record Γ₁ J₁) (tr : Probe Γ₁ J₁ → Probe Γ J)
    (htr : ∀ p x, (tr p).read x = p.read (j x)) {a : ∀ n, Ω n → O n} {b : ∀ n, Ω' n → O' n}
    (ha : ∀ n, MeasurePreserving (a n) (P n) (R n)) (hb : ∀ n, MeasurePreserving (b n) (P' n) (R' n))
    {U' : ∀ n, Ω n → Record Γ J} {V' : ∀ n, Ω' n → Record Γ J} (hU : ∀ n ω, U n (a n ω) = j (U' n ω))
    (hV : ∀ n ω, V n (b n ω) = j (V' n ω)) : Readable P P' U' V' (f ∘ j) := by
  intro ε he
  obtain ⟨p, s, r, small⟩ := h ε he
  refine ⟨tr ∘ p, j ⁻¹' s, fun x y hx hy t => r (j ∘ x) (j ∘ y) hx hy ?_, small.mono fun n hn => ?_⟩
  · simpa only [Function.comp_apply, htr] using t
  · refine ⟨le_trans (le_of_eq ?_) ((preimage_le (ha n) {x | U n x ∉ s}).trans hn.1),
      le_trans (le_of_eq ?_) ((preimage_le (hb n) {x | V n x ∉ s}).trans hn.2)⟩ <;>
    · congr 1; ext ω; simp [hU, hV]

/-- Convergence in probability passes to a larger space. -/
lemma probability_pull [∀ n, IsProbabilityMeasure (P n)] {a : ∀ n, Ω n → O n}
    (ha : ∀ n, MeasurePreserving (a n) (P n) (R n)) {f : (Σ n, O n) → ℝ}
    (h : Tendsto f (inProbability R atTop) (𝓝 0)) :
    Tendsto (fun x : Σ n, Ω n => f ⟨x.1, a x.1 x.2⟩) (inProbability P atTop) (𝓝 0) := by
  refine h.comp fun s hs => ?_
  refine eventually_inProbability.2 (squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (eventually_inProbability.1 hs))
  exact preimage_le (ha n) {x | ¬ (⟨n, x⟩ : Σ n, O n) ∈ s}

end pull
end SparseEdge.Prediction
