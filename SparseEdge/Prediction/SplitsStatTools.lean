module

public import SparseEdge.Prediction.WindowsCountable
public import SparseEdge.Eigen.Basic
public import Mathlib.MeasureTheory.Measure.TightNormed

@[expose] public section


/-! # Tightness and convergence of countable families

General facts. A sequence of laws on a countable product is tight if its coordinates are (`tight_countable`). A
countable family of real variables converges in law if the means of Lipschitz functions of finitely many members converge
(`family_limit`). Limits along all sequences are continuous (`diagonal_tendsto`).
Convergence in law passes to products (`limit_pi`), and so does independence to limits (`limit_indep`) and to products
(`indep_pi`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Eigen

/-- If f_k(n) → g(n) for k → ∞ and f_{s(n)}(n) → z for all s(n) → ∞, then g(n) → z. -/
lemma diagonal_tendsto {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z] {f : ℕ → ℕ → Z} {g : ℕ → Z}
    {z : Z} (h₁ : ∀ n, Tendsto (fun k => f k n) atTop (𝓝 (g n)))
    (h₂ : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → Tendsto (fun n => f (s n) n) atTop (𝓝 z)) : Tendsto g atTop (𝓝 z) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have near (n : ℕ) := ((Metric.tendsto_nhds.1 (h₁ n) (1/((n:ℝ)+1)) (by positivity)).and (eventually_ge_atTop n)).exists
  choose s close large using near
  exact (h₂ s (tendsto_atTop_mono large tendsto_id)).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (close n).le) tendsto_one_div_add_atTop_nhds_zero_nat)

private lemma tight_line {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] (h : BoundedInLaw ν fun _ x => x) :
    IsTightMeasureSet (Set.range ν) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt (ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_)
  rcases eq_or_ne ε ∞ with rfl | top
  · exact ⟨0, fun _ _ => le_top⟩
  obtain ⟨C, hC⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' top)
  refine ⟨C, fun r hr => limsup_le_of_le (by isBoundedDefault) (hC.mono fun n hn => ?_)⟩
  refine (measure_mono (t := {x : ℝ | C < |x|}) fun x hx => lt_of_le_of_lt hr hx).trans ?_
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) top).1 hn

/-- A sequence of laws on a countable product with tight coordinates is tight. -/
lemma tight_countable {J : Type*} [Countable J] {μ : ℕ → Measure (J → ℝ)} [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ j, BoundedInLaw μ fun _ y => y j) : IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨δ, δ0, sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' J
  have line (j : J) : IsTightMeasureSet (Set.range fun n => (μ n).map fun y => y j) := by
    have prob (n) : IsProbabilityMeasure ((μ n).map fun y => y j) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).2 inferInstance
    refine tight_line fun ε hε => (h j ε hε).imp fun C hC => hC.mono fun n hn => ?_
    exact (map_measureReal_apply (measurable_pi_apply j)
      (measurableSet_lt measurable_const continuous_abs.measurable)).trans_le hn
  have line (j : J) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (line j) (δ j) (δ0 j)
  choose K cK small using line
  refine ⟨Set.univ.pi K, isCompact_univ_pi cK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have e : (Set.univ.pi K)ᶜ ⊆ ⋃ j, (fun y : J → ℝ => y j) ⁻¹' (K j)ᶜ := fun y hy => by simpa [Set.mem_pi] using hy
  refine (measure_mono e).trans ((measure_iUnion_le _).trans ((tsum_le_tsum fun j => ?_).trans sum.le))
  rw [← Measure.map_apply (measurable_pi_apply j) (cK j).isClosed.measurableSet.compl]
  exact small j _ ⟨n, rfl⟩

/-- A countable family converges in law if the means of Lipschitz functions of finitely many members do. -/
lemma family_limit {J : Type} [Countable J] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → J → ℝ} {Y : Ω' → J → ℝ} (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (h : ∀ (I : Type) [Fintype I] (w : I → J) (F : (I → ℝ) →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L F →
      Tendsto (fun n => ∫ x, F (fun i => X n x (w i)) ∂P n) atTop (𝓝 (∫ y, F (fun i => Y y (w i)) ∂Q))) :
    TendstoInDistribution X atTop Y P Q := by
  exact (countable_limit (E := Unit) (X := fun n x => ((), X n x)) (Y := fun y => ((), Y y))
    (fun n => measurable_const.prodMk (mX n)) (measurable_const.prodMk mY) fun I _ w =>
      (limit_of_lipschitz (fun n => Measurable.of_eval fun i => (measurable_pi_apply (w i)).comp (mX n))
        (Measurable.of_eval fun i => (measurable_pi_apply (w i)).comp mY) (h I w)).continuous_comp
        (g := fun y => ((), y)) (by fun_prop)).continuous_comp continuous_snd

/-- The coordinates of a convergent sequence are tight. -/
lemma bounded_of_law {J : Type*} [Fintype J] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → J → ℝ} {Y : Ω' → J → ℝ} (h : TendstoInDistribution X atTop Y P Q) (j : J) :
    BoundedInLaw P fun n x => X n x j := by
  intro ε hε
  obtain ⟨K, cK, small⟩ := tight_of_law h hε
  obtain ⟨C, hC⟩ := cK.isBounded.exists_norm_le
  refine ⟨C, .of_forall fun n => (measureReal_mono ?_).trans (small n)⟩
  intro x hx mem
  exact hx.not_ge ((norm_le_pi_norm (X n x) j).trans (hC _ mem))

/-- If the means of Lipschitz functions have the same limits and one family converges in law, then so does the other. -/
lemma limit_of_agree {J : Type*} [Fintype J] {Ω O : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (O n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {R : ∀ n, Measure (O n)} [∀ n, IsProbabilityMeasure (R n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ∀ n, Ω n → J → ℝ}
    {Z : ∀ n, O n → J → ℝ} {Y : Ω' → J → ℝ} (mX : ∀ n, Measurable (X n))
    (h : TendstoInDistribution Z atTop Y R Q) (same : ∀ (F : (J → ℝ) →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L F →
      Tendsto (fun n => ∫ x, F (X n x) ∂P n-∫ x, F (Z n x) ∂R n) atTop (𝓝 0)) : TendstoInDistribution X atTop Y P Q := by
  have mY := h.aemeasurable_limit
  refine (limit_of_lipschitz mX mY.measurable_mk fun F L hF => ?_).congr (fun _ => .rfl) mY.ae_eq_mk.symm
  have a := (same F L hF).add ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    mY.measurable_mk.aemeasurable).1 (h.congr (fun _ => .rfl) mY.ae_eq_mk) F)
  rw [zero_add] at a
  exact a.congr fun n => sub_add_cancel _ _

/-! ### Products and independence -/

/-- Independent families converge jointly if each one converges. -/
lemma limit_pi {Γ : Type*} [Fintype Γ] {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] {Ω : Γ → ℕ → Type*}
    [∀ r n, MeasurableSpace (Ω r n)] {P : ∀ r n, Measure (Ω r n)} [∀ r n, IsProbabilityMeasure (P r n)]
    {μ : Γ → ProbabilityMeasure E} {X : ∀ r n, Ω r n → E} (mX : ∀ r n, Measurable (X r n))
    (h : ∀ r, TendstoInDistribution (X r) atTop id (P r) (μ r : Measure E)) :
    TendstoInDistribution (fun n (g : ∀ r, Ω r n) r => X r n (g r)) atTop id (fun n => Measure.pi fun r => P r n)
      (Measure.pi fun r => (μ r : Measure E)) := by
  have m (n) : Measurable fun (g : ∀ r, Ω r n) r => X r n (g r) :=
    Measurable.of_eval fun r => (mX r n).comp (measurable_pi_apply r)
  refine ⟨fun n => (m n).aemeasurable, aemeasurable_id, ?_⟩
  have t := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun r => (h r).tendsto)
  have e (n) := Measure.pi_map_pi (μ := fun r => P r n) (f := fun r => X r n) fun r => (mX r n).aemeasurable
  have e' : ProbabilityMeasure.pi (fun r => (⟨(μ r : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E)) =
      ⟨(Measure.pi fun r => (μ r : Measure E)).map id, inferInstance⟩ := Subtype.ext (by simp [ProbabilityMeasure.pi])
  rw [← e']
  exact t.congr fun n => Subtype.ext (e n).symm

/-- Independence passes to limits in law. -/
lemma limit_indep {E A B : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace A]
    [SecondCountableTopology A] [TopologicalSpace.PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [SecondCountableTopology B] [TopologicalSpace.PseudoMetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure E} [IsProbabilityMeasure μ] {X : ∀ n, Ω n → E} (h : TendstoInDistribution X atTop id P μ)
    {f : E → A} {g : E → B} (cf : Continuous f) (cg : Continuous g)
    (ind : ∀ n, IndepFun (fun x => f (X n x)) (fun x => g (X n x)) (P n)) : IndepFun f g μ := by
  have a := (h.continuous_comp cf).tendsto
  have b := (h.continuous_comp cg).tendsto
  have c := (h.continuous_comp (cf.prodMk cg)).tendsto
  have p := (ProbabilityMeasure.continuous_prod.tendsto _).comp (a.prodMk_nhds b)
  have e := tendsto_nhds_unique (p.congr fun n => ?_) c
  · refine (indepFun_iff_map_prod_eq_prod_map_map cf.measurable.aemeasurable cg.measurable.aemeasurable).2 ?_
    exact (congrArg (fun ν : ProbabilityMeasure (A × B) => (ν : Measure (A × B))) e).symm
  · refine Subtype.ext ?_
    exact ((indepFun_iff_map_prod_eq_prod_map_map ((h.continuous_comp cf).forall_aemeasurable n)
      ((h.continuous_comp cg).forall_aemeasurable n)).1 (ind n)).symm

/-- Two groups of variables are independent if they are independent in each factor of a product. -/
lemma indep_pi {Γ : Type*} [Fintype Γ] {E A B : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Γ → Measure E} [∀ r, IsProbabilityMeasure (μ r)] {f : Γ → E → A} {g : Γ → E → B} (mf : ∀ r, Measurable (f r))
    (mg : ∀ r, Measurable (g r)) (h : ∀ r, IndepFun (f r) (g r) (μ r)) :
    IndepFun (fun (y : Γ → E) r => f r (y r)) (fun (y : Γ → E) r => g r (y r)) (Measure.pi μ) := by
  have pf r : IsProbabilityMeasure ((μ r).map (f r)) := (Measure.isProbabilityMeasure_map_iff (mf r).aemeasurable).2 inferInstance
  have pg r : IsProbabilityMeasure ((μ r).map (g r)) := (Measure.isProbabilityMeasure_map_iff (mg r).aemeasurable).2 inferInstance
  have mF : Measurable fun (y : Γ → E) r => f r (y r) := Measurable.of_eval fun r => (mf r).comp (measurable_pi_apply r)
  have mG : Measurable fun (y : Γ → E) r => g r (y r) := Measurable.of_eval fun r => (mg r).comp (measurable_pi_apply r)
  refine (indepFun_iff_map_prod_eq_prod_map_map mF.aemeasurable mG.aemeasurable).2 ?_
  have e := (measurePreserving_arrowProdEquivProdArrow A B Γ (fun r => (μ r).map (f r)) fun r => (μ r).map (g r)).map_eq
  have pp r : IsProbabilityMeasure ((μ r).map fun x => (f r x, g r x)) :=
    (Measure.isProbabilityMeasure_map_iff ((mf r).prodMk (mg r)).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi fun r => (mf r).aemeasurable, Measure.pi_map_pi fun r => (mg r).aemeasurable, ← e]
  simp_rw [← fun r => (indepFun_iff_map_prod_eq_prod_map_map (mf r).aemeasurable (mg r).aemeasurable).1 (h r)]
  have m : Measurable fun (y : Γ → E) r => (f r (y r), g r (y r)) :=
    Measurable.of_eval fun r => ((mf r).prodMk (mg r)).comp (measurable_pi_apply r)
  rw [← Measure.pi_map_pi fun r => ((mf r).prodMk (mg r)).aemeasurable]
  exact (Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow A B Γ).measurable m).symm

end SparseEdge.Prediction
