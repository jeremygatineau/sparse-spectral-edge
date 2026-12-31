module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import SparseEdge.Tools.Mean

@[expose] public section


/-! # Convergence in probability as convergence along a filter

Let `Ω i` be probability spaces with measures `P i`. The filter `inProbability P l` on the disjoint
union of the `Ω i` consists of the sets whose complement has vanishing probability along `l`. A
family of random variables `f i : Ω i → E` converges in probability to `y` iff the one function `f`
on the disjoint union tends to `y` along this filter. So sums, products, bounds, continuous
functions and statements about "all large i" are handled by the filter library.

* `tendsto_of_mean` is Markov's inequality.
* `null_of_law`: if `X i` converges to `X'` in law and the continuous function `φ` vanishes on `X'`,
  then `φ (X i) → 0` in probability.
* `mean_sub_law` is the mapping theorem in the form used for the entrance law. Let `X i` converge to
  `X'` in law. If `f i` is close in probability to `h (o i, X i)` as long as `X i` stays in a
  compact set, then the mean of `f i` is close to the mean of `h (o i, X')`. The parameters `o i`
  need not converge, they only stay in a compact set. -/
open MeasureTheory Filter Topology Set
namespace SparseEdge

section filter
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The sets of samples whose complement has vanishing probability. -/
def inProbability (P : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (P i)] (l : Filter ι) :
    Filter (Σ i, Ω i) where
  sets := {A | Tendsto (fun i => (P i).real {w | (⟨i, w⟩ : Σ i, Ω i) ∉ A}) l (𝓝 0)}
  univ_sets := by simp [tendsto_const_nhds]
  sets_of_superset h s := squeeze_zero (fun _ => measureReal_nonneg)
    (fun i => measureReal_mono (show {w : Ω i | _ ∉ _} ⊆ {w | _ ∉ _} from fun _ hw hx => hw (s hx))) h
  inter_sets {A B} h k := squeeze_zero (fun _ => measureReal_nonneg) (fun i =>
    (measureReal_mono (show _ ⊆ {w : Ω i | ⟨i, w⟩ ∉ A} ∪ {w | ⟨i, w⟩ ∉ B} from
      fun w hw => not_and_or.mp hw)).trans
      (measureReal_union_le _ _)) (by simpa using h.add k)

variable {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}

lemma eventually_inProbability {p : (Σ i, Ω i) → Prop} :
    (∀ᶠ x in inProbability P l, p x) ↔ Tendsto (fun i => (P i).real {w | ¬p ⟨i, w⟩}) l (𝓝 0) := Iff.rfl

/-- What holds for all large i holds with high probability. -/
lemma tendsto_index : Tendsto (Sigma.fst : (Σ i, Ω i) → ι) (inProbability P l) l := fun s hs => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with i hi
  simp [show i ∈ s from hi]

variable [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]

/-- Markov's inequality. -/
lemma tendsto_of_mean {f : (Σ i, Ω i) → ℝ} (f0 : ∀ x, 0 ≤ f x)
    (h : Tendsto (fun i => ∫ w, f ⟨i, w⟩ ∂P i) l (𝓝 0)) : Tendsto f (inProbability P l) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun x => ha.trans_le (f0 x), fun a ha => ?_⟩
  refine eventually_inProbability.2
    (squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) (by simpa using h.div_const a))
  rw [le_div_iff₀' ha]
  simpa using mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => f0 ⟨i, w⟩) .of_finite a

end filter

/-! ### Convergence in law -/

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {X : ∀ i, Ω i → E} {X' : Ω' → E}

/-- A sequence which converges in law stays in a compact set, up to a small probability. -/
lemma tight_of_law (hX : TendstoInDistribution X atTop X' P P') {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ ∀ i, (P i).real {w | X i w ∉ K} ≤ ε := by
  have c := isTightMeasureSet_of_isCompact_closure
    (hX.tendsto.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
  obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 c (.ofReal ε) (by simpa)
  refine ⟨K, hK, fun i => ENNReal.toReal_le_of_le_ofReal hε.le ?_⟩
  have := h _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rwa [ProbabilityMeasure.coe_mk,
    Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable i) hK.measurableSet.compl] at this

variable {Θ : Type*} [MetricSpace Θ] [SecondCountableTopology Θ] {C : Set Θ} {o : ℕ → Θ}
  {h : Θ × E → ℝ} {B : ℝ}

omit [CompleteSpace E] in
/-- Weak convergence, uniformly for a parameter in a compact set. -/
lemma law_param (hX : TendstoInDistribution X atTop X' P P') (hC : IsCompact C) (ho : ∀ i, o i ∈ C)
    (hh : Continuous h) (hB : ∀ y, |h y| ≤ B) :
    Tendsto (fun i => ∫ w, h (o i, X i w) ∂P i-∫ w, h (o i, X' w) ∂P') atTop (𝓝 0) := by
  borelize Θ
  let H := BoundedContinuousFunction.ofNormedAddCommGroup h hh B hB
  have lim {g : Ultrafilter ℕ} {ν : ℕ → ProbabilityMeasure E} {ν' : ProbabilityMeasure E} {θ : Θ}
      (hθ : Tendsto o g (𝓝 θ)) (hν : Tendsto ν g (𝓝 ν')) :
      Tendsto (fun i => ∫ y, h (o i, y) ∂(ν i : Measure E)) g (𝓝 (∫ y, h (θ, y) ∂(ν' : Measure E))) := by
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      ((ProbabilityMeasure.continuous_prod.tendsto (diracProba θ, ν')).comp
        (((continuous_diracProba.tendsto θ).comp hθ).prodMk_nhds hν)) H
    have e (θ) (ν : ProbabilityMeasure E) :
        ∫ y, H y ∂((diracProba θ).prod ν : Measure (Θ × E)) = ∫ y, h (θ, y) ∂(ν : Measure E) := by
      rw [ProbabilityMeasure.toMeasure_prod, diracProba, ProbabilityMeasure.coe_mk, Measure.dirac_prod]
      exact integral_map_of_stronglyMeasurable measurable_prodMk_left hh.stronglyMeasurable
    simpa only [Function.comp_def, e] using this
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  obtain ⟨θ, -, hθ⟩ := hC.ultrafilter_le_nhds (g.map o) (le_principal_iff.2 (univ_mem' ho : o ⁻¹' C ∈ g))
  have := (lim hθ (hX.tendsto.mono_left hg)).sub
    (lim hθ (tendsto_const_nhds (x := ⟨P'.map X', inferInstance⟩)))
  have m (θ) : AEStronglyMeasurable (fun y => h (θ, y)) (P'.map X') := by fun_prop
  have m' (i) : AEStronglyMeasurable (fun y => h (o i, y)) ((P i).map (X i)) := by fun_prop
  simpa only [ProbabilityMeasure.coe_mk, integral_map (hX.forall_aemeasurable _) (m' _),
    integral_map hX.aemeasurable_limit (m _), sub_self] using this

variable [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]

omit [CompleteSpace E] in
/-- A continuous function which vanishes on the limit tends to zero in probability. -/
lemma null_of_law (hX : TendstoInDistribution X atTop X' P P') {φ : E → ℝ} (hφ : Continuous φ)
    (h0 : ∀ w, φ (X' w) = 0) :
    Tendsto (fun x : Σ i, Ω i => φ (X x.1 x.2)) (inProbability P atTop) (𝓝 0) := by
  have h := law_param (Θ := Unit) (h := fun y => min 1 |φ y.2|) (o := fun _ => ()) (B := 1) hX
    isCompact_univ (by simp) (by fun_prop) fun y => by
      rw [abs_of_nonneg (by positivity)]; exact min_le_left _ _
  simp only [h0, abs_zero, min_eq_right zero_le_one, integral_zero, sub_zero] at h
  have t := tendsto_of_mean (P := P) (f := fun x => min 1 |φ (X x.1 x.2)|) (fun x => by positivity) h
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (t.congr' ?_)
  filter_upwards [t.eventually_lt_const one_pos] with x hx
  exact min_eq_right ((min_lt_iff.1 hx).resolve_left (lt_irrefl _)).le

/-- A bounded function has small mean if it is small in probability as long as `X` stays in a
compact set. -/
lemma mean_small {f : (Σ i, Ω i) → ℝ} (hX : TendstoInDistribution X atTop X' P P') (hf : ∀ x, |f x| ≤ B)
    (h : ∀ K, IsCompact K → Tendsto f (inProbability P atTop ⊓ 𝓟 {x | X x.1 x.2 ∈ K}) (𝓝 0)) :
    Tendsto (fun i => ∫ w, f ⟨i, w⟩ ∂P i) atTop (𝓝 0) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hf ⟨0, (P 0).nonempty_of_neZero.some⟩)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, t⟩ := tight_of_law hX (show 0 < ε/(4*(B+1)) by positivity)
  have b := eventually_inProbability.1
    (eventually_inf_principal.1 (Metric.tendsto_nhds.1 (h K hK) (ε/4) (by positivity)))
  filter_upwards [Metric.tendsto_nhds.1 b (ε/(4*(B+1))) (by positivity)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg] at hi
  rw [dist_zero_right]
  let F (A : Set (Ω i)) : Ω i → ℝ := A.indicator 1
  have m (A : Set (Ω i)) : ∫ w, F A w ∂P i = (P i).real A := integral_indicator_one A.toFinite.measurableSet
  have p (w) : ‖f ⟨i, w⟩‖ ≤ ε/4+B*F {w | X i w ∉ K} w+B*F {w | ¬(X i w ∈ K → dist (f ⟨i, w⟩) 0 < ε/4)} w := by
    have := hf ⟨i, w⟩
    rw [← Real.norm_eq_abs] at this
    by_cases a : X i w ∈ K <;> by_cases b : ‖f ⟨i, w⟩‖ < ε/4 <;>
      simp only [F, indicator, mem_ofPred_eq, dist_zero_right, a, b, Pi.one_apply, not_true, not_false_iff,
        ite_true, ite_false, true_imp_iff, false_imp_iff] <;> linarith
  refine (FiniteMean.norm_le p).trans_lt ?_
  mean_simp
  rw [m, m]
  calc _ ≤ ε/4+B*(ε/(4*(B+1)))+B*(ε/(4*(B+1))) := by gcongr; exact t i
    _ < ε := by field_simp; nlinarith

/-- The mapping theorem: `f i` is close to `h (o i, X i)`, so its mean is close to the mean of `h (o
i, X')`. -/
theorem mean_sub_law {f : (Σ i, Ω i) → ℝ} (hX : TendstoInDistribution X atTop X' P P') (hC : IsCompact C)
    (ho : ∀ i, o i ∈ C) (hh : Continuous h) (hB : ∀ y, |h y| ≤ B) (hf : ∀ x, |f x| ≤ B)
    (s : ∀ K, IsCompact K → Tendsto (fun x => f x-h (o x.1, X x.1 x.2))
      (inProbability P atTop ⊓ 𝓟 {x | X x.1 x.2 ∈ K}) (𝓝 0)) :
    Tendsto (fun i => ∫ w, f ⟨i, w⟩ ∂P i-∫ w, h (o i, X' w) ∂P') atTop (𝓝 0) := by
  have := (mean_small hX (B := 2*B) (fun x => by
    linarith [abs_sub (f x) (h (o x.1, X x.1 x.2)), hf x, hB (o x.1, X x.1 x.2)]) s).add
      (law_param hX hC ho hh hB)
  mean_simp at this
  simpa using this

end SparseEdge
