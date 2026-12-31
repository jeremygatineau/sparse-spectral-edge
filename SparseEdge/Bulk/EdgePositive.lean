module

public import SparseEdge.Bulk.EdgePositiveTail

@[expose] public section


/-! # Strict positivity of limiting diagonal overlaps in a matched disk

`FiniteLaw` uses only the Bourgade–Dubach conditional marginal law, proved in
`Bulk/BourgadeDubach.lean`, and the identification of window events under that disintegration.
No independence between the different diagonal overlaps is assumed.
-/

open MeasureTheory Real Filter Topology
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

abbrev ListSpace := Σ k : ℕ, (Fin k → ℂ) × (Fin k → Fin k → ℂ)
scoped instance : MeasurableSpace ListSpace := borel _
scoped instance : BorelSpace ListSpace := ⟨rfl⟩

def below (δ : ℝ) : Set ListSpace := {x | ∃ i, (x.2.2 i i).re < δ}

lemma below_open (δ : ℝ) : IsOpen (below δ) := by
  apply isOpen_sigma_iff.mpr
  intro k
  change IsOpen {x : (Fin k → ℂ) × (Fin k → Fin k → ℂ) | ∃ i, (x.2 i i).re < δ}
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_lt (by fun_prop) continuous_const

/-- Disintegration restricted to the relabelling-invariant lower-tail events.
The center is √m in the unscaled ensemble and the mark divisor is √m. -/
def FiniteLaw (m : ℕ) (M : ℝ) (μ : ProbabilityMeasure ListSpace) : Prop :=
  ∃ P : (Fin m → ℂ) → ProbabilityMeasure (Fin m → ℝ),
    (∀ᵐ z ∂ensemble m, BourgadeDubach z (P z)) ∧
    ∀ δ : ℝ, 0 < δ → (μ : Measure ListSpace).real (below δ) =
      risk P ((Real.sqrt m : ℝ) : ℂ) M δ

lemma window_bound {m : ℕ} (hm : 0 < m) {M δ t : ℝ} (hM : 0 < M)
    (hd : 0 < δ) (ht : 0 < t) {μ : ProbabilityMeasure ListSpace} (h : FiniteLaw m M μ) :
    (μ : Measure ListSpace) (below δ) ≤ ENNReal.ofReal
      (cost / t^2 + (2*M)^2 * (δ * exp (1+(deficit M+t)))) := by
  obtain ⟨P,bd,e⟩ := h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ListSpace) (below δ)),← measureReal_def,e δ hd]
  exact ENNReal.ofReal_le_ofReal (tail hm _ (by simp [Complex.norm_real,Real.norm_eq_abs,
    Real.sq_sqrt]) hM hd.le ht bd)

theorem positive {M : ℝ} (hM : 0 < M) {m : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure ListSpace} {ν : ProbabilityMeasure ListSpace}
    (hm : ∀ᶠ n in atTop, 0 < m n) (hf : ∀ᶠ n in atTop, FiniteLaw (m n) M (μ n))
    (h : Tendsto μ atTop (𝓝 ν)) :
    ∀ᵐ x ∂(ν : Measure ListSpace), ∀ i, 0 < (x.2.2 i i).re := by
  let A := {x : ListSpace | ¬ ∀ i, 0 < (x.2.2 i i).re}
  have b (t : ℝ) (ht : 0 < t) (δ : ℝ) (hd : 0 < δ) :
      (ν : Measure ListSpace) A ≤ ENNReal.ofReal
        (cost / t^2 + (2*M)^2 * (δ * exp (1+(deficit M+t)))) := by
    have sub : A ⊆ below δ := by
      intro x hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact ⟨i,(le_of_not_gt hi).trans_lt hd⟩
    refine (measure_mono sub).trans
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (below_open δ)).trans
        (liminf_le_of_le (by isBoundedDefault) ?_))
    intro c hc
    obtain ⟨n,hn,hf',hc'⟩ := (hm.and (hf.and hc)).exists
    exact hc'.trans (window_bound hn hM hd ht hf')
  have u (t : ℝ) (ht : 0 < t) : (ν : Measure ListSpace) A ≤ ENNReal.ofReal (cost/t^2) := by
    have l := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := cost/t^2)).add
      (((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (exp (1+(deficit M+t)))).const_mul ((2*M)^2)))
    simp only [zero_mul,mul_zero,add_zero] at l
    exact ge_of_tendsto l ((eventually_mem_nhdsWithin).mono (fun δ hd => b t ht δ hd))
  have l := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := cost)).div_atTop
    (tendsto_pow_atTop two_ne_zero))
  rw [ENNReal.ofReal_zero] at l
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp (ge_of_tendsto l ((eventually_gt_atTop 0).mono u)))

/-- The conditional law on the complete matrix may have arbitrary dependence.
The readout may use any order and retains precisely the diagonal values in
the disk, divided by √m. -/
theorem finiteLaw_of_matrix {m : ℕ} (hm : 0 < m) (M : ℝ)
    (K : (Fin m → ℂ) → ProbabilityMeasure (Fin m → Fin m → ℂ))
    (readout : (Fin m → ℂ) → (Fin m → Fin m → ℂ) → ListSpace)
    (mr : ∀ z, Measurable (readout z))
    (keep : ∀ z H, Set.range (fun i => ((readout z H).2.2 i i).re) =
      {v | ∃ i, ‖z i - (Real.sqrt m : ℂ)‖ ≤ M ∧ (H i i).re / √m = v})
    (bd : ∀ᵐ z ∂ensemble m, ∀ i,
      (K z : Measure (Fin m → Fin m → ℂ)).map (fun H => (H i i).re) =
        (gaussVec (Fin m)).map (product z i))
    (mk : Measurable fun z => (K z : Measure (Fin m → Fin m → ℂ)).map (readout z))
    {μ : ProbabilityMeasure ListSpace}
    (law : (μ : Measure ListSpace) = (ensemble m).bind
      (fun z => (K z : Measure (Fin m → Fin m → ℂ)).map (readout z))) :
    FiniteLaw m M μ := by
  let D (H : Fin m → Fin m → ℂ) i := (H i i).re
  have md : Measurable D := by unfold D; fun_prop
  refine ⟨fun z => (K z).map D,?_,?_⟩
  · filter_upwards [bd] with z hz i
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_pi_apply i) md]
    exact hz i
  intro δ _
  have ms := (below_open δ).measurableSet
  rw [measureReal_def,law,Measure.bind_apply ms mk.aemeasurable,← integral_toReal (f := fun z => ((K z : Measure (Fin m → Fin m → ℂ)).map (readout z)) (below δ))
    (((Measure.measurable_coe ms).comp mk).aemeasurable) (.of_forall fun z => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with z
  have sm : MeasurableSet (small z (Real.sqrt m : ℂ) M δ) := by
    unfold small
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro i
    by_cases hi : ‖z i - (Real.sqrt m : ℂ)‖ ≤ M
    · simp only [hi,true_and]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    simp [hi]
  simp only [measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply (mr z) ms,
    Measure.map_apply md sm]
  have hs : 0 < Real.sqrt m := by positivity
  have eq : readout z ⁻¹' below δ = D ⁻¹' small z (Real.sqrt m : ℂ) M δ := by
    ext H
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj,e⟩ := (keep z H).subset (Set.mem_range_self i)
      exact ⟨j,hj,(div_lt_iff₀ hs).mp (e.trans_lt hi)⟩
    · rintro ⟨j,hj,h⟩
      obtain ⟨i,e⟩ := (keep z H).symm.subset (show (H j j).re / √m ∈ _ from ⟨j,hj,rfl⟩)
      exact ⟨i,e.trans_lt ((div_lt_iff₀ hs).mpr h)⟩
  rw [eq]

end SparseEdge.Bulk.EdgePositive
