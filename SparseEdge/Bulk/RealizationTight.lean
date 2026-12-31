module

public import SparseEdge.Bulk.Basic

@[expose] public section


/-! # Local count tightness from Laplace convergence -/

noncomputable section
open MeasureTheory Filter Topology Set
namespace SparseEdge.Bulk
open Eigen Assembly Limit

private lemma tail_small {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℕ} (mX : Measurable X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, μ.real {ω | C < X ω} ≤ ε := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun C => {ω | C < X ω})
    (fun _ => (measurableSet_lt measurable_const mX).nullMeasurableSet)
    (fun _ _ hij _ hx => lt_of_le_of_lt hij hx) ⟨0, measure_ne_top _ _⟩
  have empty : (⋂ C, {ω | C < X ω}) = ∅ :=
    eq_empty_of_forall_notMem fun ω hω => lt_irrefl (X ω) (mem_iInter.mp hω (X ω))
  rw [empty, measure_empty] at h
  exact (h.eventually_le_const (ENNReal.ofReal_pos.mpr hε)).mono fun _ hC =>
    ENNReal.toReal_le_of_le_ofReal hε.le hC

private lemma laplace_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (mX : Measurable X) (nn : ∀ ω, 0 ≤ X ω) :
    (1 - Real.exp (-1)) * μ.real {ω | 1 ≤ X ω} ≤ 1 - ∫ ω, Real.exp (-X ω) ∂μ := by
  have b (ω) : Real.exp (-X ω) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn ω))
  have i : Integrable (fun ω => Real.exp (-X ω)) μ :=
    Integrable.of_bound mX.neg.exp.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact b ω)
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => 1 - Real.exp (-X ω))
    (.of_forall fun ω => sub_nonneg.mpr (b ω)) ((integrable_const _).sub i) (1 - Real.exp (-1))
  rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul] at h
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hω)) 1)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) h

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Z : ∀ n, Ω n → Multiset ℂ} {L : (ℂ → ℝ) → ℝ}

/-- Tight counts on any bounded Borel set, including the finitely many early laws. -/
theorem count_tight_of_laplace
    (mZ : ∀ n f, Test f → Measurable fun ω => statistic f (Z n ω))
    (lim : ∀ f, Test f → (∀ z, 0 ≤ f z) →
      Tendsto (fun n => ∫ ω, laplace f (Z n ω) ∂μ n) atTop (𝓝 (L f)))
    (zero : ∀ f, Test f → (∀ z, 0 ≤ f z) →
      Tendsto (fun t : ℝ => L (fun z => t * f z)) (𝓝[>] 0) (𝓝 1))
    {S : Set ℂ} (mS : MeasurableSet S) (hS : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n, (μ n).real {ω | C < number S (Z n ω)} ≤ ε := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau R
  have a : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨t, ht, small⟩ := (eventually_mem_nhdsWithin.and ((zero χ tχ χ0).eventually_const_lt
    (sub_lt_self 1 (mul_pos a hε)))).exists
  have ht : 0 < t := ht
  let f := fun z => t * χ z
  have tf : Test f := ⟨contDiff_const.mul tχ.smooth, tχ.compact.mul_left⟩
  have f0 (z) : 0 ≤ f z := mul_nonneg ht.le (χ0 z)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((lim f tf f0).eventually_const_lt small)
  obtain ⟨C, early, large⟩ := (((eventually_all_finset (Finset.range N)).mpr fun n _ =>
    tail_small (μ n) (measurable_number (mZ n) mS) hε).and (eventually_ge_atTop ⌈1/t⌉₊)).exists
  refine ⟨C, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact early n (Finset.mem_range.mpr hn)
  have nn (ω) : 0 ≤ statistic f (Z n ω) := by
    simpa [statistic] using statistic_le (f := fun _ => 0) f0 (Z n ω)
  refine le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
    ((laplace_tail (μ n) (mZ n f tf) nn).trans (sub_le_comm.mp (hN n hn).le)) a)
  intro ω hω
  have c : 1 / t ≤ (number S (Z n ω) : ℝ) :=
    Nat.ceil_le.mp (large.trans (le_of_lt hω))
  have d := (div_le_iff₀' ht).mp c
  rw [number_eq] at d
  change 1 ≤ statistic f (Z n ω)
  unfold f statistic
  rw [Multiset.sum_map_mul_left]
  refine d.trans (mul_le_mul_of_nonneg_left (statistic_le (fun z => ?_) _) ht.le)
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, χ1 z (mem_closedBall_zero_iff.mp (hR hz)), Pi.one_apply]
  · rw [indicator_of_notMem hz]; exact χ0 z

end SparseEdge.Bulk
