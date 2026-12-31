module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section


/-! # Countable injective patches and complex substitution -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SparseEdge.Bulk
open TopologicalSpace

/-- Split a regular set into Borel pieces of injectivity. -/
theorem regular_partition {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ z ∈ s, HasStrictDerivAt f (deriv f z) z ∧ deriv f z ≠ 0) :
    ∃ t : ℕ → Set ℂ, (⋃ n, t n) = s ∧ Pairwise (Function.onFun Disjoint t) ∧
      (∀ n, MeasurableSet (t n)) ∧ ∀ n, InjOn f (t n) := by
  let B := {u ∈ countableBasis ℂ | InjOn f u}
  have hc : B.Countable := (countable_countableBasis ℂ).mono (fun _ h => h.1)
  obtain ⟨u, hu⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have prop (n : ℕ) : MeasurableSet (u n) ∧ InjOn f (u n) := by
    have hn : u n ∈ insert ∅ B := hu.symm ▸ mem_range_self n
    rcases hn with h | h
    · rw [h]
      exact ⟨MeasurableSet.empty, injOn_empty _⟩
    exact ⟨(isOpen_of_mem_countableBasis h.1).measurableSet, h.2⟩
  let v := fun n => s ∩ u n
  refine ⟨disjointed v, ?_, disjoint_disjointed v,
    MeasurableSet.disjointed (fun n => hs.inter (prop n).1),
    fun n => (prop n).2.mono ((disjointed_subset v n).trans inter_subset_right)⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro z hz
  obtain ⟨d, ne⟩ := hd z hz
  obtain ⟨w, hw, zw, inv⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp
    (d.eventually_left_inverse ne)
  have hw' : w ∈ insert ∅ B := Or.inr ⟨hw, fun x hx y hy h =>
    (inv hx).symm.trans ((congrArg _ h).trans (inv hy))⟩
  rw [hu] at hw'
  obtain ⟨n, rfl⟩ := hw'
  exact mem_iUnion.mpr ⟨n, hz, zw⟩

/-- A single sheet contributes a measurable weight supported on its image. -/
theorem area_branch {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ z ∈ s, HasDerivAt f (deriv f z) z) (hi : InjOn f s)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ (∀ z ∈ s, g (f z) = F (f z, z)) ∧
      (∀ a ∉ f '' s, g a = 0) ∧
      (∫⁻ a, g a) = ∫⁻ z in s, ENNReal.ofReal (‖deriv f z‖^2) * F (f z, z) := by
  let D := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hD : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z := fun z hz =>
    ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have he := measurableEmbedding_of_fderivWithin hs hD hi
  have hm : MeasurableSet (f '' s) := by
    rw [← range_domRestrict]
    exact he.measurableSet_range
  obtain ⟨w, hw, eq⟩ := he.exists_measurable_extend
    (hF.comp (he.measurable.prodMk measurable_subtype_coe)) (fun _ => inferInstance)
  have val (z) (hz : z ∈ s) : w (f z) = F (f z, z) := congrFun eq ⟨z, hz⟩
  refine ⟨(f '' s).indicator w, hw.indicator hm, fun z hz => ?_,
    fun a ha => indicator_of_notMem ha _, ?_⟩
  · rw [indicator_of_mem (mem_image_of_mem f hz), val z hz]
  rw [lintegral_indicator hm, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hi]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [val z hz]
  simp [D, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

end SparseEdge.Bulk
