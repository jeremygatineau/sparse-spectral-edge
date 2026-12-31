module

public import SparseEdge.Bulk.AreaBranch

@[expose] public section


/-! # Area formula with finite fibers almost everywhere -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SparseEdge.Bulk

private theorem sum_branches {f : ℂ → ℂ} {s : Set ℂ} {t : ℕ → Set ℂ}
    (ht : (⋃ n, t n) = s) (hd : Pairwise (Function.onFun Disjoint t))
    (hi : ∀ n, InjOn f (t n)) {a : ℂ} {r : Finset ℂ}
    (hr : ∀ z, z ∈ r ↔ z ∈ s ∧ f z = a)
    {w : ℂ → ℝ≥0∞} {g : ℕ → ℝ≥0∞}
    (hg : ∀ n, ∀ z ∈ t n, f z = a → g n = w z)
    (hz : ∀ n, a ∉ f '' t n → g n = 0) :
    ∑ z ∈ r, w z = ∑' n, g n := by
  have sub (n) : t n ⊆ s := ht ▸ subset_iUnion t n
  have eq (n) : g n = ∑ z ∈ r, (t n).indicator w z := by
    by_cases h : a ∈ f '' t n
    · obtain ⟨z, hzn, rfl⟩ := h
      rw [Finset.sum_eq_single_of_mem z ((hr z).mpr ⟨sub n hzn, rfl⟩),
        indicator_of_mem hzn, hg n z hzn rfl]
      intro y hy ne
      exact indicator_of_notMem (fun hny => ne (hi n hny hzn ((hr y).mp hy).2)) _
    rw [hz n h, Finset.sum_eq_zero]
    intro z hzr
    exact indicator_of_notMem (fun hzn => h ⟨z, hzn, ((hr z).mp hzr).2⟩) _
  simp_rw [eq]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun z hzr => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.mp (ht.symm ▸ ((hr z).mp hzr).1 : z ∈ ⋃ n, t n)
  rw [tsum_eq_single n, indicator_of_mem hn]
  exact fun m ne => indicator_of_notMem (fun hm => disjoint_left.mp (hd ne) hm hn) _

/-- Integrate over a multiset enumerating the regular fiber without repetition
almost everywhere. The domain and target may have different exceptional sets. -/
theorem lintegral_fibers {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hfull : ∀ᵐ z : ℂ, z ∈ s)
    (hd : ∀ z ∈ s, HasStrictDerivAt f (deriv f z) z ∧ deriv f z ≠ 0)
    {r : ℂ → Multiset ℂ}
    (hr : ∀ᵐ a : ℂ, (r a).Nodup ∧ ∀ z, z ∈ r a ↔ z ∈ s ∧ f z = a)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ((r a).map (fun z => F (a, z))).sum) =
      ∫⁻ z, ENNReal.ofReal (‖deriv f z‖^2) * F (f z, z) := by
  obtain ⟨t, ht, dis, hm, hi⟩ := regular_partition hs hd
  have sub (n) : t n ⊆ s := ht ▸ subset_iUnion t n
  choose g mg val zero integral using fun n =>
    area_branch (hm n) (fun z hz => (hd z (sub n hz)).1.hasDerivAt) (hi n) hF
  trans ∫⁻ a, ∑' n, g n a
  · refine lintegral_congr_ae ?_
    filter_upwards [hr] with a ha
    let R : Finset ℂ := ⟨r a, ha.1⟩
    change (R.val.map (fun z => F (a, z))).sum = ∑' n, g n a
    rw [← Finset.sum_eq_multiset_sum]
    exact sum_branches ht dis hi (a := a) (r := R) ha.2
      (fun n z hz e => by subst a; exact val n z hz) (fun n => zero n a)
  rw [lintegral_tsum (fun n => (mg n).aemeasurable)]
  simp_rw [integral]
  rw [← lintegral_iUnion hm dis, ht, Measure.restrict_eq_self_of_ae_mem hfull]

end SparseEdge.Bulk
