module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import SparseEdge.Limit.EdgeWindowSeparation
public import SparseEdge.Assembly.Edge
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section


/-! # Separation of occurrences and exclusion of a boundary annulus -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → Multiset ℂ}
  {Q : Measure Configuration} [IsProbabilityMeasure Q]

abbrev TestLimit (X : ∀ n, Ω n → Multiset ℂ) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Configuration) [IsProbabilityMeasure Q] :=
  EdgeWindow.TestLimit X P Q points

/-- The exceptional probability bound holds even for outer measure. -/
theorem separation (h : TestLimit X P Q) (simple : ∀ᵐ x ∂Q, ∀ z, points x {z} ≤ 1)
    {R : ℝ} (hr : 0 < R) (clear : ∀ᵐ x ∂Q, points x (sphere 0 R) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, (P n).real {ω | ¬ SeparatedAt R δ (X n ω)} ≤ ε :=
  EdgeWindow.separation h points_finite simple hr clear he

/-- A single positive margin works for both separation and the boundary gap. -/
theorem separation_probability (h : TestLimit X P Q) (simple : ∀ᵐ x ∂Q, ∀ z, points x {z} ≤ 1)
    {R : ℝ} (hr : 0 < R) (clear : ∀ᵐ x ∂Q, points x (sphere 0 R) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, 1-ε ≤ (P n).real {ω | SeparatedAt R δ (X n ω)} := by
  obtain ⟨δ,hδ,t⟩ := separation h simple hr clear he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [t] with n hn
  let S := {ω | SeparatedAt R δ (X n ω)}
  have u := measureReal_union_le (μ := P n) S Sᶜ
  rw [union_compl_self, probReal_univ] at u
  exact sub_le_iff_le_add.2 (u.trans (add_le_add le_rfl hn))

/-- Outside countably many radii the circle almost surely contains no point. -/
theorem exists_clear_radius (Q : Measure Configuration) [IsProbabilityMeasure Q] (L : ℝ) :
    ∃ R > L, ∀ᵐ x ∂Q, points x (sphere 0 R) = 0 := by
  let g (n j : ℕ) (x : Configuration) := ‖((x n).2 j : ℂ)‖
  have mg (n j) : Measurable (g n j) := by unfold g; fun_prop
  have c : (⋃ n, ⋃ j, {t | 0 < Q {x | g n j x = t}}).Countable := countable_iUnion fun n => countable_iUnion fun j =>
    Measure.countable_meas_level_set_pos (μ := Q) (mg n j)
  obtain ⟨R,hR,lo,_⟩ := (c.dense_compl ℝ).exists_between (lt_add_one L)
  refine ⟨R,lo,?_⟩
  have h (n j) : ∀ᵐ x ∂Q, g n j x ≠ R := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact nonpos_iff_eq_zero.1 (not_lt.1 fun t => hR (mem_iUnion₂.2 ⟨n,j,t⟩))
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (h n)] with x hx
  rw [points_apply x isClosed_sphere.measurableSet, tsum_eq_zero_iff]
  exact fun n => Finset.sum_eq_zero fun j _ =>
    indicator_of_notMem (fun e => hx n j (mem_sphere_zero_iff_norm.1 e)) _

end SparseEdge.Limit
