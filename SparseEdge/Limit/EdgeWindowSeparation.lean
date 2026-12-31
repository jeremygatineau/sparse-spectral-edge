module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import SparseEdge.Limit.Process
public import SparseEdge.Assembly.Edge
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section


/-! # Separation for limits given by random measures on arbitrary probability spaces -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace SparseEdge.Limit

/-- Removing one occurrence before looking for the second detects repeated values. -/
def SeparatedAt (R δ : ℝ) (Z : Multiset ℂ) : Prop :=
  (∀ z ∈ Z, ‖z‖ ≤ R → ∀ w ∈ Z.erase z, δ ≤ dist w z) ∧
    ∀ z ∈ Z, δ ≤ |‖z‖-R|

namespace EdgeWindow
open Eigen Assembly

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → Multiset ℂ}
  {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {E : Ξ → Measure ℂ} [IsProbabilityMeasure Q]

def TestLimit (X : ∀ n, Ω n → Multiset ℂ) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Ξ) (E : Ξ → Measure ℂ) [IsProbabilityMeasure Q] : Prop :=
  ∀ {k : ℕ} (f : Fin k → ℂ → ℝ), (∀ i, Test (f i)) →
    TendstoInDistribution (fun n ω i => statistic (f i) (X n ω)) atTop
      (fun x i => ∫ z, f i z ∂E x) P Q

private lemma net {K : Set ℂ} (hc : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, ∃ a : Fin k → ℂ, (∀ i, a i ∈ K) ∧ ∀ z ∈ K, ∃ i, dist z (a i) < r := by
  obtain ⟨s,hs,fs,c⟩ := hc.finite_cover_balls hr
  let := fs.fintype
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (e i).val, fun i => hs (e i).property, fun z hz => ?_⟩
  obtain ⟨w,hw,h⟩ := mem_iUnion₂.1 (c hz)
  exact ⟨e.symm ⟨w,hw⟩, by simpa using (show dist z w < r from h)⟩

private lemma local_bound (h : TestLimit X P Q E) (finite : ∀ x, IsLocallyFiniteMeasure (E x)) {K : Set ℂ} (hc : IsCompact K)
    {b : ℝ} (hb : 0 < b) (small : ∀ᵐ x ∂Q, ∀ a ∈ K, E x {a} < ENNReal.ofReal b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, (P n).real {ω | ¬ ∀ a ∈ K, ∃ f : ℂ → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∀ z, dist z a < δ → f z = 1) ∧ statistic f (X n ω) < b} ≤ ε := by
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have rp (m) : 0 < r m := by unfold r; positivity
  choose k a ha cover using fun m => net hc (rp m)
  let f (m) (i : Fin (k m)) : ContDiffBump (a m i) :=
    ⟨2*r m, 3*r m, by linarith [rp m], by linarith [rp m]⟩
  have tf (m i) : Test (f m i) := ⟨(f m i).contDiff, (f m i).hasCompactSupport⟩
  let F (m) := {v : Fin (k m) → ℝ | ¬ ∀ i, v i < b}
  have cl (m) : IsClosed (F m) := by
    refine IsOpen.isClosed_compl (s := {v : Fin (k m) → ℝ | ∀ i, v i < b}) ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  let Y (m) (x : Ξ) (i : Fin (k m)) := ∫ z, f m i z ∂E x
  have my (m) : AEMeasurable (Y m) Q := (h (fun i => (f m i : ℂ → ℝ)) (tf m)).aemeasurable_limit
  let B (m) := (my m).mk (Y m) ⁻¹' F m
  have t := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := Q) MeasurableSet.empty (fun m => (my m).measurable_mk (cl m).measurableSet)
  have lim : Tendsto (fun m => Q (B m)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := Q)]
    apply t
    filter_upwards [small, ae_all_iff.2 fun m => (my m).ae_eq_mk] with x hx ex
    have := finite x
    choose U sub op low using fun y : K => ({y.val} : Set ℂ).exists_isOpen_lt_of_lt _ (hx _ y.property)
    obtain ⟨d,hd,hd'⟩ := lebesgue_number_lemma_of_metric hc op
      (fun y hy => mem_iUnion.2 ⟨⟨y,hy⟩, sub _ (mem_singleton y)⟩)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (show 0 < d/3 by positivity)] with m hm
    simp only [mem_preimage, ← ex m]
    refine iff_of_false (fun bad => bad fun i => ?_) (notMem_empty _)
    obtain ⟨y,hy⟩ := hd' _ (ha m i)
    apply (ENNReal.ofReal_lt_ofReal_iff hb).1
    refine lt_of_le_of_lt (integral_le_measure (μ := E x) (f := f m i)
      (fun _ _ => (f m i).le_one) ?_) (low y)
    intro z hz
    apply le_of_eq
    apply (f m i).zero_of_le_dist
    change 3*r m ≤ _
    change r m < d/3 at hm
    exact le_trans (by linarith : 3*r m ≤ d) (not_lt.1 fun hz' => hz (hy hz'))
  obtain ⟨m,hm⟩ := (lim.eventually_lt_const (ENNReal.ofReal_pos.2 he)).exists
  have law := h (fun i => (f m i : ℂ → ℝ)) (tf m)
  have l := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law.tendsto (cl m)
  simp only [ProbabilityMeasure.coe_mk] at l
  rw [Measure.map_apply_of_aemeasurable law.aemeasurable_limit (cl m).measurableSet] at l
  have eq : Q (Y m ⁻¹' F m) = Q (B m) := measure_congr ((my m).ae_eq_mk.preimage _)
  rw [← eq] at hm
  refine ⟨r m,rp m,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (l.trans_lt hm)] with n hn
  rw [Measure.map_apply_of_aemeasurable (law.forall_aemeasurable n) (cl m).measurableSet] at hn
  refine ENNReal.toReal_le_of_le_ofReal he.le ((measure_mono ?_).trans hn.le)
  intro ω bad good
  apply bad
  intro y hy
  obtain ⟨i,hi⟩ := cover m y hy
  refine ⟨f m i, fun _ => (f m i).nonneg, fun z hz => (f m i).one_of_mem_closedBall ?_, good i⟩
  exact (dist_triangle z y (a m i)).trans (by change _ ≤ 2*r m; linarith)

/-- The exceptional probability bound holds even for outer measure. -/
theorem separation (h : TestLimit X P Q E) (finite : ∀ x, IsLocallyFiniteMeasure (E x)) (simple : ∀ᵐ x ∂Q, ∀ z, E x {z} ≤ 1)
    {R : ℝ} (hr : 0 < R) (clear : ∀ᵐ x ∂Q, E x (sphere 0 R) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, (P n).real {ω | ¬ SeparatedAt R δ (X n ω)} ≤ ε := by
  obtain ⟨a,ha,A⟩ := local_bound h finite (isCompact_closedBall (0:ℂ) R) (by norm_num : (0:ℝ) < 2)
    (simple.mono fun x hx z _ => (hx z).trans_lt (by norm_num)) (half_pos he)
  obtain ⟨b,hb,B⟩ := local_bound h finite (isCompact_sphere (0:ℂ) R) one_pos
    (clear.mono fun x hx z hz => by
      have t := measure_mono (μ := E x) (singleton_subset_iff.2 hz)
      rw [hx] at t
      exact t.trans_lt (by simp)) (half_pos he)
  refine ⟨min a (min b R), by positivity, ?_⟩
  filter_upwards [A,B] with n hn kn
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn kn).trans_eq (add_halves ε)))
  intro ω bad
  by_contra miss
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at miss
  apply bad
  constructor
  · intro z hz hR w hw
    obtain ⟨f,pos,one,lt⟩ := miss.1 z (mem_closedBall_zero_iff.2 hR)
    by_contra! near
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hw
    have e := Multiset.cons_erase hz
    rw [statistic, ← e, hs, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, one z (by simpa using ha), one w (near.trans_le (min_le_left _ _))] at lt
    have nn : 0 ≤ (s.map f).sum := Multiset.sum_nonneg (by simpa using fun x (_ : x ∈ s) => pos x)
    linarith
  · intro z hz
    by_contra! near
    have hR := near.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h0 : 0 < ‖z‖ := by linarith [(abs_lt.1 hR).1]
    let y := (R/‖z‖) • z
    have hy : y ∈ sphere (0:ℂ) R := by
      unfold y
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ h0.ne']
    obtain ⟨f,pos,one,lt⟩ := miss.2 y hy
    have d : dist z y < b := by
      rw [dist_eq_norm, show z - y = (1-R/‖z‖) • z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul]
      simp only [abs_of_pos h0, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
      exact near.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
    rw [statistic, hs, Multiset.map_cons, Multiset.sum_cons, one z d] at lt
    exact (not_lt_of_ge (le_add_of_nonneg_right
      (Multiset.sum_nonneg (by simpa using fun x (_ : x ∈ s) => pos x)))) lt

end EdgeWindow
end SparseEdge.Limit
