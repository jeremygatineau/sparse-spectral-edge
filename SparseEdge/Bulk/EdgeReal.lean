module

public import SparseEdge.Bulk.EdgeProjectors

@[expose] public section


/-! # Unmarked tests at the real directions

Smooth zero sums can be translated by the score without any simplicity
assumption. On bounded sets of scores their modulus is controlled by a
single smooth majorant of the local count. -/
open MeasureTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare Perron Own Nearby

variable {Γ : Type*} {d : ℝ≥0} {v : Γ → ℂ}

def oriented (d : ℝ) (v : Γ → ℂ) (i : Γ) (x : Record Γ (Fin 2)) :=
  (x.2 i).roots.map fun w => conj (v i)*w/(√(d/(d-1)):ℂ)

def base (d : ℝ) (own : Bool) (p : ℝ) : ℝ := if own then p/(2*√(d/(d-1))) else 0

def realAt (d : ℝ) (v : Γ → ℂ) (i : Γ) (f : ℂ → ℝ) (own : Bool) (x : Record Γ (Fin 2)) :=
  statistic (fun w => f (w-base d own (x.1 0))) (oriented d v i x)

lemma oriented_test (hd : 1 < (d:ℝ)) {i : Γ} (hv : ‖v i‖ = 1) {f : ℂ → ℝ} (tf : Test f) :
    Test (fun w => f (conj (v i)*w/(√((d:ℝ)/(d-1)):ℂ))) := by
  have c : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have hu : conj (v i)/(√((d:ℝ)/(d-1)):ℂ) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)))
      (by exact_mod_cast (Real.sqrt_pos.2 c).ne')
  simpa only [div_mul_eq_mul_div,add_zero] using tf.affine hu 0

lemma moved (f : ℂ → ℝ) (tf : Test f) (b : ℝ) : Test (fun w => f (w-b)) := by
  simpa [sub_eq_add_neg] using tf.affine one_ne_zero (-(b:ℂ))

lemma base_le (hd : 1 < (d:ℝ)) (own : Bool) (p : ℝ) : |base d own p| ≤ |p| := by
  have a : 1 ≤ √((d:ℝ)/(d-1)) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  unfold base
  split
  · rw [abs_div,abs_of_pos (by linarith : 0 < 2*√((d:ℝ)/(d-1)))]
    exact div_le_self (abs_nonneg _) (by linarith)
  simp

variable (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  [Fintype Γ] [DecidableEq Γ] (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m) (i : Γ) {f : ℂ → ℝ} (tf : Test f) (own : Bool)
include hd hv distinct size tf

lemma measurable_real (n : ℕ) : Measurable (realAt d v i f own ∘ referenceRecord d v m n) := by
  have h := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  refine measurable_from_prod_countable_right fun A => ?_
  have e := Probe.measurable h (modelScores_measurable d v m)
    (.zero i _ (oriented_test hd (hv i) (moved f tf (base d own (modelScores d v m n (A,0) 0))))) n
  simpa only [Function.comp_def,Probe.read,realAt,oriented,statistic_map,referenceRecord,Probe.record,
    modelScores] using! e.comp (measurable_const (a := A) |>.prodMk measurable_id)

set_option maxHeartbeats 900000 in
include hz lim real in
lemma read_real : Readable (graphLaw d) (modelLaw d v m) (graphRecord d z)
    (referenceRecord d v m) (realAt d v i f own) := by
  intro η he
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  obtain ⟨A,hA⟩ := graph_scores_tight hd hv distinct 0 _ (half_pos he)
  obtain ⟨B,hB⟩ := model_scores_tight hd v m 0 _ (half_pos he)
  let L := |A|+|B|
  obtain ⟨R,hR⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨Λ,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) tf.compact tf.smooth (by simp)
  obtain ⟨χ,tχ,pχ,oχ⟩ := exists_plateau (2*(|R|+(L+1)))
  obtain ⟨C,hC⟩ := zeros_tight h i (oriented_test hd (hv i) tχ) _ (half_pos he)
  obtain ⟨D,hD⟩ := zeros_tight h' i (oriented_test hd (hv i) tχ) _ (half_pos he)
  let K := |C|+|D|
  let seq := TopologicalSpace.denseSeq ℝ
  let p : ℕ → Probe Γ (Fin 2) := fun n => Nat.casesOn n (.aux 0)
    (fun j => .zero i _ (oriented_test hd (hv i) (moved f tf (seq j))))
  let G := {x : Record Γ (Fin 2) | |x.1 0| ≤ L ∧ statistic χ (oriented d v i x) ≤ K}
  refine ⟨p,G,?_,?_⟩
  · intro x y gx gy obs
    let a (t : Record Γ (Fin 2)) := base d own (t.1 0)
    have scoreBound (t) (g : t ∈ G) : |a t| ≤ L := (base_le hd own _).trans g.1
    have diff : Tendsto (fun n => a (x n)-a (y n)) atTop (𝓝 0) := by
      cases own
      · simp [a,base]
      simpa only [a,base,↓reduceIte,← sub_div,zero_div] using!
        (show Tendsto (fun n => (x n).1 0-(y n).1 0) atTop (𝓝 0) from obs 0).div_const (2*√((d:ℝ)/(d-1)))
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    have small : Tendsto (fun δ : ℝ => Λ*(δ*(2*(|R|+(L+1))+1))*K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
        (2*(|R|+(L+1))+1)).const_mul (Λ:ℝ)).mul_const K
    obtain ⟨δ,d0,sm⟩ := (eventually_mem_nhdsWithin.and (small.eventually_lt_const (by positivity : 0 < ε/3))).exists
    have dp : 0 < δ := d0

    let W (j : ℕ) := ball (seq j) (min δ 1/2)
    obtain ⟨s,cover⟩ := (isCompact_Icc (a := -L) (b := L)).elim_finite_subcover W (fun j => isOpen_ball)
      (fun x _ => by
        obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt x (by positivity : 0 < min δ 1/2)
        exact mem_iUnion.mpr ⟨j,hj⟩)
    let V (j : ℕ) (t : Record Γ (Fin 2)) := statistic (fun w => f (w-seq j)) (oriented d v i t)
    have t (j) : Tendsto (fun n => V j (x n)-V j (y n)) atTop (𝓝 0) := by
      simpa only [V,oriented,statistic_map,p,Probe.read] using! obs (j+1)
    filter_upwards [Metric.tendsto_nhds.mp diff _ (half_pos dp),
      (eventually_all_finset s).mpr fun j _ => Metric.tendsto_nhds.mp (t j) _ (show 0 < ε/3 by positivity)] with n hn h
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (cover (abs_le.mp (scoreBound _ (gx n))))
    rw [mem_ball,Real.dist_eq] at hx
    rw [Real.dist_eq,sub_zero] at hn
    have sj : |seq j| ≤ L+1 := by
      linarith [abs_sub_abs_le_abs_sub (seq j) (a (x n)),abs_sub_comm (seq j) (a (x n)),scoreBound _ (gx n),min_le_right δ 1]
    have near (t) (gt : t ∈ G) (ht : |a t-seq j| ≤ δ) : |realAt d v i f own t-V j t| < ε/3 := by
      have b := rotated_close (a := a t) (b := seq j) (θ := 1) lip (abs_nonneg R)
        (hR.trans (closedBall_subset_closedBall (le_abs_self _))) pχ oχ norm_one
        (by linarith [scoreBound t gt]) sj (by simpa using dp.le) ht (oriented d v i t)
      simp only [one_mul] at b
      have l0 : 0 ≤ L := by unfold L; positivity
      exact b.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left gt.2 (by positivity)) sm)
    have nx := near _ (gx n) (by linarith [min_le_left δ 1])
    have ny := near _ (gy n) (by linarith [abs_sub_le (a (y n)) (a (x n)) (seq j),abs_sub_comm (a (y n)) (a (x n)),min_le_left δ 1])
    have w := h j hj
    rw [Real.dist_eq,sub_zero] at w ⊢
    rw [abs_lt] at nx ny w ⊢
    constructor <;> linarith
  filter_upwards [hA,hB,hC,hD] with n a b c e
  rw [← add_halves η]
  refine ⟨(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add a c)),
    (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add b e))⟩
  all_goals
    intro ω bad
    by_contra o
    obtain ⟨h₁,h₂⟩ := not_or.mp o
    apply bad
    constructor
    · exact (not_lt.mp h₁).trans (by unfold L; linarith [le_abs_self A,le_abs_self B,abs_nonneg A,abs_nonneg B])
    rw [oriented,statistic_map]
    exact (le_abs_self _).trans ((not_lt.mp h₂).trans (by unfold K; linarith [le_abs_self C,le_abs_self D,abs_nonneg C,abs_nonneg D]))

end SparseEdge.Bulk.EdgeMixed
