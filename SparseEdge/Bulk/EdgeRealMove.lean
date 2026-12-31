module

public import SparseEdge.Bulk.EdgeReal

@[expose] public section


open MeasureTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare Perron Own Nearby

variable {Γ : Type*} {d : ℝ≥0} {v : Γ → ℂ}
  (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  [Fintype Γ] [DecidableEq Γ] (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  (i : Γ) {f : ℂ → ℝ} (tf : Test f) (own : Bool)
include hd hv distinct hz lim real tf

set_option maxHeartbeats 600000 in
lemma point_move :
    Tendsto (fun x : Σ n, Sample n => statistic f (centerPoints d (z x.1 i) own x.2) -
      realAt d v i f own (graphRecord d z x.1 x.2)) (inProbability (graphLaw d) atTop) (𝓝 0) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real (even_sized hd) 0 0 0
  obtain ⟨R,hR⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨Λ,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) tf.compact tf.smooth (by simp)
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr ?_
  refine Metric.tendsto_nhds.mpr fun η e => ?_
  obtain ⟨K,hK⟩ := graph_scores_tight hd hv distinct 0 (η/3) (by positivity)
  obtain ⟨χ,tχ,pχ,oχ⟩ := exists_plateau (2*(|R|+(|K|+1)))
  obtain ⟨C,hC⟩ := zeros_tight h i (oriented_test hd (hv i) tχ) (η/3) (by positivity)
  have turn := ((Complex.continuous_conj.tendsto _).comp (lim i)).mul_const (v i)
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv,one_pow,Complex.ofReal_one] at turn
  have origin : Tendsto (fun n : ℕ => K^2/(2*√n)) atTop (𝓝 0) := (Tendsto.const_mul_atTop two_pos
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop _
  let δ (n : ℕ) := ‖conj (z n i)*v i-1‖+K^2/(2*√n)
  have tδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_add] using! (tendsto_iff_norm_sub_tendsto_zero.mp turn).add origin
  have small := ((tδ.mul_const (2*(|R|+(|K|+1))+1)).const_mul (Λ:ℝ)).mul_const C
  rw [zero_mul,mul_zero,zero_mul] at small
  filter_upwards [hK,hC,small.eventually_lt_const he,origin.eventually_le_const one_pos,
    eventually_gt_atTop 0] with n k c sm u hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_le_add k c).trans_lt (by linarith)))
  intro A bad
  by_contra o
  obtain ⟨a,b⟩ := not_or.mp o
  apply bad
  have p : |perron d A| ≤ K := not_lt.mp a
  have q : |ownShift d A-perron d A/(2*√((d:ℝ)/(d-1)))| ≤ K^2/(2*√n) :=
    (ownShift_close hd hn A).trans (by rw [← sq_abs (perron d A)]; gcongr)
  have l := (base_le hd true (perron d A)).trans p
  simp only [base,↓reduceIte] at l
  have d0 : 0 ≤ K^2/(2*√n) := by positivity
  have g := rotated_close (θ := conj (z n i)*v i) (a := base d own (perron d A))
    (b := if own then ownShift d A else 0) (δ := δ n) lip (abs_nonneg R)
    (hR.trans (closedBall_subset_closedBall (le_abs_self R))) pχ oχ
    (by rw [norm_mul,Complex.norm_conj,hz,hv,one_mul])
    ((base_le hd own _).trans (by linarith [le_abs_self K]))
    (by split
        · linarith [abs_sub_abs_le_abs_sub (ownShift d A) (perron d A/(2*√((d:ℝ)/(d-1)))),le_abs_self K]
        simp; positivity)
    (le_add_of_nonneg_right d0)
    (by unfold base δ; split
        · rw [abs_sub_comm]; exact q.trans (le_add_of_nonneg_left (norm_nonneg _))
        simp only [sub_self,abs_zero]; positivity) (orientedPoints d (v i) (z n i) A)
  have χb : statistic χ (orientedPoints d (v i) (z n i) A) ≤ C := by
    rw [oriented_points hd (z n) v hn i A]
    exact (le_abs_self _).trans (not_lt.mp b)
  have d1 : 0 ≤ δ n := add_nonneg (norm_nonneg _) d0
  rw [Real.dist_eq,sub_zero,abs_sub_comm,center_statistic d (hv i) (hz n i)]
  have eq : realAt d v i f own (graphRecord d z n A) =
      statistic (fun w => f (w-base d own (perron d A))) (orientedPoints d (v i) (z n i) A) := by
    rw [oriented_points hd (z n) v hn i A,realAt,oriented,statistic_map]
    rfl
  rw [eq]
  exact g.trans_lt ((mul_le_mul_of_nonneg_left χb (by positivity)).trans_lt sm)

end SparseEdge.Bulk.EdgeMixed
