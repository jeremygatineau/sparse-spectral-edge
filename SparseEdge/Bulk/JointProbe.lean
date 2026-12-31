module

public import SparseEdge.Bulk.JointScale
public import SparseEdge.Bulk.JointGap
public import SparseEdge.Limit.Families

@[expose] public section


/-! # Both moving pencils read at their own centres -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process

open Resolvent ScoreCount
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct hz lim real size

omit hv distinct hz lim real size in
lemma width_pos {b : ℝ} (hb : 0 < b) : 0 < width d b :=
  div_pos hb (Real.rpow_pos_of_pos (ratio_pos hd) _)

set_option maxHeartbeats 500000 in
lemma graph_probe (i : Γ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : Σ n, Sample n => (exactOwn d (z x.1) x.1 x.2 i).trace b -
      probe i (v i) (width d b) (graphRecord d z x.1 x.2))
      (inProbability (graphLaw d) atTop) (𝓝 0) := by
  let w := fun n (A : Sample n) => radiusOffset n (z n i) √(perronRoot A/d)
  have c := (safe hd hv distinct z hz lim real size i).1
  have t : Tendsto (fun x : Σ n, Sample n => w x.1 x.2 - ScoreCount.center (v i) (perron d x.2))
      (inProbability (graphLaw d) atTop) (𝓝 0) := by
    obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine PairPerturb.by_score (X := fun _ A => perron d A)
      (Y := fun n A => ‖w n A - ScoreCount.center (v i) (perron d A)‖)
      (graph_scores_tight hd hv distinct 0) (PairPerturb.tight_of_input h i) ?_
    intro s A hs x hx _
    let c := √(PairPerturb.ratio d)
    have cp : 0 < c := Real.sqrt_pos.mpr (ratio_pos hd)
    have a := (((PairPerturb.own_lim hd hs A hx).mul_const c).ofReal).mul ((lim i).comp hs)
    have e (n) : w (s n) (A n) = ((ownShift d (A n)*c:ℝ):ℂ)*z (s n) i := by
      unfold w radiusOffset ownShift
      rw [Real.sqrt_div (Nat.cast_nonneg _),mul_right_comm _ _ c,div_mul_cancel₀ _ cp.ne']
    have u := a.sub ((hx.ofReal.const_mul (v i)).div_const 2)
    rw [show ((x/(2*√(PairPerturb.ratio d))*c:ℝ):ℂ)*v i = v i*x/2 by
      change ((x/(2*c)*c:ℝ):ℂ)*v i = _
      rw [← div_div,div_mul_cancel₀ _ cp.ne']; push_cast; ring, sub_self] at u
    simp only [e,ScoreCount.center]
    simpa only [norm_zero] using! u.norm
  refine (ScoreCount.move c (width_pos hd hb) (w := w) t).congr' ?_
  filter_upwards [tendsto_index.eventually (eventually_gt_atTop 0)] with x hx
  rw [exactOwn,radius_trace hd hx (z x.1) i x.2 _ hb]
  rfl

omit distinct hz lim real [DecidableEq Γ] [Nonempty Γ] in
lemma rescale (i : Γ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      ((referenceRecord d v m x.1 x.2).2 i).count
        (target (v i) (PairPerturb.ratio d) (time x.1) (radial d 1 x.1 x.2.1)) (width d b) -
      (central (symmetry (v i)) (m x.1) (x.2.2 i)).trace b)
      (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
  let a := fun n => width d b / (√(time n)/√√(m n))
  have hm := sized_large hd size
  have ma := scale_limit hd size b
  have t : Tendsto (fun n => |(a n)^2-b^2|/b^2) atTop (𝓝 0) := by
    have z := ((ma.pow 2).sub_const (b^2)).abs.div_const (b^2)
    rw [sub_self,abs_zero,zero_div] at z
    exact z
  have h := canonical_family (P := modelLaw d v m) (N := fun i => symmetry (v i))
    (fun j => Limit.symmetry_cases _) hm (G := fun _ j ω => ω.2 j)
    (fun n j => (measurePreserving_eval _ j).comp (measurePreserving_snd (μ := tiltedLaw d time n)))
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr ?_
  refine Metric.tendsto_nhds.mpr fun δ e => ?_
  obtain ⟨K,hK⟩ := h.tight_count i 0 hb _ (half_pos e)
  have u := t.mul_const K
  rw [zero_mul] at u
  filter_upwards [u.eventually_lt_const he,hK,hm.eventually_gt_atTop 0,
    time_large.eventually_ge_atTop 16] with n un kn mn tn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono ?_).trans_lt (kn.trans_lt (half_lt_self e))
  intro ω bad
  by_contra low
  apply bad
  have ht := time_pos n
  have p := (root_time tn (radial_le d 1 n ω.1)).2.2
  let A := Limit.edgeMatrix (symmetry (v i)) (m n) (ω.2 i)
  change ¬ K < |reg b (pencil A (edgeSlope (m n)) 0)| at low
  simp only [pencil,mul_zero,zero_smul,sub_zero] at low
  rw [Real.dist_eq,sub_zero,center_eq _ _ _ hb]
  change |reg _ (pencil (Ginibre.base _ _ _ _) (Ginibre.slope _ _ _) _) - reg b (pencil A _ 0)| < ε
  have sp : 0 < √(time n)/√√(m n) := by positivity
  have ap := div_pos (width_pos hd hb) sp
  rw [model_center _ ht (ratio_pos hd) p mn (hv i),← cloud_trace _ (width_pos hd hb),
    cloud_dilate sp,Cloud.dilate_trace _ sp,cloud_trace _ ap,pencil,mul_zero,zero_smul,sub_zero]
  exact (reg_diff A ap hb).trans_lt ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (not_lt.mp low)) (by positivity)).trans_lt un)

lemma model_probe (i : Γ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      probe i (v i) (width d b) (referenceRecord d v m x.1 x.2) -
      (central (symmetry (v i)) (m x.1) (x.2.2 i)).trace b)
      (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
  let w := fun n (ω : Sample n × Noises v (m n)) =>
    target (v i) (PairPerturb.ratio d) (time n) (radial d 1 n ω.1)
  have c := (safe hd hv distinct z hz lim real size i).2
  have t : Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      w x.1 x.2 - ScoreCount.center (v i) (common d 1 x.1 x.2.1))
      (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine PairPerturb.by_score (X := fun n ω => common d 1 n ω.1)
      (Y := fun n ω => ‖w n ω - ScoreCount.center (v i) (common d 1 n ω.1)‖)
      (model_scores_tight hd v m 0) (PairPerturb.canonical_tight hd size i) ?_
    intro s ω hs x hx _
    have a := (PairPerturb.drift_lim hd hs (fun n => (ω n).1) hx).ofReal.const_mul
      (v i*(√(PairPerturb.ratio d):ℂ))
    have l := a.sub ((hx.ofReal.const_mul (v i)).div_const 2)
    have cp : (√(PairPerturb.ratio d):ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr (ratio_pos hd)).ne'
    rw [show v i*(√(PairPerturb.ratio d):ℂ)*↑(x/(2*√(PairPerturb.ratio d))) = v i*x/2 by
      push_cast; field_simp, sub_self] at l
    simpa only [norm_zero] using! l.norm
  have a := (rescale hd hv size i hb).sub (ScoreCount.move c (width_pos hd hb) (w := w) t)
  rw [sub_zero] at a
  exact a.congr fun _ => by dsimp [w]; ring

end SparseEdge.Bulk.JointEdge
