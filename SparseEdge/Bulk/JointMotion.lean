module

public import SparseEdge.Bulk.JointRead
public import SparseEdge.Bulk.EdgeReal

@[expose] public section


/-! # Motion of the zero tests and of the common translation -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

def displacement (d : ℝ) (own : Bool) (p : ℝ) : ℝ :=
  if own then 0 else p/(2*√(d/(d-1)))

lemma disp (d : ℝ) (own : Bool) (p : ℝ) : (displacement d own p : ℂ) = shift d own p := by
  cases own <;> simp [displacement,shift]

lemma zero_along {A : ℕ → WindowPencil}
    (bound : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, (diskSize R (A n):ℝ) ≤ C)
    {f : ℂ → ℝ} (tf : Test f) {a b : ℕ → ℝ} {p : ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 p)) :
    Tendsto (fun n => statistic (fun x => f (a n*x+b n)) (A n).roots -
      statistic (fun x => f (x+p)) (A n).roots) atTop (𝓝 0) := by
  obtain ⟨R,u⟩ := tf.compact.isBounded.subset_closedBall 0
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) tf.compact tf.smooth (by simp)
  let K := |p|+1
  let D := 2*(|R|+K)
  let χ := (closedBall (0:ℂ) D).indicator (1 : ℂ → ℝ)
  have pos (x) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) _
  have one (x) (h : ‖x‖ ≤ D) : χ x = 1 := indicator_of_mem (mem_closedBall_zero_iff.mpr h) _
  obtain ⟨C,c⟩ := bound D
  have lim := ((((ha.sub_const 1).abs.add (hb.sub_const p).abs).mul_const (D+1)).const_mul (L:ℝ)).mul_const C
  simp only [sub_self,abs_zero,add_zero,zero_mul,mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [c,ha.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)),
    hb.abs.eventually_le_const (show |p| < K by unfold K; linarith)] with n cn an bn
  rw [Real.dist_eq] at an
  have t := moved_close l (abs_nonneg R) (u.trans (closedBall_subset_closedBall (le_abs_self _)))
    pos one an.le (by norm_num : |(1:ℝ)-1| ≤ 1/2) bn (show |p| ≤ K by unfold K; linarith)
    (le_add_of_nonneg_right (abs_nonneg (b n-p))) (le_add_of_nonneg_left (abs_nonneg _)) (A n).roots
  simp only [Complex.ofReal_one,one_mul] at t
  rw [Real.norm_eq_abs]
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (by unfold K; positivity))
  rwa [diskSize,number_eq] at cn

lemma view_along (d : ℝ) {A : ℕ → WindowPencil}
    (bound : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, (diskSize R (A n):ℝ) ≤ C)
    {a : ℕ → ℝ} {p : ℝ} (ha : Tendsto a atTop (𝓝 p)) (q : View) :
    Tendsto (fun n => q.observe d (a n) (A n) - q.observe d p (A n)) atTop (𝓝 0) := by
  cases q with
  | trace => simp [View.observe]
  | zero f tf own =>
    have t := zero_along bound tf (tendsto_const_nhds (x := (1:ℝ)))
      ((show Continuous (displacement d own) by unfold displacement; split <;> fun_prop).continuousAt.tendsto.comp ha)
    simpa only [Function.comp_def,Complex.ofReal_one,one_mul,disp,View.observe] using! t
  | mark f cf S out own =>
    have sf : HasCompactSupport f := out.1
    exact PairPerturb.along (A := A) (a := fun n => (1,shift d own (a n),1)) (b := shift d own p) cf sf bound one_ne_zero one_ne_zero
      (tendsto_const_nhds.prodMk_nhds (((View.ct d own).continuousAt.tendsto.comp ha).prodMk_nhds tendsto_const_nhds))

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct hz lim real size

omit distinct hz lim real [DecidableEq Γ] [Nonempty Γ] in
set_option maxHeartbeats 600000 in
lemma model_zero (i : Γ) {f : ℂ → ℝ} (tf : Test f) (own : Bool) :
    Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      realAt d v i f own (referenceRecord d v m x.1 x.2) -
      (View.zero f tf own).observe d (common d 1 x.1 x.2.1)
        (PairPerturb.canonical v m i x.1 x.2))
      (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
  refine PairPerturb.by_score (X := fun n ω => common d 1 n ω.1)
    (Y := fun n ω => realAt d v i f own (referenceRecord d v m n ω) -
      (View.zero f tf own).observe d (common d 1 n ω.1) (PairPerturb.canonical v m i n ω))
    (model_scores_tight hd v m 0) (PairPerturb.canonical_tight hd size i) ?_
  intro s ω hs x hx bound
  let A := fun n => PairPerturb.canonical v m i (s n) (ω n)
  let c := PairPerturb.ratio d
  let p (n : ℕ) := common d 1 (s n) (ω n).1
  have td : Tendsto (fun n => dilation (time (s n)) c (m (s n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.one_re] using!
      (Complex.continuous_re.tendsto _).comp ((PairPerturb.dil_lim hd size).comp hs)
  have tb := (PairPerturb.drift_lim hd hs (fun n => (ω n).1) hx).sub
    ((show Continuous (EdgeMixed.base d own) by unfold EdgeMixed.base; split <;> fun_prop).continuousAt.tendsto.comp hx)
  rw [show x/(2*√(PairPerturb.ratio d))-EdgeMixed.base d own x = displacement d own x by
    cases own <;> simp [EdgeMixed.base,displacement,PairPerturb.ratio]] at tb
  have t := (zero_along (A := A) bound tf td tb).sub
    (view_along d (A := A) bound hx (View.zero f tf own))
  simp only [View.observe,disp,sub_sub_sub_cancel_right,sub_zero] at t
  refine t.congr' ?_
  filter_upwards [(time_large.comp hs).eventually_ge_atTop 16,((sized_large hd size).comp hs).eventually_gt_atTop 0]
    with n tn mn
  apply congrArg (fun a => a - (View.zero f tf own).observe d (p n) (A n))
  rw [realAt,oriented,statistic_map]
  have e := model_points (time_pos (s n)) (ratio_pos hd) (root_time tn (radial_le d 1 _ (ω n).1)).2.2
    mn (hv i) (symmetry (v i)) ((ω n).2 i) (fun w => f (w-EdgeMixed.base d own (p n)))
  refine Eq.trans ?_ e.symm
  rw [show A n = pencilAt _ _ ((ω n).2 i) from rfl]
  simp only [pencilAt,roots,statistic]
  refine (edge_zeros (N := symmetry (v i)) (m := m (s n)) mn ((ω n).2 i) _).trans ?_
  simp only [Function.comp_def,Complex.ofReal_sub,← add_sub_assoc]
  rfl

end SparseEdge.Bulk.JointEdge
