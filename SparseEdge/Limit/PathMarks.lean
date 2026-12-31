module

public import SparseEdge.Perron.PathSequence
public import SparseEdge.Limit.PathRoundModel

@[expose] public section


/-! # From the path sequence to all the graph statistics

The map from the limiting sequence records P, H, the centered terms
and every partial sum. The actual walk ratios differ by a term tending
to zero in the product topology. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open Perron Perron.PathTransfer Perron.PathCoupling Walks MicroLaw MicroLaw.Drift MicroLaw.Closing

def record (d : ℝ) (x : WalkVector) : Marks :=
  ((x.1, √d*x.2 0), x.2, fun k => WalkLimit.S (k+1) x)

@[fun_prop] lemma record_continuous (d : ℝ) : Continuous (record d) := by
  unfold record
  fun_prop

def markLaw (d : ℝ) (μ : ProbabilityMeasure WalkVector) := μ.map (record d)

variable {d : ℝ} {μ : ProbabilityMeasure WalkVector}

lemma original_near (hd : 1 < d) :
    Tendsto (fun w : Pair => marks d w.1 w.2.1 - record d (vector d w.1 w.2.2)) (coupled d) (𝓝 0) := by
  have d0 : 0 < d := by linarith
  exact ((perron_paths hd).prodMk_nhds (edge_score d0)).prodMk_nhds
    ((tendsto_pi_nhds.2 (fun j => coefficient d0 j)).prodMk_nhds
      (tendsto_pi_nhds.2 (fun j => growth_ratio (k := j+1) d0 (by omega))))

lemma retained_marks (h : WalkLimit d id μ) :
    Tendsto (distLaw (tiltedLaw d time) (fun n A => record d (vector d n A)))
      atTop (𝓝 (markLaw d μ)) :=
  push (retained_limit h) (record_continuous d)

theorem mark_limit (h : WalkLimit d id μ) :
    Tendsto (distLaw (Perron.graph d) (marks d)) atTop (𝓝 (markLaw d μ)) := by
  rw [← project_fst]
  have a := retained_marks h
  rw [← project_snd] at a
  refine transfer a ?_
  simpa only [neg_sub, neg_zero] using (original_near h.degree).neg

lemma perron_diffuse (h : WalkLimit d id μ) :
    NullSingletonClass ((markLaw d μ : Measure Marks).map perronMark) := by
  have e : (markLaw d μ : Measure Marks).map perronMark = (μ : Measure WalkVector).map Prod.fst :=
    Measure.map_map perron_cont.measurable (record_continuous d).measurable
  rw [e,h.gaussian]
  exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr
    (by have := h.degree; positivity)).ne'

lemma growth_diffuse (h : WalkLimit d id μ) (k : ℕ) :
    NullSingletonClass ((markLaw d μ : Measure Marks).map (growthMark k)) := by
  have e : (markLaw d μ : Measure Marks).map (growthMark k) =
      (μ : Measure WalkVector).map (WalkLimit.S (k+1)) :=
    Measure.map_map (growth_cont k).measurable (record_continuous d).measurable
  rw [e]
  exact WalkLimit.partial_diffuse h.degree h.waves (by omega)

lemma growth_converges (h : WalkLimit d id μ) :
    TendstoInMeasure (markLaw d μ : Measure Marks) growthMark atTop perronMark := by
  refine tendstoInMeasure_iff_measureReal_norm.2 fun ε he => ?_
  have a := (tendstoInMeasure_iff_measureReal_norm.1 h.in_measure ε he).comp (tendsto_add_atTop_nat 1)
  refine a.congr fun k => ?_
  change _ = ((μ : Measure WalkVector).map (record d)).real _
  rw [map_measureReal_apply (record_continuous d).measurable
    (show MeasurableSet {x | ε ≤ ‖growthMark k x - perronMark x‖} from
      measurableSet_le measurable_const (((growth_cont k).sub perron_cont).norm.measurable))]
  rfl

/-- The weighted-error bound holds even for arbitrary uniformly bounded
graph observables. It uses only the marginal law of the marks. -/
theorem weighted_bound {𝕜 : Type*} [RCLike 𝕜] (h : WalkLimit d id μ) (k : ℕ) (g : ℝ →ᵇ 𝕜) {L : ℝ}
    (lip : ∀ x y, ‖g x-g y‖ ≤ L*|x-y|) {B : ℝ} (F : ∀ n, Sample n → 𝕜)
    (bd : ∀ n A, ‖F n A‖ ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖(∫ A, F n A*g (growth d (k+1) A) ∂Perron.graph d n) -
      ∫ A, F n A*g (perron d A) ∂Perron.graph d n‖ ≤ B*L*√((1/d)^(k+1)/(d-1))+ε := by
  have hd := h.degree
  have b0 := (norm_nonneg _).trans (bd 0 default)
  have l0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (lip 1 0)
  let φ : Marks →ᵇ ℝ := .ofNormedAddCommGroup
    (fun x => B*‖g (growthMark k x)-g (perronMark x)‖)
    (continuous_const.mul ((g.continuous.comp (growth_cont k)).sub
      (g.continuous.comp perron_cont)).norm) (B*(‖g‖+‖g‖)) fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) b0
  have lim := weak_iff.1 (mark_limit h) φ
  let f := fun x : WalkVector => x.1-WalkLimit.S (k+1) x
  have cf : Continuous f := continuous_fst.sub (WalkLimit.continuous_S _)
  have it := (h.tail (k+1)).1
  have a : Integrable (fun x => |f x|) (μ : Measure WalkVector) :=
    (((memLp_two_iff_integrable_sq cf.aestronglyMeasurable).2 it).integrable one_le_two).abs
  have v : 0 < (1/d)^(k+1)/(d-1) := by positivity
  have b := Perron.mean_abs_le cf.aestronglyMeasurable it (Real.sqrt_pos.2 v)
    ((h.tail _).2.trans_eq (Real.sq_sqrt v.le).symm)
  have up : ∫ x, φ x ∂(markLaw d μ : Measure Marks) ≤ B*L*√((1/d)^(k+1)/(d-1)) := by
    rw [markLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (record_continuous d).measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    refine (integral_mono (φ.compContinuous ⟨_,record_continuous d⟩ |>.integrable _)
      (a.const_mul (B*L)) fun x => ?_).trans ?_
    · change B*‖g (WalkLimit.S (k+1) x)-g x.1‖ ≤ B*L*|x.1-WalkLimit.S (k+1) x|
      rw [norm_sub_rev, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lip _ _) b0
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left b (by positivity)
  filter_upwards [lim.eventually_le_const (lt_add_of_le_of_pos up he)] with n hn
  rw [← FiniteMean.sub]
  refine (FiniteMean.norm_le ?_).trans hn
  intro A
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (bd n A) (norm_nonneg _)

end SparseEdge.Limit.PathRound
