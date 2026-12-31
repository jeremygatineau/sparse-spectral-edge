module

public import SparseEdge.Bulk.JointMotion
public import SparseEdge.Bulk.JointProbe
public import SparseEdge.Bulk.JointFixed

@[expose] public section


/-! # Joint transfer from the graph to independent canonical samples -/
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

variable {I : Type*} [Fintype I]
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}
    (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct hz lim real size


def ViewFits (w : ℂ) : View → Prop
  | .mark .. => w.im ≠ 0
  | _ => True

def raw (d : ℝ≥0) (v : Γ → ℂ) (i : Γ) (x : Record Γ (Fin 2)) : View → ℝ
  | .trace b _ => ScoreCount.probe i (v i) (width d b) x
  | .zero f _ own => realAt d v i f own x
  | .mark f _ _ _ own => pairAt d v i f own x

def actual (d : ℝ≥0) (z : ℕ → Γ → ℂ) (i : Γ) (n : ℕ) (A : Sample n) : View → ℝ
  | .trace b _ => (exactOwn d (z n) n A i).trace b
  | .zero f _ own => statistic f (centerPoints d (z n i) own A)
  | .mark f _ _ _ own => graphValues d z (fun _ : Unit => i) (fun _ => f) (fun _ => own) n A ()

def graph (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : I → Γ) (q : I → View)
    (n : ℕ) (A : Sample n) : Score × (I → ℝ) :=
  ((perron d A,graphScore d n A),fun i => actual d z (a i) n A (q i))

omit hz lim real [Nonempty Γ] in
lemma raw_meas (i : Γ) (q : View) (n : ℕ) :
    Measurable (fun ω => raw d v i (referenceRecord d v m n ω) q) := by
  have h := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  cases q with
  | trace b hb =>
    refine measurable_from_prod_countable_right fun A => ?_
    have t := Probe.measurable h (modelScores_measurable d v m)
      (.reg i (ScoreCount.center (v i) (common d 1 n A)) _ (width_pos hd hb)) n
    exact t.comp (measurable_const (a := A) |>.prodMk measurable_id)
  | zero f tf own => exact measurable_real hd hv distinct size i tf own n
  | mark f cf _ _ own =>
    have c : Continuous (recenter d own) := by unfold recenter; split <;> fun_prop
    exact measurable_pairs cf measurable_const
      (c.measurable.comp ((measurable_pi_apply 0).comp (modelScores_measurable d v m n)))
      measurable_const (h.measurable_pencil n i) measurable_const

lemma readable (i : Γ) (q : View) (ok : ViewFits (v i) q) :
    Readable (graphLaw d) (modelLaw d v m) (graphRecord d z) (referenceRecord d v m)
      (fun x => raw d v i x q) := by
  cases q with
  | trace b hb =>
    have h := safe hd hv distinct z hz lim real size i
    exact ScoreCount.readable h.1 h.2 (width_pos hd hb)
  | zero _ tf own => exact read_real hd hv distinct z hz lim real size i tf own
  | mark f cf S out own =>
    exact read_pair hd hv distinct z hz lim real size i ok cf
      out.1 own

lemma graph_motion (i : Γ) (q : View) :
    Tendsto (fun x : Σ n, Sample n => actual d z i x.1 x.2 q - raw d v i (graphRecord d z x.1 x.2) q)
      (inProbability (graphLaw d) atTop) (𝓝 0) := by
  cases q with
  | trace _ hb => exact graph_probe hd hv distinct z hz lim real size i hb
  | zero _ tf own => exact point_move hd hv distinct z hz lim real i tf own
  | mark _ cf S out own =>
    simpa only [actual,raw,graphValues,graphRecord,Function.comp_apply,pairAt,
      PairPerturb.graphRecord,Probe.record,scores,PairPerturb.ratio,PairPerturb.center,recenter,one_div,
      Matrix.cons_val_zero] using! PairPerturb.graph hd hv distinct z hz lim real i own cf
      out.1

lemma reference_motion (i : Γ) (q : View) :
    Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      raw d v i (referenceRecord d v m x.1 x.2) q -
      q.observe d (common d 1 x.1 x.2.1) (pencilAt (symmetry (v i)) (m x.1) (x.2.2 i)))
      (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
  cases q with
  | trace _ hb =>
    simpa only [View.observe,center_eq _ _ _ hb] using! model_probe hd hv distinct z hz lim real size i hb
  | zero _ tf own => exact model_zero hd hv size i tf own
  | mark _ cf S out own =>
    simpa only [raw,View.observe,shift,pairAt,recenter,referenceRecord,PairPerturb.referenceRecord,
      Probe.record,modelScores,PairPerturb.ratio,PairPerturb.center,PairPerturb.translated,
      one_div,Matrix.cons_val_zero] using! PairPerturb.model hd hv size i own cf
        out.1

def model (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (a : I → Γ) (q : I → View)
    (n : ℕ) (ω : Sample n × Noises v (m n)) :=
  frozen v d a q (m n) (EdgeIndependent.score d n ω.1) ω.2

omit hd hv distinct hz lim real size [Nonempty Γ] [DecidableEq Γ] [Fintype I] [Fintype Γ] in
lemma meas_model (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (a : I → Γ) (q : I → View) (n : ℕ) :
    Measurable (model d v m a q n) :=
  measurable_from_prod_countable_right fun A => frozen_meas d q v a (m n) (EdgeIndependent.score d n A)

set_option maxHeartbeats 800000 in
theorem compare (a : I → Γ) (q : I → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (F : Score × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ A, F (graph d z a q n A) ∂graphLaw d n -
      ∫ ω, F (model d v m a q n ω) ∂modelLaw d v m n) atTop (𝓝 0) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  let t (x : Record Γ (Fin 2)) (i : I) := raw d v (a i) x (q i)
  let U := F.compContinuous ⟨fun y : Fin 2 ⊕ I → ℝ =>
    ((y (.inl 0),y (.inl 1)),fun i => y (.inr i)),by fun_prop⟩
  have lip : LipschitzWith L U := by
    refine LipschitzWith.of_dist_le_mul fun x y => hF.dist_le_mul_of_le ?_
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le (max_le (dist_le_pi_dist x y (.inl 0)) (dist_le_pi_dist x y (.inl 1)))
      ((dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y (.inr i))
  let u : Fin 2 ⊕ I → Record Γ (Fin 2) → ℝ := Sum.elim (fun j x => x.1 j) (fun i x => t x i)
  have mt (n) : Measurable (t ∘ referenceRecord d v m n) :=
    Measurable.of_eval fun i => raw_meas hd hv distinct size (a i) (q i) n
  have key := transfer_tests h h' (fun _ => .of_discrete) (modelScores_measurable d v m)
    (graph_compare_counts hd hv distinct z hz lim real size) u (fun _ _ => .of_discrete)
    (fun n => Sum.rec (fun j => (measurable_pi_apply j).comp (modelScores_measurable d v m n))
      (fun i => (measurable_pi_apply i).comp (mt n)))
    (Sum.rec (fun j => (Probe.aux j).readable)
      (fun i => readable hd hv distinct z hz lim real size (a i) (q i) (ok i))) U lip
  have left := perturb_mean (P := graphLaw d) (X := fun n A => (graph d z a q n A).2)
    (Y := fun n => t ∘ graphRecord d z n) (Z := fun n A => (perron d A,graphScore d n A))
    (fun _ => .of_discrete) (fun _ => .of_discrete) (fun _ => .of_discrete)
    (fun i => graph_motion hd hv distinct z hz lim real size (a i) (q i)) F hF
  have right := perturb_mean (P := modelLaw d v m) (X := fun n => t ∘ referenceRecord d v m n)
    (Y := fun n ω => (model d v m a q n ω).2) (Z := fun n ω => EdgeIndependent.score d n ω.1)
    mt (fun n => (meas_model d v m a q n).snd) (fun n => (meas_model d v m a q n).fst)
    (fun i => reference_motion hd hv distinct z hz lim real size (a i) (q i)) F hF
  have step := (left.add key).add right
  rw [add_zero,add_zero] at step
  refine step.congr fun n => ?_
  exact (show ∀ a b c d : ℝ, a-b+(b-c)+(c-d) = a-d by intros; ring) _ _ _ _

end SparseEdge.Bulk.JointEdge
