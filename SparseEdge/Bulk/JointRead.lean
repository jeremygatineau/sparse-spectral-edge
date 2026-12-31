module

public import SparseEdge.Bulk.JointCanonical

@[expose] public section


/-! # Finite observations of the joint experiment -/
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

inductive View where
  | trace (b : ℝ) (hb : 0 < b)
  | zero (f : ℂ → ℝ) (tf : Test f) (own : Bool)
  | mark (f : TestFn) (cf : Continuous f) (S : ℝ) (out : HasCompactSupport f ∧ Spatial f S) (own : Bool)

namespace View

def allowed (N : Noise) : View → Prop
  | mark .. => N = complexNoise
  | _ => True

def observe (d p : ℝ) (A : WindowPencil) : View → ℝ
  | trace b _ => A.count 0 b
  | zero f _ own => statistic (fun w => f (w + shift d own p)) A.roots
  | mark f _ _ _ own => pairs f 1 (shift d own p) 1 A

def read (d p : ℝ) (x : Window) : View → ℝ
  | trace b _ => x.1.trace b
  | zero f _ own => ∫ z, f (z + shift d own p) ∂points x.2.1
  | mark f _ S _ own => translated S f (shift d own p) x.2.2

lemma ct (d : ℝ) (own : Bool) : Continuous (shift d own) := by
  unfold shift; split <;> fun_prop

lemma continuous (d p : ℝ) (q : View) : Continuous fun x => read d p x q := by
  cases q with
  | trace b => exact (Cloud.continuous_trace b).comp continuous_fst
  | mark f cf S _ own => exact (readPair_cont cf _).comp ((continuous_apply _).comp (continuous_snd.comp continuous_snd))
  | zero f tf own =>
    have t : Test (fun w => f (w + shift d own p)) := by simpa using tf.affine one_ne_zero (shift d own p)
    obtain ⟨R,hR⟩ := t.compact.isBounded.subset_closedBall 0
    obtain ⟨K,lt⟩ := exists_nat_gt R
    simp only [read,integral_points t.smooth.continuous t.compact fun z (h : (K:ℝ) ≤ ‖z‖) =>
      image_eq_zero_of_notMem_tsupport (f := fun w => f (w + shift d own p)) fun c => (mem_closedBall_zero_iff.mp (hR c)).not_gt (lt.trans_le h)]
    exact (continuous_pairing t.smooth.continuous K).comp (continuous_fst.comp continuous_snd)

lemma measurable (d : ℝ) (q : View) : Measurable fun x : ℝ × Window => read d x.1 x.2 q := by
  cases q with
  | trace b => exact (Cloud.continuous_trace b).measurable.comp measurable_snd.fst
  | mark f cf S _ own => exact (translated_measurable S cf).comp (((ct d own).measurable.comp measurable_fst).prodMk measurable_snd.snd.snd)
  | zero f tf own =>
    have m := measurable_translate Limit.measurable_points points_finite tf
    let b (p : ℝ × Window) : ℝ := if own then 0 else p.1/(2*√(d/(d-1)))
    have mb : Measurable b := by unfold b; split <;> fun_prop
    have mc : Measurable (fun x : ℝ × Window => x.2.2.1) := measurable_snd.snd.fst
    have h := m.comp (mb.prodMk mc)
    cases own <;> simpa only [Function.comp_def,b,read,shift,↓reduceIte,Bool.false_eq_true,Complex.ofReal_zero] using! h

end View

def pencilAt (N : Noise) (m : ℕ) (g : space N m) : WindowPencil :=
  ⟨m,Limit.edgeMatrix N m g,edgeSlope m⟩

lemma sample_eq {N : Noise} (D : Disks) (d p : ℝ) {m : ℕ} (hm : 0 < m)
    (g : space N m) (q : View) (a : q.allowed N) :
    q.read d p (sample N D m g) = q.observe d p (pencilAt N m g) := by
  cases q with
  | trace b hb => exact center_eq N m g hb
  | zero f tf own =>
    have t : Test (fun w => f (w + shift d own p)) := by simpa using tf.affine one_ne_zero (shift d own p)
    simp only [View.read,View.observe,sample,integral_store t.smooth.continuous t.compact]
    exact (edge_zeros hm g _).symm
  | mark f cf S out own =>
    change N = complexNoise at a
    subst N
    simp only [View.read,sample,lists,↓reduceDIte]
    exact translated_eq D out.2 _ _ _

variable {N : Noise} (kind : N = complexNoise ∨ N = realNoise)

include kind in
lemma observe_meas (d p : ℝ) (m : ℕ) (q : View) :
    Measurable fun g => q.observe d p (pencilAt N m g) := by
  have e := edge_input kind tendsto_id
  cases q with
  | trace b hb => exact Probe.measurable e (X := fun _ _ (_ : Unit) => (0:ℝ)) (fun _ => measurable_const) (.reg () 0 b hb) m
  | zero f tf own => exact measurable_roots (e.measurable_pencil m ()) (measurable_const (a := edgeSlope m)) _ (by simpa using tf.affine one_ne_zero (shift d own p))
  | mark _ cf => exact measurable_pairs cf measurable_const measurable_const measurable_const (e.measurable_pencil m ()) measurable_const

abbrev single (N : Noise) (s : ℕ → ℕ) :=
  Probe.record (fun n (_ : Unit) => Limit.edgeMatrix N (s n)) (fun n _ => edgeSlope (s n))
    (fun _ _ (_ : Unit) => (0:ℝ))

lemma view_readable {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (d p : ℝ) (q : View) (v : q.allowed N) :
    Readable (fun n => distLaw N (a n)) (fun n => distLaw N (b n)) (single N a) (single N b)
      (fun x => q.observe d p (x.2 ())) := by
  cases q with
  | trace t ht => exact (Probe.reg () 0 t ht).readable
  | zero f tf own =>
    have t : Test (fun w => f (w + shift d own p)) := by simpa using tf.affine one_ne_zero (shift d own p)
    exact (Probe.zero () _ t).readable
  | mark f cf S out own =>
    change N = complexNoise at v
    subst N
    have sf := out.1
    obtain ⟨M,t⟩ := pair_param_test cf sf one_ne_zero (fun _ => shift d own p) continuous_const 1 0
    obtain ⟨R,lt,hc⟩ := exists_clear_radius (edgeLaw complexNoise : Measure Configuration) (max M 0)
    have rp : 0 < R := (le_max_right _ _).trans_lt lt
    have tf : WindowTest R (pairs f 1 (shift d own p) 1) := by
      intro k
      obtain ⟨g,c,e⟩ := t R ((le_max_left _ _).trans_lt lt) k
      exact ⟨fun y => g (0,y), fun w H h hw => (c 0 w H h hw).comp
        (continuousAt_const.prodMk_nhds continuousAt_id),e 0 (by simp)⟩
    exact tf.readable () (EdgeCanonical.good rp hc ha) (EdgeCanonical.good rp hc hb)

end SparseEdge.Bulk.JointEdge
