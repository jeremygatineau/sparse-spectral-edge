module

public import SparseEdge.Bulk.Roots
public import SparseEdge.Bulk.JointRecover
public import SparseEdge.Bulk.JointCylinder
public import SparseEdge.Bulk.JointGinibre

@[expose] public section


/-! # The same-sample experiment with symmetric tests of entire overlap matrices -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge.Disk
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks EdgePositive
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

variable {Γ J : Type*} {I : Type} [Fintype Γ] [DecidableEq Γ] [Fintype I] [Fintype J]
    (T : I → Test) (r : I → Γ) (o : I → Bool) (c : I → ℂ)

abbrev Keys (T : I → Test) := Σ i, Probe (T i).R
abbrev Dataset (Γ J : Type*) (I : Type) := RecordSpace Γ J × (I → ListSpace)

def view (x : Dataset Γ J I) (k : Keys T) := see (x.2 k.1) k.2
def result (x : Dataset Γ J I) := (x.1, fun i => (T i).eval (x.2 i))

omit [Fintype Γ] [DecidableEq Γ] [Fintype I] [Fintype J] in
lemma result_meas : Measurable (result (Γ := Γ) (J := J) T) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (T i).measurable.comp ((measurable_pi_apply i).comp measurable_snd))

omit [DecidableEq Γ] in
lemma test_law {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {X : ∀ n, Ω n → Dataset Γ J I} {Y : Ω' → Dataset Γ J I}
    (mx : ∀ n, Measurable (X n)) (my : Measurable Y)
    (good : ∀ᵐ y ∂Q, ∀ i, Function.Injective ((Y y).2 i).2.1 ∧ Clear (T i).R ((Y y).2 i))
    (fin : ∀ (K : Type) [Fintype K] (w : K → Keys T), TendstoInDistribution
      (fun n x => ((X n x).1,fun i => view T (X n x) (w i))) atTop
      (fun y => ((Y y).1,fun i => view T (Y y) (w i))) P Q) :
    TendstoInDistribution (fun n => result T ∘ X n) atTop (result T ∘ Y) P Q := by
  have u : Continuous (view (Γ := Γ) (J := J) T) := continuous_pi fun j =>
    (readPair_cont j.2.property.1 0).comp ((continuous_apply j.1).comp continuous_snd)
  refine cylinder (X := X) (Y := Y) (result T) (fun n => (result_meas T).comp (mx n))
    ((result_meas T).comp my) Prod.fst continuous_fst _ u fin ?_
  filter_upwards [good] with y gy
  let f (x : Dataset Γ J I) := (x.1,view T x)
  have t : Tendsto f (comap f (𝓝 (f (Y y)))) (𝓝 (f (Y y))) := tendsto_comap
  refine t.fst_nhds.prodMk_nhds ?_
  apply tendsto_pi_nhds.mpr
  intro i
  exact recover (T i) (u := fun x : Dataset Γ J I => x.2 i)
    (fun p => tendsto_pi_nhds.mp t.snd_nhds ⟨i,p⟩) (gy i).1 (gy i).2

def support (i : I) := (T i).R+1+‖c i‖

def frame (w : Keys T) (p : PairParam) :=
  w.2.val (p.1-c w.1,p.2.1-c w.1,p.2.2)

omit [Fintype I] in
lemma frame_cont (w : Keys T) : Continuous (frame T c w) :=
  w.2.property.1.comp (show Continuous (fun p : PairParam => (p.1-c w.1,p.2.1-c w.1,p.2.2)) by fun_prop)

omit [Fintype I] in
lemma frame_spatial (w : Keys T) : Spatial (frame T c w) (support T c w.1) := by
  intro x y z h
  have p := w.2.property.2 (x-c w.1) (y-c w.1) z h
  have b (x : ℂ) (hx : ‖x-c w.1‖ ≤ (T w.1).R+1) : ‖x‖ ≤ support T c w.1 := by
    have := norm_sub_norm_le x (c w.1)
    unfold support; linarith
  exact ⟨b x p.1,b y p.2⟩

/-- The reading disk in the untranslated frame covers the whole requested
disk and a collar of width one for the pair probes. -/
def selected (d : ℝ) (x : Source Γ) (i : I) : ListSpace :=
  let b := shift d (o i) x.1.1
  shiftList (b-c i) ((x.2 (r i)).2.2 (index (support T c i) b))

def limitData (d : ℝ) (a : J → Γ) (q : J → View) (x : Source Γ) : Dataset Γ J I :=
  (fullLimit d a q x,selected T r o c d x)

def graphList (d : ℝ≥0) (z : ℕ → Γ → ℂ) (n : ℕ) (A : Sample n) (i : I) : ListSpace :=
  let u := rootArray (normalized d A)
  ⟨Fintype.card (Fin n),fun j => position d (z n (r i)) (o i) A (u j)-c i,
    fun j k => entry d A (u j) (u k)⟩

def graphData (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (q : J → View)
    (n : ℕ) (A : Sample n) : Dataset Γ J I :=
  (fullGraph d z a q n A,graphList r o c d z n A)

omit [DecidableEq Γ] [Fintype I] in
lemma limit_meas (d : ℝ) (a : J → Γ) (q : J → View) : Measurable (limitData T r o c d a q) := by
  have m : Measurable (fullLimit d a q) :=
    (measurable_with_firsts (show Continuous (fun x : CloudCoordinates.State Γ J => x.2)
      from continuous_snd)).comp (outcome_meas d a q)
  have sel : Measurable (fun p : ℕ × Lists => p.2 p.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  refine m.prodMk (Measurable.of_eval fun i => ?_)
  have b : Measurable (fun x : Source Γ => shift d (o i) x.1.1) := (View.ct d (o i)).measurable.comp measurable_fst.fst
  have idx : Measurable (index (support T c i)) := by unfold index; exact (measurable_const.add measurable_id.norm).nat_ceil
  exact shift_meas.comp ((b.sub_const (c i)).prodMk (sel.comp
    ((idx.comp b).prodMk (((measurable_pi_apply (r i)).comp measurable_snd).snd.snd))))

omit [DecidableEq Γ] [Fintype I] [Fintype J] [Fintype Γ] in
lemma limit_read (d : ℝ) (a : J → Γ) (q : J → View) (x : Source Γ) (j : Keys T) :
    view T (limitData T r o c d a q x) j =
      translated (support T c j.1) (frame T c j) (shift d (o j.1) x.1.1) (x.2 (r j.1)).2.2 := by
  simp only [view,limitData,selected,see,shiftList,readPair,translated,frame,add_zero,← add_sub_assoc]
  rfl

omit [Fintype Γ] [DecidableEq Γ] [Fintype I] [Fintype J] in
lemma graph_read {d : ℝ≥0} (hd : 1 < (d:ℝ)) (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (a : J → Γ) (q : J → View) {n : ℕ} (hn : 0 < n) (A : Sample n) (j : Keys T) :
    view T (graphData r o c d z a q n A) j = graphValues d z (fun j : Keys T => r j.1)
      (frame T c) (fun j => o j.1) n A j := by
  rw [graph_values hd z hz _ _ _ hn]
  simp only [← rootArray_map,statistic,Multiset.map_map,view,see_eq,graphData,graphList,frame,Function.comp_def]
  rfl

omit [DecidableEq Γ] [Fintype I] in
lemma law_simple (d : ℝ) {v : Γ → ℂ} (D : Disks) (nr : ∀ i, (v (r i)).im ≠ 0)
    (i : I) : ∀ᵐ x ∂experiment d v D, Function.Injective (selected T r o c d x i).2.1 := by
  have p : ∀ᵐ w ∂(joint (Limit.symmetry_cases (v (r i))) D : Measure Window),
      ∀ j, Function.Injective (w.2.2 j).2.1 := by
    have h := EdgeMarks.simple D
    have e : (joint (Limit.symmetry_cases (v (r i))) D).map (fun x => x.2.2) = circularLaw D := by
      have b : symmetry (v (r i)) = complexNoise := by simp [symmetry,nr i]
      exact (show ∀ {N : Noise} (h : N = complexNoise ∨ N = realNoise), N = complexNoise →
        (joint h D).map (fun x => x.2.2) = circularLaw D from
          by rintro N h rfl; exact joint_marks D) _ b
    rw [← e,ProbabilityMeasure.toMeasure_map] at h
    exact ae_of_ae_map measurable_snd.snd.aemeasurable h
  have simple : ∀ᵐ x ∂experiment d v D, ∀ j, Function.Injective ((x.2 (r i)).2.2 j).2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun j => (joint (Limit.symmetry_cases (v j)) D :
      Measure Window)) (r i)).ae p)
  filter_upwards [simple] with x hx
  exact fun _ _ h => hx (index (support T c i) (shift d (o i) x.1.1)) (add_right_cancel h)


/-- Both centerings may occur in the list, each with its own disk
center and radius. A test on the disk is given the positions relative
to its center, and the full normalized overlap matrix. -/
theorem graph_lists {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (D : Disks) (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (nr : ∀ i, (v (r i)).im ≠ 0)
    (clear : ∀ i, ∀ᵐ x ∂experiment d v D, Clear (T i).R (selected T r o c d x i)) :
    TendstoInDistribution (fun n => result T ∘ graphData r o c d z a q n) atTop
      (result T ∘ limitData T r o c d a q) (graphLaw d) (experiment d v D) := by
  refine test_law T (fun _ => .of_discrete) (limit_meas T r o c d a q)
    (ae_all_iff.mpr fun i => (law_simple T r o c d D nr i).and (clear i)) ?_
  intro K _ w
  have h := spatial hd hv distinct z hz lim real D a q ok (fun j => r (w j).1)
    (fun j => nr _) (fun j => frame_cont T c (w j)) (fun j => support T c (w j).1)
    (fun j => frame_spatial T c (w j)) (fun j => o (w j).1)
  have m : Measurable (fun x => ((limitData T r o c d a q x).1,
      fun j => view T (limitData T r o c d a q x) (w j))) :=
    (limit_meas T r o c d a q).fst.prodMk (Measurable.of_eval fun j =>
      ((readPair_cont (w j).2.property.1 0).measurable.comp
      ((measurable_pi_apply (w j).1).comp (limit_meas T r o c d a q).snd)))
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable,m.aemeasurable,?_⟩
  have e : (fun x => ((limitData T r o c d a q x).1,
      fun j => view T (limitData T r o c d a q x) (w j))) =
      (fun x => (fullLimit d a q x,extra d (fun j => r (w j).1) (fun j => frame T c (w j))
        (fun j => support T c (w j).1) (fun j => o (w j).1) x)) :=
    funext fun _ => Prod.ext rfl (funext fun j => limit_read T r o c d a q _ (w j))
  have h2 := h.congr (fun _ => .of_forall fun _ => rfl) (Filter.EventuallyEq.of_eq e.symm)
  refine h2.tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply Subtype.ext
  refine congrArg (fun g => (graphLaw d n).map g) ?_
  exact funext fun x => Prod.ext rfl (funext fun j => (graph_read T r o c hd z hz a q hn x (w j)).symm)

end SparseEdge.Bulk.JointEdge.Disk
