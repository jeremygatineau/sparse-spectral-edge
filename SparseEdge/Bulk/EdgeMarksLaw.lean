module

public import SparseEdge.Bulk.EdgeListsNoise
public import SparseEdge.Bulk.EdgeIndependent
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section


/-! # A common law for both centers

Read all windows from one countable family of disks. The disk needed for a
compactly supported test is allowed to depend on the score. Every finite
list of reads uses a single independent sample per direction.
-/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMarks
open Eigen Assembly Limit Limit.WindowPencil EdgeCanonical EdgePositive MicroLaw

/-- The j-th continuity disk contains the closed disk of radius j. -/
structure Disks where
  R : ℕ → ℝ
  margin : ∀ j : ℕ, (j:ℝ) < R j
  clear : ∀ j, Clear (R j)

theorem disks_exist : Nonempty Disks := by
  choose R h c using fun i : ℕ => exists_clear_radius (edgeLaw complexNoise : Measure Configuration) i
  exact ⟨R,h,c⟩

lemma Disks.pos (D : Disks) (j : ℕ) : 0 < D.R j := (Nat.cast_nonneg j).trans_lt (D.margin j)

abbrev Lists := ℕ → ListSpace

def circularLaw (D : Disks) : ProbabilityMeasure Lists :=
  EdgeLists.chosen D.R D.pos D.clear

/-- A translated read leaves the overlap coordinate unchanged. -/
def readPair (f : PairParam → ℝ) (b : ℂ) (x : ListSpace) :=
  ∑ i, ∑ j, f (x.2.1 i+b,x.2.1 j+b,x.2.2 i j)

lemma readPair_cont {f : PairParam → ℝ} (cf : Continuous f) (b : ℂ) : Continuous (readPair f b) :=
  by
    have c (k : ℕ) : Continuous (fun a : (Fin k → ℂ) × (Fin k → Fin k → ℂ) =>
        ∑ i, ∑ j, f (a.1 i+b,a.1 j+b,a.2 i j)) := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      fun_prop
    exact continuous_sigma c

lemma readPair_measurable {f : PairParam → ℝ} (cf : Continuous f) :
    Measurable (Function.uncurry (readPair f)) :=
  measurable_uncurry_of_continuous_of_measurable (fun _ => by unfold readPair; fun_prop)
    (fun b => (readPair_cont cf b).measurable)

def index (S : ℝ) (b : ℂ) := ⌈S+‖b‖⌉₊

def translated (S : ℝ) (f : PairParam → ℝ) (b : ℂ) (x : Lists) :=
  readPair f b (x (index S b))

lemma translated_measurable (S : ℝ) {f : PairParam → ℝ} (cf : Continuous f) :
    Measurable (Function.uncurry (translated S f)) := by
  have sel : Measurable (fun p : ℕ × Lists => p.2 p.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  have i : Measurable (index S) := by unfold index; exact (measurable_const.add measurable_id.norm).nat_ceil
  exact (readPair_measurable cf).comp (measurable_fst.prodMk
    (sel.comp ((i.comp measurable_fst).prodMk measurable_snd)))

/-- The reading disk depends only on the two spatial supports. -/
def Spatial (f : PairParam → ℝ) (S : ℝ) : Prop :=
  ∀ x y z : ℂ, f (x,y,z) ≠ 0 → ‖x‖ ≤ S ∧ ‖y‖ ≤ S

lemma spatial_of {f : PairParam → ℝ} {S : ℝ} (h : tsupport f ⊆ closedBall 0 S) :
    Spatial f S := by
  intro x y z p
  have t := mem_closedBall_zero_iff.mp (h (subset_tsupport _ (show (x,y,z) ∈ Function.support f from p)))
  exact ⟨(norm_fst_le _).trans t,(norm_fst_le _).trans ((norm_snd_le _).trans t)⟩

lemma translated_eq (D : Disks) {f : PairParam → ℝ} {S : ℝ}
    (out : Spatial f S) (b : ℂ) (m : ℕ) (g : Index m → ℝ) :
    translated S f b (EdgeLists.lists D.R m g) = pairs f 1 b 1 (window m g) := by
  let R := D.R (index S b)
  have hR : S+‖b‖ ≤ R := (Nat.le_ceil _).trans (D.margin _).le
  have e (x y z : ℂ) (h : R < ‖x‖ ∨ R < ‖y‖) : f (1*x+b,1*y+b,1*z) = 0 := by
    by_contra bad
    have t := out _ _ _ bad
    simp only [one_mul] at t
    have a (u : ℂ) (hu : ‖u+b‖ ≤ S) : ‖u‖ ≤ R := by
      have := norm_sub_norm_le u (-b)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    exact h.elim (fun r => r.not_ge (a x t.1))
      (fun r => r.not_ge (a y t.2))
  rw [pairs_inside _ _ (diskList_eq R (window m g)) e]
  simp only [one_mul]
  rfl

open EdgeIndependent
variable {Γ I : Type*} [Fintype Γ] [Fintype I]

abbrev copies (Γ : Type*) [Fintype Γ] (D : Disks) :=
  Measure.pi fun _ : Γ => (circularLaw D : Measure Lists)

def output (d : ℝ) (r : I → Γ) (f : I → TestFn) (S : I → ℝ) (own : I → Bool)
    (x : Score × (Γ → Lists)) : Score × (I → ℝ) :=
  (x.1, fun i => translated (S i) (f i) (shift d (own i) x.1.1) (x.2 (r i)))

omit [Fintype Γ] [Fintype I] in
lemma measurable_output (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (own : I → Bool) : Measurable (output d r f S own) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => (translated_measurable (S i) (cf i)).comp
    (f := fun x : Score × (Γ → Lists) => (shift d (own i) x.1.1, x.2 (r i))) ?_)
  unfold shift
  split <;> fun_prop

variable (D : Disks) (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i))
  (own : I → Bool) (F : Score × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)
include cf sf out hF

theorem conditional (y : Score) :
    limitMean d r f own F y =
      ∫ u, F (output d r f S own (y,u)) ∂copies Γ D := by
  obtain ⟨s,hs,lim⟩ := EdgeLists.chosen_subseq D.R D.pos D.clear
  let phi (x : Lists) (i : I) := translated (S i) (f i) (shift d (own i) y.1) x
  have c : Continuous phi := continuous_pi fun i =>
    (readPair_cont (cf i) _).comp (continuous_apply _)
  have v := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim c
  have t := ((ProbabilityMeasure.continuous_pi (α := fun _ : Γ => I → ℝ)).tendsto _).comp
    (tendsto_pi_nhds.2 fun _ => v)
  let G : (Γ → I → ℝ) →ᵇ ℝ := F.compContinuous ⟨fun x => (y,fun i => x (r i) i),by fun_prop⟩
  have tz := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t G
  have tv : Tendsto (fun n => ∫ x, G x ∂Measure.pi
        (fun _ : Γ => (EdgeLists.joint D.R (s n) : Measure Lists).map phi)) atTop
      (𝓝 (∫ x, G x ∂Measure.pi (fun _ : Γ => (circularLaw D : Measure Lists).map phi))) := tz
  rw [pi_mean _ (fun _ => c.measurable)] at tv
  refine tendsto_nhds_unique ((fixed d r cf sf own F hF y).comp hs.tendsto_atTop) (tv.congr fun n => ?_)
  have e : (EdgeLists.joint D.R (s n) : Measure Lists).map phi =
      (law (s n)).map (phi ∘ EdgeLists.lists D.R (s n)) :=
    Measure.map_map c.measurable (EdgeLists.measurable_lists _ _)
  simp only [e, Function.comp_apply]
  rw [pi_mean _ (fun _ => c.measurable.comp (EdgeLists.measurable_lists _ _))]
  unfold EdgeIndependent.mean
  refine integral_congr_ae (.of_forall fun g => congrArg F (Prod.ext rfl (funext fun i => ?_)))
  exact translated_eq D (out i) _ _ _

theorem target_eq :
    target d r f own F = ∫ x, F (output d r f S own x)
      ∂(gaussPair (1/(d-1)) (1/√d)).prod (copies Γ D) := by
  rw [integral_prod (fun x => F (output d r f S own x)) (.of_bound (F.continuous.measurable.comp
    (measurable_output d r cf S own)).aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))]
  exact integral_congr_ae (.of_forall (conditional D d r cf sf S out own F hF))

end SparseEdge.Bulk.EdgeMarks
