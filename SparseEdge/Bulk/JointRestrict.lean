module

public import SparseEdge.Bulk.EdgeSpatial

@[expose] public section


/-! # Restrict a labelled family to a disk, keeping both mark indices -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge.Disk
open Limit.WindowPencil EdgeIndependent EdgeMarks EdgePositive
open scoped EdgePositive

structure Test where
  R : ℝ
  pos : 0 < R
  g : MarkFamily
  cont : ∀ k, Continuous (g k)
  sym : SymmetricMarks g
  bounded : ∃ C : ℝ, ∀ k x, |g k x| ≤ C

def keep (R : ℝ) {k : ℕ} (p : Fin k → ℂ) := Finset.univ.filter fun i => ‖p i‖ ≤ R

def Test.part (T : Test) {k : ℕ} (s : Finset (Fin k))
    (x : (Fin k → ℂ) × (Fin k → Fin k → ℂ)) :=
  let e := (Fintype.equivFin ↥s).symm
  T.g _ (fun i => x.1 (e i),fun i j => x.2 (e i) (e j))

def Test.eval (T : Test) (x : ListSpace) := T.part (keep T.R x.2.1) x.2

lemma Test.measurable (T : Test) : Measurable T.eval := by
  intro s hs
  have e : T.eval ⁻¹' s = ⋃ k : ℕ, Sigma.mk k '' ((T.eval ∘ Sigma.mk k) ⁻¹' s) := by
    ext ⟨k,x⟩
    exact ⟨fun h => mem_iUnion.mpr ⟨k,x,h,rfl⟩,fun h => by obtain ⟨_,_,u,eq⟩ := mem_iUnion.mp h; rw [← eq]; exact u⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr ?_
  suffices h : Measurable (T.eval ∘ Sigma.mk k) from h hs
  change Measurable (fun x : (Fin k → ℂ) × (Fin k → Fin k → ℂ) => T.part (keep T.R x.1) x)
  let W := (Fin k → ℂ) × (Fin k → Fin k → ℂ)
  let : MeasurableSpace (Finset (Fin k)) := ⊤
  have : MeasurableSingletonClass (Finset (Fin k)) := ⟨by intro i; trivial⟩
  have m : Measurable fun x : W => keep T.R x.1 := by
    refine measurable_to_countable' fun s => ?_
    have e : (fun x : W => keep T.R x.1) ⁻¹' {s} = ⋂ i : Fin k, {x : W | ‖x.1 i‖ ≤ T.R ↔ i ∈ s} := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Finset.ext_iff,keep,Finset.mem_filter,Finset.mem_univ,
        true_and,mem_iInter,mem_ofPred_eq]
    rw [e]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i ∈ s
    · simpa only [h,iff_true] using (show MeasurableSet {x : W | ‖x.1 i‖ ≤ T.R} from
        measurableSet_le ((measurable_pi_apply i).comp measurable_fst).norm measurable_const)
    simp only [h,iff_false]
    exact (measurableSet_le (((measurable_pi_apply i).comp measurable_fst).norm : Measurable fun x : W => ‖x.1 i‖) (measurable_const (a := T.R))).compl
  have u : Measurable (fun p : Finset (Fin k) × W => T.part p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro s
    unfold Test.part
    dsimp only
    refine (T.cont _).measurable.comp (f := fun x : W => (fun i => x.1 ((Fintype.equivFin ↥s).symm i), fun i j => x.2 ((Fintype.equivFin ↥s).symm i) ((Fintype.equivFin ↥s).symm j))) ?_
    unfold W
    fun_prop
  exact u.comp (m.prodMk measurable_id)

lemma Test.eval_eq (T : Test) (x : ListSpace) {k : ℕ} (e : Fin k ≃ ↥(keep T.R x.2.1)) :
    T.eval x = T.g k (fun i => x.2.1 (e i),fun i j => x.2.2 (e i) (e j)) := by
  have k0 : k = Fintype.card ↥(keep T.R x.2.1) := (Fintype.card_fin k).symm.trans (Fintype.card_congr e)
  subst k
  let a := Fintype.equivFin ↥(keep T.R x.2.1)
  have h := T.sym _ (a.symm.trans e.symm) (fun i => x.2.1 (e i)) (fun i j => x.2.2 (e i) (e j))
  simpa only [Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using! h

def shiftList (b : ℂ) (x : ListSpace) : ListSpace :=
  ⟨x.1,(fun i => x.2.1 i+b,x.2.2)⟩

lemma shift_meas : Measurable (Function.uncurry shiftList) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro l
    exact continuous_sigmaMk.comp (by fun_prop)
  intro b
  exact (continuous_sigma (fun k => continuous_sigmaMk.comp (by dsimp; fun_prop)) :
    Continuous (shiftList b)).measurable


abbrev Probe (R : ℝ) := {f : TestFn // Continuous f ∧ Spatial f (R+1)}
def see (x : ListSpace) {R : ℝ} (f : Probe R) := readPair f.1 0 x

lemma see_eq (x : ListSpace) {R : ℝ} (f : Probe R) :
    see x f = ∑ i, ∑ j, f.val (x.2.1 i,x.2.1 j,x.2.2 i j) := by simp [see,readPair]

lemma see_le (x : ListSpace) {R : ℝ} {f : Probe R} (nn : ∀ p, 0 ≤ f.val p) (i j : Fin x.1) :
    f.val (x.2.1 i,x.2.1 j,x.2.2 i j) ≤ see x f := by
  rw [see_eq]
  exact (Finset.single_le_sum (f := fun k => f.val (x.2.1 i,x.2.1 k,x.2.2 i k))
    (fun _ _ => nn _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, f.val (x.2.1 i,x.2.1 k,x.2.2 i k)) (fun _ _ => Finset.sum_nonneg fun _ _ => nn _) (Finset.mem_univ i))

lemma keep_iff {k : ℕ} {p : Fin k → ℂ} {i : Fin k} {R : ℝ} :
    i ∈ keep R p ↔ ‖p i‖ ≤ R := by simp [keep]

end SparseEdge.Bulk.JointEdge.Disk
