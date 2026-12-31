module

public import SparseEdge.Limit.Window
public import SparseEdge.Limit.Enumerate
public import SparseEdge.Eigen.SplitError

@[expose] public section


open MeasureTheory Set Matrix Metric
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {R : ℝ}

/-- The Borel order counts repeated roots as separate occurrences. -/
def diskSize (R : ℝ) (A : WindowPencil) := number (closedBall 0 R) A.roots

def diskList (R : ℝ) (A : WindowPencil) (k : ℕ) (i : Fin k) :=
  pick (closedBall 0 R) 0 i.val A.roots

lemma diskList_eq (R : ℝ) (A : WindowPencil) :
    A.inside R = Finset.univ.val.map (diskList R A (diskSize R A)) := by
  classical
  let S := closedBall (0:ℂ) R
  let L := codes S A.roots
  have h : diskList R A (diskSize R A) = fun i : Fin L.length => code.symm L[i.val] := by
    funext i
    exact congrArg code.symm (List.getD_eq_getElem L (code 0) i.isLt)
  rw [h]
  change A.inside R = (Finset.univ : Finset (Fin L.length)).val.map (fun i => code.symm L[i.val])
  rw [Fin.univ_val_map, List.ofFn_getElem_eq_map]
  change A.inside R = Multiset.map code.symm (↑(codes S A.roots) : Multiset ℝ)
  rw [codes, Multiset.sort_eq, Multiset.map_map]
  simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply, Multiset.map_id']
  unfold inside localRoots roots S
  simp only [mem_closedBall_zero_iff]

lemma disk_permutation {u v : Fin k → ℂ} (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ e : Equiv.Perm (Fin k), v ∘ e = u := by
  classical
  have c (z : ℂ) : Fintype.card {i // u i = z} = Fintype.card {i // v i = z} := by
    have t := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at t
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm, Finset.card, Finset.filter_val] using t
  let e (z) := Fintype.equivOfCardEq (c z)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

variable {Q : Ω → Matrix (Fin n) (Fin n) ℂ} {l : Ω → ℂ}

lemma measurable_roots (mQ : Measurable Q) (ml : Measurable l) (f : ℂ → ℝ) (tf : Test f) :
    Measurable fun ω => statistic f (WindowPencil.mk n (Q ω) (l ω)).roots := by
  simpa only [roots, statistic, pencilZeros, inv_one, one_smul] using
    (Eigen.measurable_zeros (Q := fun ω => (l ω)⁻¹ • Q ω) (ml.inv.smul mQ) (one_ne_zero : (1:ℂ) ≠ 0) tf)

lemma measurable_diskSize (R : ℝ) (mQ : Measurable Q) (ml : Measurable l) :
    Measurable fun ω => diskSize R ⟨n,Q ω,l ω⟩ :=
  measurable_number (S := closedBall (0:ℂ) R) (measurable_roots mQ ml) measurableSet_closedBall

lemma measurable_diskList (R : ℝ) (mQ : Measurable Q) (ml : Measurable l) (k : ℕ) :
    Measurable fun ω => diskList R ⟨n,Q ω,l ω⟩ k :=
  measurable_pi_iff.mpr fun i => measurable_pick (S := closedBall (0:ℂ) R) (measurable_roots mQ ml) measurableSet_closedBall 0 i.val

lemma measurable_mark (mQ : Measurable Q) (ml : Measurable l) {x y : Ω → ℂ}
    (mx : Measurable x) (my : Measurable y) :
    Measurable fun ω => (WindowPencil.mk n (Q ω) (l ω)).mark (x ω) (y ω) := by
  have p {z : Ω → ℂ} (mz : Measurable z) : Measurable fun ω => projector (Q ω) (l ω) (z ω) := by
    have a := continuous_id.matrix_adjugate.measurable.comp
      (mQ.sub ((ml.mul mz).smul (measurable_const (a := (1 : Matrix (Fin n) (Fin n) ℂ)))))
    exact (continuous_id.matrix_trace.measurable.comp a).inv.smul a
  exact (continuous_id.matrix_trace.measurable.comp ((p mx).mul
    (continuous_id.matrix_conjTranspose.measurable.comp (p my)))).div
      (ml.mul (Complex.continuous_conj.measurable.comp ml))
end SparseEdge.Limit.WindowPencil
