module

public import SparseEdge.Bulk.Basic
public import SparseEdge.Bulk.BonferroniOrdered

@[expose] public section


/-! # A measurable array of eigenvalues, with multiplicities

No eigenbasis is chosen. The enumeration by a Borel code of the plane
already used for finite configurations also works for repeated roots. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal
namespace SparseEdge.Bulk
open Assembly Limit Eigen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The j-th occurrence in the Borel ordering. -/
def rootArray (A : Matrix ι ι ℂ) (j : Fin (Fintype.card ι)) : ℂ :=
  pick Set.univ 0 j.val (eigenvalues A)

theorem measurable_rootArray (j : Fin (Fintype.card ι)) :
    Measurable fun A : Matrix ι ι ℂ => rootArray A j := by
  refine measurable_pick (X := eigenvalues) ?_ MeasurableSet.univ _ _
  intro f tf
  simpa only [pencilZeros, inv_one, one_smul, eigenvalues, statistic] using
    (measurable_zeros (Q := fun A : Matrix ι ι ℂ => A) measurable_id one_ne_zero tf)

lemma card_eigenvalues (A : Matrix ι ι ℂ) : (eigenvalues A).card = Fintype.card ι := by
  rw [eigenvalues, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]

private lemma count_stat (z : ℂ) (X : Multiset ℂ) :
    (X.count z : ℝ) = statistic (fun w => if w = z then 1 else 0) X := by
  induction X using Multiset.induction with
  | empty => simp [statistic]
  | cons x X ih =>
    by_cases eq : x = z <;> simp [Multiset.count_cons, eq, eq_comm, ih, statistic, add_comm] at *

/-- Reassembling the labelled points gives the entire multiset. -/
theorem rootArray_map (A : Matrix ι ι ℂ) :
    (univ : Finset (Fin (Fintype.card ι))).val.map (rootArray A) = eigenvalues A := by
  apply Multiset.ext.mpr
  intro z
  apply Nat.cast_injective (R := ℝ)
  rw [count_stat, count_stat]
  let g : ℂ → ℝ := fun w => if w = z then 1 else 0
  have e := sum_pick Set.univ 0 g (eigenvalues A)
  have h : number Set.univ (eigenvalues A) = Fintype.card ι := by
    simp [number, codes, card_eigenvalues]
  rw [h, Set.indicator_univ, ← Fin.sum_univ_eq_sum_range] at e
  simpa only [statistic, Multiset.map_map, Finset.sum, Function.comp_def, rootArray, g] using! e

/-- Measurability for a weight depending on both the matrix and a marked eigenvalue. -/
theorem measurable_marked_sum {F : Matrix ι ι ℂ → ℂ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) :
    Measurable fun A : ι → ι → ℂ =>
      (((Matrix.of A).charpoly.roots).map (F (Matrix.of A))).sum := by
  change Measurable fun A : ι → ι → ℂ => ((eigenvalues (Matrix.of A)).map (F (Matrix.of A))).sum
  simp only [← rootArray_map, Multiset.map_map]
  change Measurable fun A : ι → ι → ℂ => ∑ j, F (Matrix.of A) (rootArray (Matrix.of A) j)
  have hm : Measurable fun A : ι → ι → ℂ => Matrix.of A := by
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact Finset.measurable_sum _ fun j _ => hf.comp (hm.prodMk ((measurable_rootArray j).comp hm))

end SparseEdge.Bulk
