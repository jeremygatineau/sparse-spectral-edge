module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import SparseEdge.Giant.Component
public import SparseEdge.Perron.Statement

@[expose] public section


/-! # The eigenvalues of the adjacency matrix above modulus one

Order vertices by the number of their predecessors, including themselves.
An edge between equal levels stays inside a strong component. Erasing edges
between levels therefore leaves all diagonal blocks unchanged and separates
the union of the components with more edges than vertices from the rest. -/

open Finset Matrix
noncomputable section
namespace SparseEdge.Giant
open Walks Perron

variable {n : ℕ} (A : Sample n)

open Classical in
private def predSet (i : Fin n) : Finset (Fin n) := {j | Reach A j i}

private def level (i : Fin n) : ℕ := #(predSet A i)

private lemma pred_subset {i j : Fin n} (h : A i j) : predSet A i ⊆ predSet A j := by
  intro k hk
  simp only [predSet, mem_filter_univ] at hk ⊢
  exact hk.trans (.edge h)

private lemma same_level {i j : Fin n} (h : A i j) (e : level A i = level A j) : Same A i j := by
  have eq := eq_of_subset_of_card_le (pred_subset A h) e.ge
  have hj : j ∈ predSet A i := by rw [eq]; simp [predSet, Reach.refl]
  exact ⟨.edge h, by simpa [predSet] using hj⟩

private def diagonalPart (i j : Fin n) : ℂ :=
  if level A i = level A j then cx (adjacency A) i j else 0

private lemma diagonal_nonzero {i j : Fin n} (h : diagonalPart A i j ≠ 0) :
    A i j ∧ Same A i j := by
  have e : level A i = level A j := by by_contra c; simp [diagonalPart,c] at h
  have a : A i j := by by_contra c; simp [diagonalPart, adjacency, cx, c] at h
  exact ⟨a,same_level A a e⟩

/-- Deleting inter-level edges preserves the characteristic polynomial on
every principal submatrix, even when the set intersects several levels. -/
private lemma diagonal_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Fin n) :
    ((cx (adjacency A)).submatrix f f).charpoly =
      ((of (diagonalPart A)).submatrix f f).charpoly := by
  have h : (cx (adjacency A)).BlockTriangular (level A) := by
    intro i j lt
    have a : ¬ A i j := fun e => lt.not_ge (card_le_card (pred_subset A e))
    simp [cx, adjacency, a]
  have k : (of (diagonalPart A)).BlockTriangular (level A) := by
    intro i j lt
    simp [diagonalPart, lt.ne']
  rw [(h.submatrix (f := f)).charpoly, (k.submatrix (f := f)).charpoly]
  refine prod_congr rfl fun a _ => congrArg Matrix.charpoly ?_
  ext i j : 1
  have e : level A (f i) = level A (f j) := i.property.trans j.property.symm
  exact (ite_eq_left e).symm

private lemma split_poly {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (p : ι → Prop) [DecidablePred p] (h : ∀ i, ¬ p i → ∀ j, p j → M i j = 0) :
    M.charpoly = (M.toSquareBlockProp p).charpoly * (M.toSquareBlockProp fun i => ¬ p i).charpoly := by
  have eq (q : ι → Prop) [DecidablePred q] : (M.toSquareBlockProp q).charmatrix = M.charmatrix.toSquareBlockProp q := by
    ext i j : 1
    simp [charmatrix_apply, toSquareBlockProp_def, diagonal_apply, Subtype.ext_iff]
  unfold Matrix.charpoly
  rw [eq, eq]
  refine twoBlockTriangular_det _ p fun i hi j hj => ?_
  have ne : i ≠ j := by rintro rfl; contradiction
  simp [ne, h i hi j hj]

private def remainder := (of (diagonalPart A)).toSquareBlockProp fun i => i ∉ giant A

private lemma part_poly (G : Finset (Fin n)) :
    ((of (diagonalPart A)).toSquareBlockProp fun i => i ∈ G).charpoly =
      (cx (adjacency (part A G))).charpoly := by
  let e : {i // i ∈ G} ≃ Fin #G := (G.orderIsoOfFin rfl).toEquiv.symm
  let B := (cx (adjacency A)).toSquareBlockProp fun i => i ∈ G
  have part_eq : reindex e e B = cx (adjacency (part A G)) := by
    ext i j : 1
    rfl
  refine Eq.trans (diagonal_charpoly A (fun i : {i // i ∈ G} => i.val)).symm ?_
  exact (Matrix.charpoly_reindex e B).symm.trans (congrArg Matrix.charpoly part_eq)

-- A block indexed by a finset can have a different enumeration from the
-- same block viewed as a subtype of a finite type.
private lemma charpoly_enum {ι : Type*} (M : Matrix ι ι ℂ)
    (d e : DecidableEq ι) (s t : Fintype ι) :
    @Matrix.charpoly ℂ _ ι d s M = @Matrix.charpoly ℂ _ ι e t M := by
  rw [Subsingleton.elim d e, Subsingleton.elim s t]

private lemma factor_poly_of (G : Finset (Fin n))
    (closed : ∀ i, i ∉ G → ∀ j, j ∈ G → diagonalPart A i j = 0) :
    (cx (adjacency A)).charpoly = (cx (adjacency (part A G))).charpoly *
      ((of (diagonalPart A)).toSquareBlockProp fun i => i ∉ G).charpoly := by
  have h := split_poly (of (diagonalPart A)) (fun i => i ∈ G) closed
  rw [← part_poly A G]
  have diag := diagonal_charpoly A id
  rw [submatrix_id_id, submatrix_id_id] at diag
  rw [diag]
  refine h.trans (congrArg₂ (· * ·) ?_ ?_)
  · exact charpoly_enum _ _ _ _ _
  · exact charpoly_enum _ _ _ _ _

/-- The complementary diagonal blocks give a factor of the raw characteristic polynomial. -/
private lemma factor_poly : (cx (adjacency A)).charpoly =
    (cx (adjacency (part A (giant A)))).charpoly * (remainder A).charpoly := by
  refine factor_poly_of A (giant A) fun i hi j hj => ?_
  by_contra ne
  have same := (diagonal_nonzero A ne).2
  rw [giant, mem_filter_univ, branching_iff] at hj
  obtain ⟨u, hu, b⟩ := hj
  exact hi (mem_filter.2 ⟨mem_univ _, (branching_iff i).mpr ⟨u, same.trans hu,b⟩⟩)

private lemma row_le_one (i : {i // i ∉ giant A}) : ∑ j, ‖remainder A i j‖ ≤ 1 := by
  by_cases e : ∃ j, remainder A i j ≠ 0
  · obtain ⟨j,hj⟩ := e
    rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro k _ hkj
      apply norm_eq_zero.mpr
      by_contra hk
      obtain ⟨a,sa⟩ := diagonal_nonzero A (i := i.val) (j := j.val) hj
      obtain ⟨b,sb⟩ := diagonal_nonzero A (i := i.val) (j := k.val) hk
      have br : Branching A i.val := ⟨k.val,j.val,fun e => hkj (Subtype.ext e),b,a,sb.2,sa.2⟩
      exact i.property (mem_filter.2 ⟨mem_univ _, (branching_iff _).mpr
        ⟨i.val, ⟨.refl _ _,.refl _ _⟩,br⟩⟩))]
    change ‖diagonalPart A i j‖ ≤ 1
    unfold diagonalPart
    split_ifs <;> simp [cx, adjacency]
    split <;> simp
  · push Not at e
    simp [e]

private lemma remainder_not_root {z : ℂ} (hz : 1 < ‖z‖) : ¬ (remainder A).charpoly.IsRoot z := by
  intro root
  have eig : Module.End.HasEigenvalue (remainder A).toLin' z := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball eig
  rw [mem_closedBall_iff_norm] at hi
  apply hz.not_ge
  calc
    ‖z‖ ≤ ‖z - remainder A i i‖ + ‖remainder A i i‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add_left hi _
    _ = ∑ j, ‖remainder A i j‖ := sum_erase_add _ _ (mem_univ i)
    _ ≤ 1 := row_le_one A i

/-- For every graph, including an empty selected
block, each eigenvalue outside the closed unit disk has exactly the same
algebraic multiplicity in A and in the induced matrix A[H,H]. -/
theorem giant_rootMultiplicity {z : ℂ} (hz : 1 < ‖z‖) :
    (cx (adjacency A)).charpoly.rootMultiplicity z =
      (cx (adjacency (part A (giant A)))).charpoly.rootMultiplicity z := by
  rw [factor_poly, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    Polynomial.rootMultiplicity_eq_zero (remainder_not_root A hz), add_zero]

/-- The same identity as equality of the two filtered multisets of roots. -/
theorem giant_spectrum :
    (cx (adjacency A)).charpoly.roots.filter (fun z => 1 < ‖z‖) =
      (cx (adjacency (part A (giant A)))).charpoly.roots.filter (fun z => 1 < ‖z‖) := by
  classical
  refine Multiset.ext.2 fun z => ?_
  rw [Multiset.count_filter, Multiset.count_filter, Polynomial.count_roots, Polynomial.count_roots]
  split
  · exact giant_rootMultiplicity A (by assumption)
  · rfl

end SparseEdge.Giant
