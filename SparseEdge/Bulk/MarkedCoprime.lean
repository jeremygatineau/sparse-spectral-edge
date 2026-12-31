module

public import SparseEdge.Bulk.Marked
public import SparseEdge.Bulk.LineNull
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section


/-! # Generic disjointness of the marked spectrum and the deleted spectrum -/

noncomputable section
open MeasureTheory Matrix Polynomial
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For a distinct diagonal and unit borders a common eigenvalue would force
the first coordinate, then all but one coordinate, then the last one to vanish. -/
theorem marked_diagonal_isCoprime (d : ι → ℂ) (hd : Function.Injective d) :
    IsCoprime (marked 0 1 1 (diagonal d)).charpoly (diagonal d).charpoly := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp only [coe_aeval_eq_eval]
  apply or_iff_not_imp_right.mpr
  simp only [not_ne_iff, charpoly_diagonal, eval_prod, eval_sub, eval_X, eval_C,
    Finset.prod_eq_zero_iff, sub_eq_zero]
  rintro ⟨i, -, rfl⟩ h
  rw [eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨v, hv, he⟩ := h
  rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec,
    marked, fromBlocks_mulVec] at he
  have lo (j : ι) : d i * v (.inr j) = v (.inl ()) + d j * v (.inr j) := by
    simpa [mulVec_diagonal, Matrix.mulVec, dotProduct, diagonal_apply] using
      congrFun he (.inr j)
  have h0 : v (.inl ()) = 0 := by simpa using (lo i).symm
  have hoff (j : ι) (hj : j ≠ i) : v (.inr j) = 0 := by
    have h := lo j
    rw [h0, zero_add, ← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hd.ne hj.symm))
  have hs : ∑ j, v (.inr j) = 0 := by
    simpa [mulVec, dotProduct, h0] using (congrFun he (.inl ())).symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ => hoff j)] at hs
  apply hv
  funext j
  rcases j with (_|j)
  · exact h0
  · exact (eq_or_ne j i).elim (fun hji => hji.symm ▸ hs) (hoff j)

private abbrev BorderEntries (ι : Type) := (ι → ℂ) × (ι → ℂ) × (ι → ι → ℂ)
private abbrev Entry (ι : Type) := ι ⊕ ι ⊕ (ι × ι)

private def entries (u : BorderEntries ι) : Entry ι → ℂ :=
  Sum.elim u.1 (Sum.elim u.2.1 (fun ij => u.2.2 ij.1 ij.2))

omit [Fintype ι] [DecidableEq ι] in
private theorem entries_continuous : Continuous (entries (ι := ι)) := by
  apply continuous_pi
  rintro (i|i|⟨i,j⟩) <;> simp [entries] <;> fun_prop

omit [Fintype ι] [DecidableEq ι] in
private theorem entries_line (p : MvPolynomial (Entry ι) ℂ) (u v : BorderEntries ι) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, MvPolynomial.eval (entries (u + t • v)) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P * (C (entries u i) + X * C (entries v i)), fun t => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hP, eval_mul, eval_add, eval_C, eval_X]
    rcases i with (i|i|⟨i,j⟩) <;> rfl

/-- The universal resultant uses the matrix dimensions as fixed degree bounds. -/
private def borderResultant (ι : Type) [Fintype ι] [DecidableEq ι] :
    MvPolynomial (Entry ι) ℂ :=
  let D : Matrix ι ι (MvPolynomial (Entry ι) ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (.inr (.inr (i,j)))
  let A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (MvPolynomial (Entry ι) ℂ) :=
    Matrix.fromBlocks 0 (Matrix.of fun _ j => MvPolynomial.X (.inl j))
      (Matrix.of fun i _ => MvPolynomial.X (.inr (.inl i))) D
  resultant A.charpoly D.charpoly (Fintype.card (Unit ⊕ ι)) (Fintype.card ι)

private theorem borderResultant_eval (u : BorderEntries ι) :
    MvPolynomial.eval (entries u) (borderResultant ι) =
      resultant (marked 0 u.1 u.2.1 (Matrix.of u.2.2)).charpoly (Matrix.of u.2.2).charpoly := by
  unfold borderResultant
  dsimp only
  rw [← resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim]
  congr 2 <;> ext i j
  · rcases i with (i|i) <;> rcases j with (j|j) <;> simp [entries, marked]
  · simp [entries]

/-- At marked entry zero the two characteristic polynomials are generically coprime. -/
theorem ae_marked_isCoprime (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ᵐ u : (ι → ℂ) × (ι → ℂ) × (ι → ι → ℂ),
      IsCoprime (marked 0 u.1 u.2.1 (Matrix.of u.2.2)).charpoly (Matrix.of u.2.2).charpoly := by
  let d : ι → ℂ := fun i => ((Fintype.equivFin ι i).val : ℂ)
  have hd : Function.Injective d := by
    intro i j h
    exact (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  let w : BorderEntries ι := (1, 1, diagonal d)
  have hw : MvPolynomial.eval (entries w) (borderResultant ι) ≠ 0 := by
    rw [borderResultant_eval]
    exact resultant_ne_zero _ _ (marked_diagonal_isCoprime d hd)
  have : (volume : Measure (ι → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (α := fun _ : ι => ι → ℂ) (fun _ => volume)
  have : ((volume : Measure (ι → ℂ)).prod (volume : Measure (ι → ι → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (BorderEntries ι)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (ι → ℂ))
      ((volume : Measure (ι → ℂ)).prod (volume : Measure (ι → ι → ℂ)))
  have h := ae_ne_of_line_polynomial (volume : Measure (BorderEntries ι))
    ((MvPolynomial.continuous_eval (borderResultant ι)).comp entries_continuous)
    (entries_line (borderResultant ι)) (w := w) hw
  filter_upwards [h] with u hu
  rw [Function.comp_apply, borderResultant_eval, Ne, resultant_eq_zero_iff] at hu
  exact of_not_not fun hn => hu ⟨Or.inr (Matrix.charpoly_monic _).ne_zero, hn⟩

end SparseEdge.Bulk
