module

public import SparseEdge.Bulk.OverlapDefs
public import SparseEdge.Bulk.EdgeListsNoise

@[expose] public section


/-! # Algebra of the diagonal overlap of a triangular matrix

At a simple zero z the projector of the triangular matrix with first row
(z,r) and lower block D is the product of the column (1,0) and the row
(1,r(z-D)⁻¹). Overlap and excess transform as expected under unitary
conjugation, reindexing and scaling. -/

noncomputable section
open MeasureTheory Matrix Finset
namespace SparseEdge.Bulk.Overlap
open Assembly Eigen EdgeCanonical MicroLaw

section algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_excess (l : ℂ) :
    Measurable fun p : Matrix ι ι ℂ × (ι → ℂ) => excess p.1 p.2 l := by
  have c : Continuous fun A : Matrix ι ι ℂ => l • (1 : Matrix ι ι ℂ) - A := by fun_prop
  have m : Measurable fun A : Matrix ι ι ℂ => (l • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact c.matrix_det.measurable.inv.smul c.matrix_adjugate.measurable
  have e (i j : ι) : Measurable fun p : Matrix ι ι ℂ × (ι → ℂ) => (l • (1 : Matrix ι ι ℂ) - p.1)⁻¹ i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (m.comp measurable_fst))
  unfold excess vecMul dotProduct
  exact measurable_const.add (Finset.measurable_sum _ fun j _ => ((Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).mul (e i j)).norm.pow_const 2))

theorem measurable_overlap :
    Measurable fun p : Matrix ι ι ℂ × ℂ => (overlap p.1 1 p.2 p.2).re := by
  have c : Continuous fun p : Matrix ι ι ℂ × ℂ => pencil p.1 1 p.2 := by unfold pencil; fun_prop
  have p : Measurable fun p : Matrix ι ι ℂ × ℂ => projector p.1 1 p.2 :=
    c.matrix_adjugate.matrix_trace.measurable.inv.smul c.matrix_adjugate.measurable
  have t : Continuous fun P : Matrix ι ι ℂ => (P * Pᴴ).trace.re := by fun_prop
  exact t.measurable.comp p

theorem excess_unitary (U A : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (s : ι → ℂ) (l : ℂ) :
    excess (U * A * Uᴴ) s l = excess A (s ᵥ* U) l := by
  have hv := mul_eq_one_comm.mp hu
  have e : l • (1 : Matrix ι ι ℂ) - U * A * Uᴴ = U * (l • 1 - A) * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv]
  have n (v : ι → ℂ) : ((∑ j, ‖v j‖^2 : ℝ) : ℂ) = v ⬝ᵥ star v := by
    simp [dotProduct, Complex.mul_conj']
  unfold excess
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hu, inv_eq_left_inv hv,
    ← Matrix.mul_assoc, ← vecMul_vecMul, ← vecMul_vecMul]
  refine congrArg (1 + ·) (Complex.ofReal_injective ?_)
  rw [n, n, star_vecMul, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]

theorem excess_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ)
    (s : ι → ℂ) (l : ℂ) : excess (A.submatrix e e) s l = excess A (s ∘ e.symm) l := by
  have h : l • (1 : Matrix ι ι ℂ) - A.submatrix e e = (l • (1 : Matrix κ κ ℂ) - A).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  unfold excess
  rw [h, inv_submatrix_equiv, submatrix_vecMul_equiv]
  exact congrArg (1 + ·) (e.sum_comp fun j => ‖((s ∘ e.symm) ᵥ* (l • (1 : Matrix κ κ ℂ) - A)⁻¹) j‖^2)

private lemma resolvent_unit {D : Matrix ι ι ℂ} {l : ℂ} (hd : D.charpoly.eval l ≠ 0) :
    IsUnit (l • (1 : Matrix ι ι ℂ) - D).det := by
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hd
  exact isUnit_iff_ne_zero.mpr hd

/-- One step of the recursion, before using the Gaussian law of r and t. -/
theorem excess_step (u l : ℂ) (r t : ι → ℂ) (s : ℂ) (D : Matrix ι ι ℂ) (h : l ≠ u)
    (hd : D.charpoly.eval l ≠ 0) :
    excess (marked u r 0 D) (Sum.elim (fun _ => s) t) l =
      ‖s / (l-u)‖^2 + excess D ((s / (l-u)) • r + t) l := by
  have ha := sub_ne_zero.mpr h
  have hE := resolvent_unit hd
  let M := l • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) - marked u r 0 D
  have e : M = marked (l-u) (-r) 0 (l • 1 - D) := by
    ext (i|i) (j|j) <;> simp [M, marked, Matrix.one_apply]
  have z : (Matrix.of fun (i : ι) (_ : Unit) => (0 : ι → ℂ) i) = 0 := rfl
  have hM : IsUnit M.det := by
    rw [e, marked, z, det_fromBlocks_zero₂₁]
    simpa using ⟨ha, hE.ne_zero⟩
  let v := ((s / (l-u)) • r + t) ᵥ* (l • (1 : Matrix ι ι ℂ) - D)⁻¹
  have hv : v ᵥ* (l • (1 : Matrix ι ι ℂ) - D) = (s / (l-u)) • r + t := by
    rw [vecMul_vecMul, nonsing_inv_mul _ hE, vecMul_one]
  have k : Sum.elim (fun _ : Unit => s) t = Sum.elim (fun _ => s / (l-u)) v ᵥ* M := by
    rw [e, marked, z, vecMul_fromBlocks]
    ext (i|i)
    · simp [vecMul, dotProduct, ha]
    · have := congrFun hv i
      simp only [Sum.elim_inr, Pi.add_apply, Function.comp_def]
      change _ = _ + (v ᵥ* (l • (1 : Matrix ι ι ℂ) - D)) i
      rw [this]
      simp [vecMul, dotProduct]
  have q : Sum.elim (fun _ : Unit => s) t ᵥ* M⁻¹ = Sum.elim (fun _ => s / (l-u)) v := by
    rw [k, vecMul_vecMul, mul_nonsing_inv _ hM, vecMul_one]
  unfold excess
  change 1 + ∑ j, ‖(Sum.elim (fun _ : Unit => s) t ᵥ* M⁻¹) j‖^2 = _ + (1 + ∑ j, ‖v j‖^2)
  rw [q, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
  ring

theorem projector_triangular (z : ℂ) (r : ι → ℂ) (D : Matrix ι ι ℂ) (hd : D.charpoly.eval z ≠ 0) :
    projector (marked z r 0 D) 1 z = vecMulVec (Sum.elim (1 : Unit → ℂ) 0)
      (Sum.elim (1 : Unit → ℂ) (r ᵥ* (z • (1 : Matrix ι ι ℂ) - D)⁻¹)) := by
  have hE := resolvent_unit hd
  let E := z • (1 : Matrix ι ι ℂ) - D
  let A := pencil (marked z r 0 D) 1 z
  let X := A.adjugate
  have e : A = marked 0 r 0 (-E) := by
    ext (i|i) (j|j) <;> simp [A, E, pencil, marked, Matrix.one_apply]
  have hn : IsUnit (-E).det := by rw [det_neg]; exact (isUnit_one.neg.pow _).mul hE
  have z0 : (Matrix.of fun (i : ι) (_ : Unit) => (0 : ι → ℂ) i) = 0 := rfl
  have d : A.det = 0 := by rw [e, marked, z0, det_fromBlocks_zero₂₁]; simp
  have a : X (.inl ()) (.inl ()) = (-E).det := by
    have f : A.updateRow (.inl ()) (Pi.single (.inl ()) 1) = fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (-E) := by
      rw [e]
      ext (i|i) (j|j) <;> simp [marked, updateRow_apply]
    rw [show X = A.adjugate from rfl, adjugate_apply, f, det_fromBlocks_zero₂₁, det_one, one_mul]
  have low (j) : (fun i => X (.inr i) j) = 0 := by
    have h : (-E) *ᵥ (fun i => X (.inr i) j) = 0 := by
      ext i
      have := congrFun (congrFun (mul_adjugate A) (.inr i)) j
      rw [d, zero_smul, Matrix.mul_apply, Fintype.sum_sum_type] at this
      simp only [show ∀ k, A (.inr i) (.inl k) = 0 from fun k => by rw [e]; rfl,
        show ∀ k, A (.inr i) (.inr k) = (-E) i k from fun k => by rw [e]; rfl, zero_mul,
        sum_const_zero, zero_add] at this
      exact this
    rw [← one_mulVec (fun i => X (.inr i) j), ← nonsing_inv_mul _ hn, ← mulVec_mulVec, h, mulVec_zero]
  have row : (fun j => X (.inl ()) (.inr j)) = (-E).det • (r ᵥ* E⁻¹) := by
    have h : (fun j => X (.inl ()) (.inr j)) ᵥ* E = (-E).det • r := by
      ext j
      have := congrFun (congrFun (adjugate_mul A) (.inl ())) (.inr j)
      rw [d, zero_smul, Matrix.mul_apply, Fintype.sum_sum_type] at this
      change ∑ _, X _ _ * _ + ∑ i, X _ _ * _ = _ at this
      simp only [univ_unique, sum_singleton, PUnit.default_eq_unit, a] at this
      rw [e] at this
      simp only [marked, fromBlocks_apply₁₂, fromBlocks_apply₂₂, of_apply, Matrix.neg_apply, mul_neg,
        sum_neg_distrib, Matrix.zero_apply] at this
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
      linear_combination -this
    rw [← smul_vecMul, ← h, vecMul_vecMul, mul_nonsing_inv _ hE, vecMul_one]
  have t : X.trace = (-E).det := by
    rw [Matrix.trace, Fintype.sum_sum_type]
    simp only [diag_apply, univ_unique, sum_singleton, PUnit.default_eq_unit, a]
    rw [sum_eq_zero fun i _ => congrFun (low (.inr i)) i, add_zero]
  change X.trace⁻¹ • X = _
  rw [t]
  ext (i|i) (j|j)
  · simp [vecMulVec_apply, a, hn.ne_zero]
  · have := congrFun row j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ hn.ne_zero]
    simp [vecMulVec_apply, E]
  · simp [vecMulVec_apply, show X (.inr i) (.inl j) = 0 from congrFun (low _) i]
  · simp [vecMulVec_apply, show X (.inr i) (.inr j) = 0 from congrFun (low _) i]

theorem overlap_triangular (z : ℂ) (r : ι → ℂ) (D : Matrix ι ι ℂ) (hd : D.charpoly.eval z ≠ 0) :
    (overlap (marked z r 0 D) 1 z z).re = excess D r z := by
  have p := projector_triangular z r D hd
  rw [overlap_product p p]
  simp [excess, dotProduct, Fintype.sum_sum_type, Complex.mul_conj', ← Complex.ofReal_pow]

theorem overlap_unitary (U A : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (z : ℂ) :
    overlap (U * A * Uᴴ) 1 z z = overlap A 1 z z := by
  have hv := mul_eq_one_comm.mp hu
  have e : pencil (U * A * Uᴴ) 1 z = U * pencil A 1 z * Uᴴ := by
    simp only [pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv]
  have a : U.adjugate = U.det • Uᴴ := by
    rw [← Matrix.mul_one U.adjugate, ← hv, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul]
  have b : Uᴴ.adjugate = Uᴴ.det • U := by
    rw [← Matrix.mul_one Uᴴ.adjugate, ← hu, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul]
  have d : U.det * Uᴴ.det = 1 := by rw [← det_mul, hv, det_one]
  have j : (pencil (U * A * Uᴴ) 1 z).adjugate = U * (pencil A 1 z).adjugate * Uᴴ := by
    rw [e, adjugate_mul_distrib, adjugate_mul_distrib, a, b]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, d, one_smul, Matrix.mul_assoc]
  have p : projector (U * A * Uᴴ) 1 z = U * projector A 1 z * Uᴴ := by
    rw [projector, projector, j, trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [overlap, overlap, p]
  calc _ = (U * (projector A 1 z * (Uᴴ * U) * (projector A 1 z)ᴴ) * Uᴴ).trace := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul]

theorem overlap_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ)
    (z : ℂ) : overlap (A.submatrix e e) 1 z z = overlap A 1 z z := by
  have h : pencil (A.submatrix e e) 1 z = (pencil A 1 z).submatrix e e := by
    ext i j; simp [pencil, Matrix.one_apply]
  have t (B : Matrix κ κ ℂ) : (B.submatrix e e).trace = B.trace := e.sum_comp fun i => B i i
  have p : projector (A.submatrix e e) 1 z = (projector A 1 z).submatrix e e := by
    rw [projector, projector, h, adjugate_submatrix_equiv_self, t]; rfl
  rw [overlap, overlap, p, conjTranspose_submatrix, submatrix_mul_equiv, t]
end algebra

/-- The scaling in `EdgeLists.diag` cancels. -/
theorem diag_unscaled {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ) (g : Index m → ℝ) (i : Fin m) :
    EdgeLists.diag z g i = (overlap (complexNoise.mat (-g)) 1 (z i) (z i)).re := by
  have hs : (((√m)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (show (√m : ℝ) ≠ 0 by positivity)
  have e : pencil ((((√m)⁻¹ : ℝ) : ℂ) • complexNoise.mat (-g)) 1 (z i / (√m : ℂ)) =
      (((√m)⁻¹ : ℝ) : ℂ) • pencil (complexNoise.mat (-g)) 1 (z i) := by
    rw [pencil, pencil, smul_sub, smul_smul]
    congr 2
    push_cast; ring
  rw [EdgeLists.diag, overlap, overlap, Limit.WindowPencil.projector_scale hs e]

end SparseEdge.Bulk.Overlap
