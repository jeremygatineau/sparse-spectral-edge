module

public import SparseEdge.Eigen.Pencil
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Projectors of a square pencil

For a simple zero of det(Q − l w I), the adjugate divided by its trace is the
spectral projector. At a multiple zero the same expression is zero by the
division convention of the field. A single nonzero diagonal cofactor gives an
invertible row replacement and hence a rank one factorization.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen
variable {N : Type*} [Fintype N] [DecidableEq N] {Q : Matrix N N ℂ} {l w v : ℂ}

/-- The spectral projector at a simple zero, zero at a multiple zero. -/
def projector (Q : Matrix N N ℂ) (l w : ℂ) : Matrix N N ℂ :=
  (pencil Q l w).adjugate.trace⁻¹ • (pencil Q l w).adjugate

/-- The Chalker–Mehlig overlaps, in the order Tr(Πᵢ Πⱼ*). -/
def overlap (Q : Matrix N N ℂ) (l w v : ℂ) : ℂ :=
  (projector Q l w * (projector Q l v)ᴴ).trace

/-- The velocity at w under the perturbation Q + tW. -/
def velocity (Q W : Matrix N N ℂ) (w : ℂ) : ℂ := (projector Q 1 w * W).trace

/-- Jacobi's formula, including singular matrices. -/
theorem det_curve {M : ℂ → Matrix N N ℂ} {M' : Matrix N N ℂ} {x : ℂ}
    (h : ∀ i j, HasDerivAt (fun y => M y i j) (M' i j) x) :
    HasDerivAt (fun y => (M y).det) ((M x).adjugate * M').trace x := by
  let D : ContinuousMultilinearMap ℂ (fun _ : N => N → ℂ) ℂ :=
    ⟨(detRowAlternating (R := ℂ)).toMultilinearMap, Continuous.matrix_det continuous_id⟩
  have r (i : N) : HasDerivAt (fun y => M y i) (M' i) x := hasDerivAt_pi.mpr (h i)
  have j := (HasFDerivAt.multilinear_comp D fun i => (r i).hasFDerivAt).hasDerivAt
  refine j.congr_deriv ?_
  have row (i : N) : ((M x).updateRow i (M' i)).det = ∑ k, M' i k * (M x).adjugate k i := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    simp [mulVec, dotProduct, mul_comm]
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, ← row]
  simp [_root_.sum_apply]
  rfl

theorem det_pencil_deriv (Q : Matrix N N ℂ) (l w : ℂ) :
    HasDerivAt (fun z => (pencil Q l z).det) (-l * (pencil Q l w).adjugate.trace) w := by
  have d : ∀ i j, HasDerivAt (fun z => pencil Q l z i j) ((-l • (1 : Matrix N N ℂ)) i j) w := by
    intro i j
    simp only [pencil]
    simpa using ((((hasDerivAt_id' w).const_mul l).mul_const ((1 : Matrix N N ℂ) i j)).const_sub (Q i j))
  simpa [Matrix.mul_smul] using det_curve (M := pencil Q l) (M' := -l • 1) d

/-- Algebraic simplicity is equivalent to the denominator being nonzero. -/
theorem simple_iff_trace (hl : l ≠ 0) (hw : w ∈ pencilZeros Q l) :
    (pencilZeros Q l).count w = 1 ↔ (pencil Q l w).adjugate.trace ≠ 0 := by
  let p := (l⁻¹ • Q).charpoly
  have hp : p ≠ 0 := (charpoly_monic _).ne_zero
  have hw' : p.IsRoot w := (Polynomial.mem_roots hp).mp hw
  have e : (fun z => (pencil Q l z).det) = fun z => (-l)^Fintype.card N * p.eval z := by
    funext z
    rw [det_pencil hl, Polynomial.Splits.eval_eq_prod_roots_of_monic (IsAlgClosed.splits p) (charpoly_monic _)]
    rfl
  have der := det_pencil_deriv Q l w
  rw [e] at der
  have eq := der.unique ((p.hasDerivAt w).const_mul ((-l)^Fintype.card N))
  have zero := congrArg (· = (0 : ℂ)) eq
  simp [hl] at zero
  have h1 : 0 < p.rootMultiplicity w := by rw [← Polynomial.count_roots]; exact Multiset.count_pos.mpr hw
  change p.roots.count w = 1 ↔ _
  rw [Polynomial.count_roots, ne_eq, zero, ← Polynomial.IsRoot.def]
  have h2 := Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := w) hp
  rw [and_iff_right hw'] at h2
  rw [← h2]
  omega

theorem projector_multiple (hl : l ≠ 0) (h : 1 < (pencilZeros Q l).count w) :
    projector Q l w = 0 := by
  have hw := Multiset.count_pos.mp (zero_lt_one.trans h)
  have e := not_not.mp (mt (simple_iff_trace hl hw).mpr h.ne')
  simp [projector, e]

theorem projector_trace (hl : l ≠ 0) (h : (pencilZeros Q l).count w = 1) :
    (projector Q l w).trace = 1 := by
  have hw := Multiset.count_pos.mp (show 0 < (pencilZeros Q l).count w by omega)
  rw [projector, trace_smul, smul_eq_mul, inv_mul_cancel₀ ((simple_iff_trace hl hw).mp h)]

theorem projector_killed (hl : l ≠ 0) (hw : w ∈ pencilZeros Q l) :
    pencil Q l w * projector Q l w = 0 ∧ projector Q l w * pencil Q l w = 0 := by
  simp only [projector, Matrix.mul_smul, Matrix.smul_mul, mul_adjugate, adjugate_mul,
    (mem_pencilZeros hl Q w).mp hw, zero_smul, smul_zero, and_self]

theorem projector_factor (hl : l ≠ 0) (h : (pencilZeros Q l).count w = 1) :
    ∃ x y : N → ℂ, projector Q l w = vecMulVec x y ∧ y ⬝ᵥ x = 1 ∧
      pencil Q l w *ᵥ x = 0 ∧ y ᵥ* pencil Q l w = 0 := by
  let A := pencil Q l w
  let P := projector Q l w
  have hw := Multiset.count_pos.mp (show 0 < (pencilZeros Q l).count w by omega)
  have ht := (simple_iff_trace hl hw).mp h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero ht
  let B := A.updateRow i (Pi.single i 1)
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    change A.adjugate i i ≠ 0 at hi
    rwa [adjugate_apply] at hi)
  obtain ⟨ha, hp⟩ := projector_killed hl hw
  let x := B⁻¹ *ᵥ Pi.single i 1
  let y := P i
  have e : B * P = vecMulVec (Pi.single i 1) y := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp [vecMulVec_apply,B, Matrix.mul_apply, Pi.single_apply, y]
    · simp only [B, Matrix.mul_apply, updateRow_ne hj, vecMulVec_apply, Pi.single_eq_of_ne hj, zero_mul]
      exact congrArg (fun M : Matrix N N ℂ => M j k) ha
  have f : P = vecMulVec x y := by
    rw [show x = _ from rfl, ← mul_vecMulVec, ← e, ← Matrix.mul_assoc, nonsing_inv_mul B hb, one_mul]
  have t : P.trace = 1 := projector_trace hl h
  rw [f, trace_vecMulVec, dotProduct_comm] at t
  refine ⟨x,y,f,t,?_,funext fun j => congrArg (fun M : Matrix N N ℂ => M i j) hp⟩
  have px : P *ᵥ x = x := by rw [f, vecMulVec_mulVec, t, MulOpposite.op_one, one_smul]
  rw [← px, mulVec_mulVec, show A * P = 0 from ha, zero_mulVec]

theorem projector_idem (hl : l ≠ 0) (h : (pencilZeros Q l).count w = 1) :
    projector Q l w * projector Q l w = projector Q l w := by
  obtain ⟨x,y,e,t,_⟩ := projector_factor hl h
  rw [e, vecMulVec_mul_vecMulVec, t, one_smul]

theorem overlap_product {x y u z : N → ℂ}
    (a : projector Q l w = vecMulVec x y) (b : projector Q l v = vecMulVec u z) :
    overlap Q l w v = (y ⬝ᵥ star z) * (x ⬝ᵥ star u) := by
  have e : (vecMulVec u z)ᴴ = vecMulVec (star z) (star u) := by ext; simp [vecMulVec_apply, mul_comm]
  rw [overlap, a, b, e, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]

theorem velocity_deriv {W : Matrix N N ℂ} {f : ℂ → ℂ} {d : ℂ}
    (h : (pencilZeros Q 1).count (f 0) = 1) (df : HasDerivAt f d 0)
    (root : ∀ᶠ t in 𝓝 0, (pencil (Q + t • W) 1 (f t)).det = 0) :
    d = velocity Q W (f 0) := by
  let M (t : ℂ) := pencil (Q + t • W) 1 (f t)
  have a : ∀ i j, HasDerivAt (fun t => M t i j) ((W - d • 1 : Matrix N N ℂ) i j) 0 := by
    intro i j
    simpa [M,pencil] using! ((((hasDerivAt_id' (0:ℂ)).mul_const (W i j)).const_add (Q i j)).sub
      (df.mul_const ((1 : Matrix N N ℂ) i j)))
  have e := (det_curve (M := M) (M' := W - d • 1) a).unique
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq root)
  rw [show M 0 = pencil Q 1 (f 0) by simp [M], Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, sub_eq_zero] at e
  have hw := Multiset.count_pos.mp (show 0 < (pencilZeros Q 1).count (f 0) by omega)
  rw [velocity, projector, Matrix.smul_mul, trace_smul, smul_eq_mul, e, mul_comm d,
    inv_mul_cancel_left₀ ((simple_iff_trace one_ne_zero hw).mp h)]

/-- Local cancellation det = p · r, where r has no zero at the pole. -/
theorem cleared_value {p r : ℂ → ℂ} {d : ℂ}
    (hl : l ≠ 0) (h : (pencilZeros Q l).count w = 1)
    (hp : HasDerivAt p d w) (hz : p w = 0) (hr : DifferentiableAt ℂ r w)
    (he : ∀ᶠ z in 𝓝 w, (pencil Q l z).det = p z * r z) :
    (r w)⁻¹ • (pencil Q l w).adjugate = (-d/l) • projector Q l w := by
  have ht := (simple_iff_trace hl (Multiset.count_pos.mp (show 0 < (pencilZeros Q l).count w by omega))).mp h
  have e := (det_pencil_deriv Q l w).unique ((hp.mul hr.hasDerivAt).congr_of_eventuallyEq he)
  simp only [hz, zero_mul, add_zero] at e
  have hn := mul_ne_zero (neg_ne_zero.mpr hl) ht
  rw [e] at hn
  have hrw := right_ne_zero_of_mul hn
  rw [projector, smul_smul]
  congr 1
  field_simp
  linear_combination -e

theorem gram_recovery {U V : Matrix N N ℂ} {d e : ℂ}
    (hl : l ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (a : U = (-d/l) • projector Q l w) (b : V = (-e/l) • projector Q l v) :
    overlap Q l w v / (l * conj l) = (U * Vᴴ).trace / (d * conj e) := by
  rw [a,b,conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.star_def, map_div₀, map_neg, overlap]
  have hc : conj e ≠ 0 := by simp [*]
  have hlc : conj l ≠ 0 := by simp [*]
  field_simp

end SparseEdge.Eigen
