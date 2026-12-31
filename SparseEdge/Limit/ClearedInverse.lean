module

public import SparseEdge.Limit.Cleared

@[expose] public section


open Matrix Metric
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Eigen
variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (R : ℝ)

def outerRoots := (pencilZeros Q l).filter fun z => ¬ ‖z‖ ≤ R

def clearedInverse (w : ℂ) :=
  ((-l)^n * clearFactor (outerRoots Q l R) w)⁻¹ • (pencil Q l w).adjugate

lemma clearedInverse_eq (hl : l ≠ 0) (w : ℂ) (h : (pencil Q l w).det ≠ 0) :
    clearedInverse Q l R w = clearFactor (localRoots Q l R) w • (pencil Q l w)⁻¹ := by
  have e : (pencil Q l w).det = clearFactor (localRoots Q l R) w *
      ((-l)^n * clearFactor (outerRoots Q l R) w) := by
    rw [det_pencil hl, Fintype.card_fin, ← Multiset.filter_add_not (fun z : ℂ => ‖z‖ ≤ R) (pencilZeros Q l),
      Multiset.map_add, Multiset.prod_add]
    unfold localRoots outerRoots clearFactor
    ring
  rw [e] at h
  rw [clearedInverse, Matrix.inv_def, Ring.inverse_eq_inv', e, smul_smul, mul_inv (clearFactor (localRoots Q l R) w), ← mul_assoc,
    mul_inv_cancel₀ (left_ne_zero_of_mul h), one_mul]

lemma clearFactor_diff (Z : Multiset ℂ) : Differentiable ℂ (clearFactor Z) := by
  induction Z using Multiset.induction_on with
  | empty => change Differentiable ℂ (fun _ : ℂ => (1:ℂ)); fun_prop
  | @cons z Z ih =>
    have e : clearFactor (z ::ₘ Z) = fun w => (w-z)*clearFactor Z w := by ext; simp [clearFactor]
    rw [e]; fun_prop

lemma clearedInverse_diff (hl : l ≠ 0) :
    DifferentiableOn ℂ (clearedInverse Q l R) (ball 0 R) := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have nz : clearFactor (outerRoots Q l R) w ≠ 0 := by
    rw [clearFactor, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨z,hz,e⟩
    exact (Multiset.mem_filter.mp hz).2 ((sub_eq_zero.mp e) ▸ (mem_ball_zero_iff.mp hw).le)
  have a : DifferentiableAt ℂ (fun x => ((-l)^n * clearFactor (outerRoots Q l R) x)⁻¹) w :=
    ((differentiableAt_const ((-l)^n)).mul ((clearFactor_diff _) w)).inv (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hl)) nz)
  apply a.smul
  have entry (i j : Fin n) : DifferentiableAt ℂ (fun x => (pencil Q l x).adjugate i j) w := by
    simp only [adjugate_apply, det_apply']
    have b (s t : Fin n) : DifferentiableAt ℂ
        (fun x => (pencil Q l x).updateRow j (Pi.single i 1) s t) w := by
      by_cases e : s = j
      · simp only [e, updateRow_self]; fun_prop
      · simp only [updateRow_ne e, pencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    fun_prop
  have e : (fun x => (pencil Q l x).adjugate) = fun x =>
      ∑ i, ∑ j, (pencil Q l x).adjugate i j • (single i j 1 : Matrix (Fin n) (Fin n) ℂ) := by
    funext x
    simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single (pencil Q l x).adjugate
  rw [e]
  fun_prop
end SparseEdge.Limit
