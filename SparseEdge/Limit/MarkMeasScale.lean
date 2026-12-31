module

public import SparseEdge.Limit.Window
public import SparseEdge.Nearby.FirstMass
public import SparseEdge.Ginibre.Model

@[expose] public section


open MeasureTheory Set Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {R : ℝ}

open scoped Real
open MicroLaw Nearby
variable {Q P : Matrix (Fin n) (Fin n) ℂ} {l b x y u v a : ℂ}

/-- Scalar multiplication cancels in the adjugate divided by its trace,
also at multiple roots where the inverse of zero is zero. -/
lemma projector_scale (ha : a ≠ 0) (h : pencil Q l x = a • pencil P b u) :
    projector Q l x = projector P b u := by
  rw [projector, projector, h, adjugate_smul, trace_smul, smul_eq_mul, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]

lemma mark_scale (ha : a ≠ 0) (hx : pencil Q l x = a • pencil P b u)
    (hy : pencil Q l y = a • pencil P b v) :
    (WindowPencil.mk n Q l).mark x y = overlap P b u v / (l*conj l) := by
  simp only [mark,overlap,projector_scale ha hx,projector_scale ha hy]

lemma mark_translate (Q : Matrix (Fin n) (Fin n) ℂ) (l t x y : ℂ) :
    (WindowPencil.mk n (pencil Q l t) l).mark x y = (WindowPencil.mk n Q l).mark (t+x) (t+y) := by
  have e (z : ℂ) : pencil (pencil Q l t) l z = pencil Q l (t+z) := by
    rw [pencil,pencil,pencil,mul_add,add_smul,sub_sub]
  simp only [mark,overlap,projector,e]

lemma slope_square (hn : 0 < n) : slopeOf n * conj (slopeOf n) = (√(n:ℝ) : ℂ) := by
  rw [First.slope_eq hn, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, ← Real.rpow_mul_natCast
    (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
  norm_num

lemma graph_mark {Γ : Type*} (d : ℝ) (z : Γ → ℂ) (r : Γ) (A : Sample n) (hn : 0 < n) (x y : ℂ) :
    (WindowPencil.mk n (graphPencil d z n r A) (graphSlope n r)).mark x y =
    overlap (SingularValues.shifted d 0 A) 1 (z r+x/√n) (z r+y/√n) / (√(n:ℝ) : ℂ) := by
  have e (w : ℂ) : pencil (graphPencil d z n r A) (graphSlope n r) w =
      (Closing.scale n:ℂ)⁻¹ • pencil (SingularValues.shifted d 0 A) 1 (z r+w/√n) := by
    rw [graph_pencil]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [pencil, SingularValues.shifted, h]
  rw [mark_scale (inv_ne_zero (by exact_mod_cast (Closing.scale_pos n).ne')) (e x) (e y), graphSlope, slope_square hn]

lemma model_square {z : ℂ} (hz : ‖z‖ = 1) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Ginibre.slope z T n * conj (Ginibre.slope z T n) = (((n:ℝ)/T : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Ginibre.slope, Ginibre.rate, norm_neg, norm_mul, Complex.norm_conj, hz,
    one_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, div_pow,
    Ginibre.scalar_sq (Nat.cast_nonneg _) (by linarith : 0 < T+0), add_zero]
  field_simp
end SparseEdge.Limit.WindowPencil
