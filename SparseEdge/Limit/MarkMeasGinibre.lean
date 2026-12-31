module

public import SparseEdge.Limit.MarkMeasScale
public import SparseEdge.Limit.Regular

@[expose] public section


open MeasureTheory Set Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {R : ℝ}

open scoped Real
open MicroLaw MicroLaw.Process

/-- Coordinate in the spectrum of the normalized negative noise. -/
def modelPoint (z : ℂ) (T p : ℝ) (m : ℕ) (x : ℂ) :=
  ((Ginibre.scalar T p m : ℂ) - Ginibre.slope z T m*x)/((√T:ℂ)*(√m:ℂ))

lemma model_mark {T : ℝ} (hT : 0 < T) (p : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (hn : 0 < n) (N : Noise) (g : Fin n × Fin n × Fin N.c → ℝ) (x y : ℂ) :
    (WindowPencil.mk n (Ginibre.base N T p g) (Ginibre.slope z T n)).mark x y =
    overlap ((((√n)⁻¹ : ℝ) : ℂ) • N.mat (-g)) 1 (modelPoint z T p n x) (modelPoint z T p n y) /
      (((n:ℝ)/T : ℝ) : ℂ) := by
  have sn : (√n:ℂ) ≠ 0 := by exact_mod_cast (show (√n:ℝ) ≠ 0 by positivity)
  have st : (√T:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have nz := mul_ne_zero st sn
  have e (w : ℂ) : pencil (Ginibre.base N T p g) (Ginibre.slope z T n) w =
      -((√T:ℂ)*(√n:ℂ)) • pencil ((((√n)⁻¹ : ℝ) : ℂ) • N.mat (-g)) 1 (modelPoint z T p n w) := by
    have neg : N.mat (-g) = -N.mat g := by ext i j; simp [Noise.mat]
    rw [Ginibre.base, Ginibre.shifted_pencil, Ginibre.shifted, pencil, one_mul, smul_sub,
      smul_smul, smul_smul, neg, smul_neg, ← neg_smul, ← Complex.coe_smul, modelPoint, neg_mul,
      neg_mul, mul_div_cancel₀ _ nz, Complex.ofReal_inv, neg_neg, mul_inv_cancel_right₀ sn,
      neg_smul, sub_neg_eq_add, add_comm]
  rw [mark_scale (neg_ne_zero.mpr nz) (e x) (e y), model_square hz hT]

lemma edge_mark (hn : 0 < n) (N : Noise) (g : Fin n × Fin n × Fin N.c → ℝ) (x y : ℂ) :
    (WindowPencil.mk n (edgeMatrix N n g) (edgeSlope n)).mark x y =
    overlap ((((√n)⁻¹ : ℝ) : ℂ) • N.mat (-g)) 1 (1+x/√n) (1+y/√n) / (√n:ℂ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht := Real.sqrt_pos.mpr hn'
  have p (w : ℂ) : modelPoint 1 √(n:ℝ) 0 n w = 1+w/√n := by
    have a : (√n:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have b : (√√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
    simp only [modelPoint, Ginibre.slope, Ginibre.rate, Ginibre.scalar, add_zero,
      Real.div_sqrt, map_one, one_mul]
    push_cast
    field_simp
    ring
  rw [edgeMatrix,edgeSlope,model_mark ht 0 (norm_one (α := ℂ)) hn, p, p, Real.div_sqrt]

/-- Dividing by √c converts the graph mark to the edge normalization. -/
lemma graph_normalized {Γ : Type*} (d : ℝ) (z : Γ → ℂ) (r : Γ) (A : Sample n)
    (hn : 0 < n) (x y : ℂ) {c : ℝ} (hc : 0 < c) :
    (WindowPencil.mk n (graphPencil d z n r A) (graphSlope n r)).mark x y / (√c:ℂ) =
    overlap (SingularValues.shifted d 0 A) 1 (z r+x/√n) (z r+y/√n) / (√(c*n):ℂ) := by
  rw [graph_mark d z r A hn, div_div, Real.sqrt_mul hc.le, Complex.ofReal_mul]
  rw [mul_comm (√n:ℂ)]

lemma model_normalized {T c : ℝ} (hT : 0 < T) (p : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (hn : 0 < n) (N : Noise) (g : Fin n × Fin n × Fin N.c → ℝ) (x y : ℂ) :
    (WindowPencil.mk n (Ginibre.base N T p g) (Ginibre.slope z T n)).mark x y / (√c:ℂ) =
    (dilation T c n : ℂ) * (overlap ((((√n)⁻¹ : ℝ) : ℂ) • N.mat (-g)) 1
      (modelPoint z T p n x) (modelPoint z T p n y) / (√n:ℂ)) := by
  rw [model_mark hT p hz hn, dilation]
  have e : (√n:ℂ)^2 = n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  push_cast
  rw [div_div_eq_mul_div, div_div, div_mul_div_comm, mul_assoc (√c:ℂ), ← sq, e, mul_comm (n:ℂ), mul_comm (T:ℂ)]
end SparseEdge.Limit.WindowPencil
