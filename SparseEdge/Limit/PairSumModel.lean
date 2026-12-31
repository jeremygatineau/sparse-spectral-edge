module

public import SparseEdge.Limit.PairSum
public import SparseEdge.Limit.MarkMeasGinibre
public import SparseEdge.Limit.Statistics

@[expose] public section


open MeasureTheory Set Matrix Metric Filter Topology
open scoped ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {n k : ℕ} {R : ℝ} {f : ℂ × ℂ × ℂ → ℝ} {u b h : ℂ}

open MicroLaw MicroLaw.Process
variable {T c p : ℝ} {z : ℂ}

private def pull (z : ℂ) (T c p : ℝ) (n : ℕ) (x : ℂ) :=
  z*(√c:ℂ)*((dilation T c n:ℂ)*x+drift T c p)

private lemma pull_point (hT : 0 < T) (hc : 0 < c) (hp : 0 < T+p) (hn : 0 < n)
    (hz : ‖z‖ = 1) (x : ℂ) : modelPoint z T p n (pull z T c p n x) = 1+x/√n := by
  have m0 : (0:ℝ) < n := by positivity
  have a : (√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr m0).ne'
  have t : (√T:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have d : (√c:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have e : Ginibre.slope z T n = -(conj z*(√n/√T : ℝ)) := by
    simp only [Ginibre.slope, Ginibre.rate, Ginibre.scalar, add_zero, Real.sqrt_div m0.le]
    rw [mul_div_cancel_left₀ _ hT.ne']
  have s : Ginibre.scalar T p n = √T*√n*√(T/(T+p)) := by
    rw [Ginibre.scalar, Real.sqrt_div m0.le, Real.sqrt_div hT.le]
    field_simp
    nlinarith [Real.sq_sqrt hT.le]
  have zz : z*conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have tt : (√T:ℂ)^2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  rw [modelPoint, e, s, pull, dilation, drift]
  push_cast
  rw [neg_mul, sub_neg_eq_add, ← mul_assoc (conj z * _), show conj z*((√n:ℂ)/(√T:ℂ))*(z*(√c:ℂ)) = (√n:ℂ)/(√T:ℂ)*(√c:ℂ) by linear_combination ((√n:ℂ)/(√T:ℂ)*(√c:ℂ))*zz]
  simp only [← tt]
  field_simp
  ring

private lemma change_roots (hT : 0 < T) (hc : 0 < c) (hp : 0 < T+p) (hn : 0 < n)
    (hz : ‖z‖ = 1) (N : Noise) (g : Fin n × Fin n × Fin N.c → ℝ) (F : ℂ → ℝ) :
    statistic F (WindowPencil.mk n (Ginibre.base N T p g) (Ginibre.slope z T n)).roots =
      statistic (fun x => F (pull z T c p n x)) (WindowPencil.mk n (edgeMatrix N n g) (edgeSlope n)).roots := by
  have d : (√c:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have zz : z*conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have e (x : ℂ) : z*(√c:ℂ)*(conj z*x/(√c:ℂ)) = x := by
    field_simp
    linear_combination x*zz
  have a := model_points hT hc hp hn hz N g (fun y => F (z*(√c:ℂ)*y))
  simp only [e] at a
  exact a.trans (edge_zeros (N := N) hn g (fun x => F (pull z T c p n x))).symm

theorem pairs_model (f : ℂ × ℂ × ℂ → ℝ) (b : ℂ) (hT : 0 < T) (hc : 0 < c)
    (hp : 0 < T+p) (hn : 0 < n) (hz : ‖z‖ = 1) (N : Noise) (g : Fin n × Fin n × Fin N.c → ℝ) :
    pairs f (conj z/(√c:ℂ)) b (√c:ℂ)⁻¹ ⟨n,Ginibre.base N T p g,Ginibre.slope z T n⟩ =
      pairs f (dilation T c n) (drift T c p+b) (dilation T c n) ⟨n,edgeMatrix N n g,edgeSlope n⟩ := by
  have d : (√c:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have zz : conj z*z = 1 := by rw [mul_comm,Complex.mul_conj',hz]; norm_num
  have e (x : ℂ) : conj z/(√c:ℂ)*pull z T c p n x+b = (dilation T c n:ℂ)*x+(drift T c p+b) := by
    rw [pull, ← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, zz, one_mul, div_self d, one_mul, add_assoc]
  unfold pairs
  simp only [change_roots hT hc hp hn hz N g, e, inv_mul_eq_div, model_normalized hT p hz hn,
    pull_point hT hc hp hn hz, edge_mark hn]
end SparseEdge.Limit.WindowPencil
