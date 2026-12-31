module

public import SparseEdge.Perron.Leibniz
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The zeros of the determinant near one

Let A/d = S+11ᵀ/n. By the determinant lemma (`rank_one`)

    det(1-xA/d) = (1-x)D(x)-(x/n)G(x)

where D(x) ≠ 0. Suppose that on the disk of radius R > r > 1 the functions D, G/√n and the truncated sums over traces
and walks are at most B (`Bounds`). Then for K large |D| ≥ c := e⁻ᴮ/2 on the disk of radius r (`Bounds.lower`), and
G/√n = D·w+O((r/R)ᵏ), where w(x) = ∑_{j≤k} xʲ√n t_j is the walk statistic for x = 1. Put u = √n(1-x). Then

* every zero with |x| ≤ r satisfies u = w(1)+O((r/R)ᵏ)+O(1/√n)      (`Bounds.zero_close`),
* there is a real zero of this kind, by a change of sign      (`Bounds.exists_zero`).

It is not used that the zero is unique. -/
open Finset Matrix Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {r R B : ℝ} {K k : ℕ}

/-- The normalized sum over walks √n t_{j+1}. -/
def wcoef (S : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ℝ := √n*(total (S^(j+1))/n)

/-- The walk statistic, √n(t_1+…+t_k). -/
def wsum (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, wcoef S j

/-- The same sum with powers of x. -/
def wpoly (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : ℂ) : ℂ := ∑ j ∈ range k, x^(j+1)*wcoef S j

/-- det(1-xA/d) for A/d = S+11ᵀ/n. -/
def full (S : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) : ℂ := (1-x•(cx S+(n:ℂ)⁻¹•of fun _ _ => 1)).det

/-- The bounds on the disk of radius R. -/
structure Bounds (S : Matrix (Fin n) (Fin n) ℝ) (R B : ℝ) (K k : ℕ) : Prop where
  det : ∀ x : ℂ, ‖x‖ < R → ‖cdet S x‖ ≤ B
  walk : ∀ x : ℂ, ‖x‖ < R → ‖cwalk S x‖ ≤ √n*B
  trace : ∀ x : ℂ, ‖x‖ < R → ‖ctrace S K x‖ ≤ B
  stat : ∑ j ∈ range k, R^(j+1)*|wcoef S j| ≤ B

/-- **The rank one perturbation.** -/
lemma rank_one (hn : 0 < n) {x : ℂ} (h : cdet S x ≠ 0) : full S x = (1-x)*cdet S x-x/n*cwalk S x := by
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have u : IsUnit (1-x•cx S).det := isUnit_iff_ne_zero.2 h
  have e : 1-x•(cx S+(n:ℂ)⁻¹•of fun _ _ => 1) = (1-x•cx S)+
      replicateCol Unit (fun _ : Fin n => -(x/n))*replicateRow Unit (fun _ : Fin n => (1:ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, of_apply, smul_eq_mul, univ_unique, sum_singleton]
    ring
  have a : (1-x•cx S).adjugate = cdet S x•(1-x•cx S)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, cdet, mul_inv_cancel₀ (show (1-x•cx S).det ≠ 0 from h), one_smul]
  have t : (replicateRow Unit (fun _ : Fin n => (1:ℂ))*(1-x•cx S)⁻¹*replicateCol Unit fun _ : Fin n => -(x/n)) () () =
      -(x/n)*ctotal (1-x•cx S)⁻¹ := by
    simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, one_mul, ctotal]
    rw [← sum_mul, sum_comm, mul_comm]
  have one : (1+replicateRow Unit (fun _ : Fin n => (1:ℂ))*(1-x•cx S)⁻¹*replicateCol Unit fun _ : Fin n => -(x/n)).det =
      1-x/n*ctotal (1-x•cx S)⁻¹ := by
    rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, show (default : Unit) = () from rfl, t]; ring
  rw [full, e, Matrix.det_add_replicateCol_mul_replicateRow u, one, cwalk, a, ctotal_smul]
  change cdet S x*_ = _
  field_simp
  ring

lemma csum_eq (hn : 0 < n) (x : ℂ) : csum S k x = (√n:ℝ)*wpoly S k x := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  rw [csum, wpoly, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have : total (S^(j+1)) = √n*wcoef S j := by
    rw [wcoef, ← mul_assoc, Real.mul_self_sqrt n.cast_nonneg]; field_simp
  rw [cx_pow, ctotal_cx, this]
  push_cast; ring

lemma wpoly_one : wpoly S k 1 = (wsum S k : ℝ) := by simp [wpoly, wsum]

lemma pow_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ r) (hr : 1 ≤ r) (m : ℕ) : ‖x^m-1‖ ≤ m*r^m*‖x-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (r^m) fun i hi => ?_).trans_eq (by simp))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx i).trans (pow_le_pow_right₀ hr (mem_range.1 hi).le)

namespace Bounds

lemma nonneg (h : Bounds S R B K k) (hR : 0 < R) : 0 ≤ B := (norm_nonneg _).trans (h.det 0 (by simpa))

lemma poly (h : Bounds S R B K k) {x : ℂ} (hx : ‖x‖ < R) : ‖wpoly S k x‖ ≤ B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans h.stat)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr

lemma wsum_le (h : Bounds S R B K k) (hR : 1 < R) : |wsum S k| ≤ B := by
  simpa [wpoly_one] using h.poly (x := 1) (by simpa)

/-- The polynomial w varies slowly. -/
lemma poly_sub (h : Bounds S R B K k) (hr : 1 ≤ r) (hR : r < R) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖x*wpoly S k x-wsum S k‖ ≤ (k+1)*B*‖x-1‖ := by
  have B0 := h.nonneg (by linarith)
  have a : ‖wpoly S k x-wsum S k‖ ≤ k*B*‖x-1‖ := by
    rw [← wpoly_one, wpoly, wpoly, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ range k, k*‖x-1‖*(R^(j+1)*|wcoef S j|) := sum_le_sum fun j hj => by
          have jk : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast mem_range.1 hj
          rw [one_pow, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc _ ≤ (j+1:ℕ)*r^(j+1)*‖x-1‖*|wcoef S j| := by gcongr; exact pow_sub_one_le hx hr _
            _ ≤ k*R^(j+1)*‖x-1‖*|wcoef S j| := by gcongr
            _ = _ := by ring
      _ ≤ k*‖x-1‖*B := by rw [← mul_sum]; gcongr; exact h.stat
      _ = _ := by ring
  have b : ‖(x-1)*wpoly S k x‖ ≤ ‖x-1‖*B := by rw [norm_mul]; gcongr; exact h.poly (hx.trans_lt hR)
  calc _ = ‖(x-1)*wpoly S k x+(wpoly S k x-wsum S k)‖ := by congr 1; ring
    _ ≤ ‖x-1‖*B+k*B*‖x-1‖ := (norm_add_le _ _).trans (add_le_add b a)
    _ = _ := by ring

/-- **The determinant has a lower bound** on the smaller disk. -/
theorem lower (h : Bounds S R B K k) (hr : 0 < r) (hR : r < R) (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {x : ℂ}
    (hx : ‖x‖ ≤ r) : Real.exp (-B)/2 ≤ ‖cdet S x‖ := by
  have ex (y : ℂ) (hy : ‖y‖ < R) : ‖Complex.exp (ctrace S K y)‖ ≤ Real.exp B :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (h.trace y hy))
  have B0 := h.nonneg (hr.trans hR)
  have t := (cdet_tail S K hr hR (B := B*Real.exp B+1) (fun y hy => (norm_sub_le _ _).trans (by
    rw [norm_mul, norm_one]; gcongr; exacts [h.det y hy, ex y hy])) hx).trans hK
  have l : 1/2 ≤ ‖cdet S x‖*Real.exp B := by
    have := norm_sub_norm_le (1:ℂ) (1-cdet S x*Complex.exp (ctrace S K x))
    rw [sub_sub_cancel, norm_one, norm_sub_rev, norm_mul] at this
    have := mul_le_mul_of_nonneg_left (ex x (hx.trans_lt hR)) (norm_nonneg (cdet S x))
    linarith
  rw [Real.exp_neg, div_le_iff₀ two_pos, inv_le_iff_one_le_mul₀ (Real.exp_pos B)]
  linarith

/-- **The adjugate and the walks.** -/
lemma tail (h : Bounds S R B K k) (hn : 0 < n) (hr : 0 < r) (hR : r < R) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖cwalk S x/(√n:ℝ)-cdet S x*wpoly S k x‖ ≤ (B+B*B)*(r/R)^(k+1) := by
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have sc : ((√n:ℝ):ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have B0 := h.nonneg (hr.trans hR)
  have t := cwalk_tail S k hr hR (B := √n*(B+B*B)) (fun y hy => (norm_sub_le _ _).trans (by
    rw [csum_eq hn, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le, mul_add, mul_left_comm]
    gcongr; exacts [h.walk y hy, h.det y hy, h.poly hy])) hx
  rw [csum_eq hn] at t
  have e : cwalk S x/(√n:ℝ)-cdet S x*wpoly S k x = (cwalk S x-cdet S x*((√n:ℝ)*wpoly S k x))/(√n:ℝ) := by field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg s0.le, div_le_iff₀ s0]
  linarith

/-- The equation for the zeros in the variable u = √n(1-x). -/
lemma scaled_full (hn : 0 < n) {x : ℂ} (h : cdet S x ≠ 0) :
    (√n:ℝ)*full S x = (√n:ℝ)*(1-x)*cdet S x-x*(cwalk S x/(√n:ℝ)) := by
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have sc : ((√n:ℝ):ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have e : (n:ℂ) = (√n:ℝ)*(√n:ℝ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt n.cast_nonneg]; simp
  rw [rank_one hn h, e]
  field_simp

/-- All zeros in the disk are at distance O(1/√n) from one. -/
lemma zero_near (h : Bounds S R B K k) (hn : 0 < n) (hr : 0 < r) (hR : r < R)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {x : ℂ} (hx : ‖x‖ ≤ r) (h0 : full S x = 0) :
    ‖(√n:ℝ)*(1-x)‖ ≤ 2*Real.exp B*r*B := by
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have l := h.lower hr hR hK hx
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have eq := scaled_full hn (norm_pos_iff.1 (c0.trans_le l))
  rw [h0, mul_zero, eq_comm, sub_eq_zero] at eq
  have B0 := h.nonneg (hr.trans hR)
  have g : ‖x*(cwalk S x/(√n:ℝ))‖ ≤ r*B := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg s0.le]
    gcongr
    rw [div_le_iff₀' s0]; exact h.walk x (hx.trans_lt hR)
  rw [← eq, norm_mul] at g
  have m := (mul_le_mul_of_nonneg_left l (norm_nonneg ((√n:ℝ)*(1-x)))).trans g
  calc _ = 2*Real.exp B*(‖(√n:ℝ)*(1-x)‖*(Real.exp (-B)/2)) := by rw [Real.exp_neg]; field_simp
    _ ≤ 2*Real.exp B*(r*B) := by gcongr
    _ = _ := by ring

/-- **Every zero in the disk is close to the walk statistic.** -/
theorem zero_close (h : Bounds S R B K k) (hn : 0 < n) (hr : 1 ≤ r) (hR : r < R)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {x : ℂ} (hx : ‖x‖ ≤ r) (h0 : full S x = 0) :
    ‖(√n:ℝ)*(1-x)-wsum S k‖ ≤ 2*Real.exp B*r*(B+B*B)*(r/R)^(k+1)+(k+1)*B*(2*Real.exp B*r*B)/√n := by
  have r0 : 0 < r := by linarith
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have l := h.lower r0 hR hK hx
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have eq := scaled_full hn (norm_pos_iff.1 (c0.trans_le l))
  rw [h0, mul_zero, eq_comm, sub_eq_zero] at eq
  have B0 := h.nonneg (r0.trans hR)
  have near := h.zero_near hn r0 hR hK hx h0
  have g : ‖((√n:ℝ)*(1-x)-x*wpoly S k x)*cdet S x‖ ≤ r*((B+B*B)*(r/R)^(k+1)) := by
    have e : ((√n:ℝ)*(1-x)-x*wpoly S k x)*cdet S x = x*(cwalk S x/(√n:ℝ)-cdet S x*wpoly S k x) := by
      rw [sub_mul, eq]; ring
    rw [e, norm_mul]
    gcongr
    exact h.tail hn r0 hR hx
  rw [norm_mul] at g
  have m := (mul_le_mul_of_nonneg_left l (norm_nonneg ((√n:ℝ)*(1-x)-x*wpoly S k x))).trans g
  have a : ‖(√n:ℝ)*(1-x)-x*wpoly S k x‖ ≤ 2*Real.exp B*r*(B+B*B)*(r/R)^(k+1) := by
    calc _ = 2*Real.exp B*(‖(√n:ℝ)*(1-x)-x*wpoly S k x‖*(Real.exp (-B)/2)) := by rw [Real.exp_neg]; field_simp
      _ ≤ 2*Real.exp B*(r*((B+B*B)*(r/R)^(k+1))) := by gcongr
      _ = _ := by ring
  have b : ‖x-1‖ ≤ 2*Real.exp B*r*B/√n := by
    rw [le_div_iff₀' s0, norm_sub_rev]
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le] at near
  calc _ = ‖((√n:ℝ)*(1-x)-x*wpoly S k x)+(x*wpoly S k x-wsum S k)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add a ((h.poly_sub hr hR hx).trans (by
        rw [mul_div_assoc]; gcongr)))

end Bounds

end SparseEdge.Perron
