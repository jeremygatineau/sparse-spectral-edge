module

public import SparseEdge.Perron.Zeros
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A real zero, and the Perron root

`Bounds.exists_zero`: under the bounds of `Perron/Zeros` the function det(1-xA/d) has a real zero t with
√n(1-t) = w(1)+O(δ), because it changes its sign between the points u = w(1)±δ. So the largest modulus of an eigenvalue
is at least d/t. It is d/|x| for some zero x with |x| ≤ t, and all these zeros are close to 1-w(1)/√n. Hence
√n(λ/d-1) is close to the walk statistic (`root_close`). -/
open Finset Matrix Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {r R B : ℝ} {K k : ℕ}

/-- The determinant at a real point. -/
def rdet (S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ := ∑ k ∈ range (n+1), detCoeff S k*t^k

/-- The function `cwalk` at a real point. -/
def rwalk (S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ := ∑ k ∈ range (n+1), walkCoeff S k*t^k

lemma cdet_real (t : ℝ) : cdet S t = (rdet S t : ℝ) := by rw [cdet_expand, rdet]; push_cast; rfl
lemma cwalk_real (t : ℝ) : cwalk S t = (rwalk S t : ℝ) := by rw [cwalk_expand, rwalk]; push_cast; rfl

lemma rdet_continuous : Continuous (rdet S) := by unfold rdet; fun_prop
lemma rwalk_continuous : Continuous (rwalk S) := by unfold rwalk; fun_prop

namespace Bounds

/-- The determinant is positive on [0,r]. -/
lemma rdet_pos (h : Bounds S R B K k) (hr : 0 < r) (hR : r < R) (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {t : ℝ}
    (t0 : 0 ≤ t) (ht : t ≤ r) : Real.exp (-B)/2 ≤ rdet S t := by
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have l {s : ℝ} (s0 : 0 ≤ s) (hs : s ≤ r) : Real.exp (-B)/2 ≤ |rdet S s| := by
    have := h.lower hr hR hK (x := s) (by rwa [Complex.norm_real, Real.norm_of_nonneg s0])
    rwa [cdet_real, Complex.norm_real] at this
  have z : rdet S 0 = 1 := by
    have := cdet_zero S
    rw [← Complex.ofReal_zero, cdet_real] at this; exact_mod_cast this
  have pos : 0 ≤ rdet S t := by
    by_contra! neg
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' t0 rdet_continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (rdet S t) (rdet S 0) from ⟨neg.le, by rw [z]; exact zero_le_one⟩)
    have := l hs.1 (hs.2.trans ht)
    rw [e, abs_zero] at this
    linarith
  simpa only [abs_of_nonneg pos] using l t0 ht

/-- **A real zero near the walk statistic.** -/
theorem exists_zero (h : Bounds S R B K k) (hn : 0 < n) (hr : 1 < r) (hR : r < R)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {δ : ℝ} (hδ : 0 < δ) (small : (B+δ)/√n ≤ 1) (room : 1+(B+δ)/√n ≤ r)
    (gap : r*((B+B*B)*(r/R)^(k+1))+B*((k+1)*B*((B+δ)/√n)) ≤ Real.exp (-B)/2*δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1+(B+δ)/√n ∧ full S t = 0 := by
  have r0 : 0 < r := by linarith
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have B0 := h.nonneg (r0.trans hR)
  have hW := abs_le.1 (h.wsum_le (hr.trans hR))
  let x (u : ℝ) : ℝ := 1-u/√n
  let f (u : ℝ) : ℝ := u*rdet S (x u)-x u*(rwalk S (x u)/√n)
  have range {u : ℝ} (hu : |u| ≤ B+δ) : 0 ≤ x u ∧ x u ≤ 1+(B+δ)/√n ∧ |x u-1| ≤ (B+δ)/√n := by
    have a : |u/√n| ≤ (B+δ)/√n := by rw [abs_div, abs_of_pos s0]; gcongr
    have := abs_le.1 a
    refine ⟨by simp only [x]; linarith, by simp only [x]; linarith, ?_⟩
    rwa [show x u-1 = -(u/√n) by simp only [x]; ring, abs_neg]
  have zero {u : ℝ} (hu : |u| ≤ B+δ) (e : f u = 0) : full S (x u) = 0 := by
    obtain ⟨a, b, -⟩ := range hu
    have p := c0.trans_le (h.rdet_pos r0 hR hK a (b.trans room))
    have ne : cdet S (x u) ≠ 0 := by rw [cdet_real]; exact_mod_cast p.ne'
    have := scaled_full hn ne
    have ue : √n*(1-x u) = u := by simp only [x]; field_simp; ring
    have uc : ((√n:ℝ):ℂ)*(1-(x u:ℝ)) = (u:ℝ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ue]
    rw [cdet_real, cwalk_real, uc] at this
    have e' : (u:ℂ)*(rdet S (x u):ℝ)-(x u:ℝ)*((rwalk S (x u):ℝ)/(√n:ℝ)) = (f u : ℝ) := by simp only [f]; push_cast; rfl
    rw [e', e, Complex.ofReal_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast s0.ne')
  -- the function is D(u-w(1)) up to a small error
  have near {u : ℝ} (hu : |u| ≤ B+δ) : |f u-rdet S (x u)*(u-wsum S k)| ≤ Real.exp (-B)/2*δ := by
    obtain ⟨a, b, c⟩ := range hu
    have xn : ‖(x u : ℂ)‖ = x u := by rw [Complex.norm_real, Real.norm_of_nonneg a]
    have xr : ‖(x u : ℂ)‖ ≤ r := by rw [xn]; exact b.trans room
    have t1 := h.tail hn r0 hR xr
    have t2 := h.poly_sub hr.le hR xr
    have t3 := h.det _ (xr.trans_lt hR)
    have e : ((f u-rdet S (x u)*(u-wsum S k):ℝ):ℂ) = -((x u:ℝ)*(cwalk S (x u)/(√n:ℝ)-cdet S (x u)*wpoly S k (x u))+
        cdet S (x u)*((x u:ℝ)*wpoly S k (x u)-wsum S k)) := by
      simp only [f, cdet_real, cwalk_real]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e, norm_neg]
    refine ((norm_add_le _ _).trans ?_).trans gap
    rw [norm_mul, norm_mul]
    have c' : ‖(x u:ℂ)-1‖ ≤ (B+δ)/√n := by
      rwa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    gcongr
    exact t2.trans (by gcongr)
  have fc : Continuous f := by
    have := rdet_continuous (S := S); have := rwalk_continuous (S := S)
    simp only [f, x]; fun_prop
  have u1 : |wsum S k-δ| ≤ B+δ := abs_le.2 ⟨by linarith, by linarith⟩
  have u2 : |wsum S k+δ| ≤ B+δ := abs_le.2 ⟨by linarith, by linarith⟩
  have p1 := h.rdet_pos r0 hR hK (range u1).1 ((range u1).2.1.trans room)
  have p2 := h.rdet_pos r0 hR hK (range u2).1 ((range u2).2.1.trans room)
  have f1 : f (wsum S k-δ) ≤ 0 := by have := (abs_le.1 (near u1)).2; nlinarith
  have f2 : 0 ≤ f (wsum S k+δ) := by have := (abs_le.1 (near u2)).1; nlinarith
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by linarith : wsum S k-δ ≤ wsum S k+δ) fc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨f1, f2⟩)
  have hu' : |u| ≤ B+δ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ⟨x u, (range hu').1, (range hu').2.1, zero hu' e⟩

end Bounds

/-- From the zero x to the modulus 1/|x|. -/
lemma inverse_close {x : ℂ} {s w e B : ℝ} (hs : 0 < s) (hw : |w| ≤ B) (he : e ≤ 1) (hB : (B+1)/s ≤ 1/2)
    (h : ‖(s:ℂ)*(1-x)-w‖ ≤ e) : |s*(1/‖x‖-1)-w| ≤ e+2*(B+1)^2/s := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans hw
  have hw' := abs_le.1 hw
  have a1 : w/s ≤ 1/2 := le_trans (by gcongr; linarith) hB
  have key : |s*(1-‖x‖)-w| ≤ e := by
    have n1 : ‖((1-w/s:ℝ):ℂ)‖ = 1-w/s := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have d : ‖x-((1-w/s:ℝ):ℂ)‖ ≤ e/s := by
      have sc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have : x-((1-w/s:ℝ):ℂ) = -((s:ℂ)*(1-x)-w)/s := by push_cast; field_simp; ring
      rw [this, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; gcongr
    have := (abs_norm_sub_norm_le x ((1-w/s:ℝ):ℂ)).trans d
    rw [n1, le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs] at this
    rw [abs_sub_comm]
    convert this using 2
    field_simp; ring
  have ky := abs_le.1 key
  let v := 1-‖x‖
  have v1 : |v| ≤ (B+1)/s := by
    rw [le_div_iff₀ hs, show (|v|)*s = |v*s| by rw [abs_mul, abs_of_pos hs], abs_le]
    simp only [v]; constructor <;> linarith
  have v2 := abs_le.1 (v1.trans hB)
  have x0 : 1/2 ≤ ‖x‖ := by simp only [v] at v2; linarith
  have xp : 0 < ‖x‖ := by linarith
  have e1 : s*(1/‖x‖-1)-w = (s*(1-‖x‖)-w)+s*v^2/‖x‖ := by simp only [v]; field_simp; ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add key ?_)
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ s*((B+1)/s)^2/(1/2) := by rw [← sq_abs v]; gcongr
    _ = _ := by field_simp

end SparseEdge.Perron
