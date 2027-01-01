module

public import SparseEdge.Nearby.FirstCount
public import SparseEdge.Eigen.LogDet
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The log-determinant when one entry of the matrix changes

If δ is added to the entry (i,j), then ½ log det(P*P+κ²) changes by ½ log(|1+δm|²+δ²xy), where m, x, y are the entries of
the resolvent at this place (`log_bump`). At a regular place this is at most 3δ|m|+δ²xy in modulus (`log_near`). At any place
it is at most ½ log((1+δ)²+δ²) (`log_any`): the upper bound is clear, and the lower bound is the upper bound for the
way back. -/
open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent Eigen

variable {n : ℕ} {κ δ : ℝ} (hk : 0 < κ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
include hk

/-- The derivative of the log-determinant is the real part of the entry. -/
lemma log_entry (t : ℝ) :
    HasDerivAt (fun t : ℝ => smoothLog κ (bump P i j t)) (cell κ (bump P i j t) i j).re t := by
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single i j 1
  have hQ : HasDerivAt (fun t : ℝ => bump P i j t) E t := by
    have e : (fun t : ℝ => bump P i j t) = fun t : ℝ => P+t • E := by
      funext t; rw [bump, Matrix.smul_single]; congr 2; simp
    rw [e]
    exact (((hasDerivAt_id t).smul_const E).const_add P).congr_deriv (one_smul _ _)
  have hS : HasDerivAt (fun t : ℝ => (bump P i j t)ᴴ) Eᴴ t :=
    (conjTransposeLinearEquiv (Fin n) (Fin n) ℝ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hQ
  set Q := bump P i j t with eQ
  have g : HasDerivAt (fun t : ℝ => gram κ (bump P i j t)) (Eᴴ*Q+Qᴴ*E) t := (hS.mul hQ).add_const _
  have d : HasDerivAt (fun t : ℝ => (gram κ (bump P i j t)).det) ((gram κ Q).det*(K κ Q*(Eᴴ*Q+Qᴴ*E)).trace) t :=
    RegularizedPotential.hasDerivAt_det (entry_deriv g) (gram_unit hk Q)
  have c : cell κ Q i j = (K κ Q*Qᴴ) j i := by
    have p := K_push hk Qᴴ
    rw [conjTranspose_conjTranspose] at p
    rw [cell, res_blocks hk, fromBlocks_apply₂₁, p]
  have t1 : (K κ Q*(Qᴴ*E)).trace = cell κ Q i j := by
    rw [c, ← Matrix.mul_assoc, Matrix.trace_mul_single]; simp
  have t2 : (K κ Q*(Eᴴ*Q)).trace = conj (cell κ Q i j) := by
    rw [← t1, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, K_star,
      conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm (K κ Q), Matrix.mul_assoc, trace_mul_comm]
  obtain ⟨e, p⟩ := det_pos hk Q
  rw [mul_add, trace_add, t1, t2, e] at d
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  refine ((HasDerivAt.log (f := fun t => (gram κ (bump P i j t)).det.re) re p.ne').div_const 2).congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ p.ne']
  simp

/-- **The change of the log-determinant.** -/
theorem log_bump (δ : ℝ) : smoothLog κ (bump P i j δ)-smoothLog κ P = Real.log (den κ P i j δ)/2 := by
  let m := cell κ P i j
  have ed (t : ℝ) : den κ P i j t = 1+2*t*m.re+t^2*(‖m‖^2+lo κ P j*hi κ P i) := by
    have h : ‖1+(t:ℂ)*m‖^2 = 1+2*t*m.re+t^2*‖m‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    rw [den, h]; ring
  have dd (t : ℝ) : HasDerivAt (fun t => den κ P i j t) (2*(m.re+t*(‖m‖^2+lo κ P j*hi κ P i))) t := by
    rw [funext ed]
    have a := ((hasDerivAt_id t).const_mul (2*m.re)).const_add 1
    have b := ((hasDerivAt_id t).pow 2).mul_const (‖m‖^2+lo κ P j*hi κ P i)
    have c := a.add b
    refine (c.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u => ?_)
    · simp; ring
    · simp; ring
  have h (t : ℝ) : HasDerivAt (fun t => smoothLog κ (bump P i j t)-Real.log (den κ P i j t)/2) 0 t := by
    have q := den_pos (δ := t) hk P i j
    refine ((log_entry hk P i j t).sub (((dd t).log q.ne').div_const 2)).congr_deriv ?_
    have c := congrArg Complex.re (cell_bump (δ := t) hk P i j)
    rw [mul_comm, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at c
    rw [sub_eq_zero, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero, eq_div_iff q.ne', mul_comm, c]
    ring
  have c := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) δ 0
  have z : den κ P i j 0 = 1 := by simp [den]
  simp only [bump_zero, z, Real.log_one, zero_div, sub_zero] at c
  linarith

/-- The change at a regular place. -/
lemma log_near (d0 : 0 ≤ δ) (h : δ*‖cell κ P i j‖ ≤ 1/4) :
    |smoothLog κ (bump P i j δ)-smoothLog κ P| ≤ 3*(δ*‖cell κ P i j‖)+δ^2*(lo κ P j*hi κ P i) := by
  obtain ⟨q, r⟩ := den_near hk P i j d0 h le_rfl
  rw [log_bump hk]
  refine le_trans ?_ r
  set D := den κ P i j δ
  have q0 : 0 < D := by linarith
  have a := Real.log_le_sub_one_of_pos q0
  have b := Real.one_sub_inv_le_log_of_pos q0
  have c : 1-D⁻¹ = (D-1)/D := by field_simp
  rw [abs_div, abs_two, div_le_iff₀ two_pos, abs_le]
  have e : -(2*|D-1|) ≤ (D-1)/D := by
    rw [le_div_iff₀ q0]
    rcases le_total 0 (D-1) with s | s
    · rw [abs_of_nonneg s]; nlinarith
    · rw [abs_of_nonpos s]; nlinarith
  have f := le_abs_self (D-1)
  have := abs_nonneg (D-1)
  constructor <;> linarith

omit hk in
lemma den_upper (hk : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (δ : ℝ) :
    den κ P i j δ ≤ (1+|δ|)^2+δ^2 := by
  have k := zero_lt_one.trans_le hk
  have b (a c : Fin n ⊕ Fin n) : ‖res κ P a c‖ ≤ 1 :=
    (entry_bound (herm_isHermitian P) k a c).trans ((div_le_one k).2 hk)
  have x : lo κ P j ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (b _ _))
  have y : hi κ P i ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (b _ _))
  have x0 := lo_pos k P j; have y0 := hi_pos k P i
  have m : ‖1+(δ:ℂ)*cell κ P i j‖ ≤ 1+|δ| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_of_le_one_right (abs_nonneg δ) (b (.inr j) (.inl i))
    exact add_le_add le_rfl this
  have xy : lo κ P j*hi κ P i ≤ 1 := (mul_le_mul x y y0.le zero_le_one).trans_eq (one_mul 1)
  unfold den
  have := mul_le_of_le_one_right (sq_nonneg δ) xy
  have := pow_le_pow_left₀ (norm_nonneg _) m 2
  linarith

omit hk in
/-- **The change at any place.** -/
theorem log_any (hk : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (d0 : 0 ≤ δ) :
    |smoothLog κ (bump P i j δ)-smoothLog κ P| ≤ Real.log ((1+δ)^2+δ^2)/2 := by
  have k := zero_lt_one.trans_le hk
  have up (P : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (ht : |t| = δ) :
      smoothLog κ (bump P i j t)-smoothLog κ P ≤ Real.log ((1+δ)^2+δ^2)/2 := by
    rw [log_bump k]
    have := den_upper hk P i j t
    rw [ht, show t^2 = δ^2 by rw [← ht, sq_abs]] at this
    have := Real.log_le_log (den_pos (δ := t) k P i j) this
    linarith
  have a := up P δ (abs_of_nonneg d0)
  have b := up (bump P i j δ) (-δ) (by rw [abs_neg, abs_of_nonneg d0])
  have e : bump (bump P i j δ) i j (-δ) = P := by rw [bump, bump, add_assoc, ← Matrix.single_add]; simp
  rw [e] at b
  exact abs_le.2 ⟨by linarith, a⟩

end SparseEdge.Nearby.First
