module

public import SparseEdge.Bulk.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section


/-! # Mixed moments of the standard complex Gaussian -/

noncomputable section
open MeasureTheory
open scoped Real ComplexConjugate
namespace SparseEdge.Bulk

private theorem radial_moment (k : ℕ) :
    (∫ z : ℂ, weight z ^ 2 * ‖z‖ ^ k) = Real.Gamma (((k : ℝ) + 2) / 2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := k)
    (by norm_num) (by have : 0 ≤ (k : ℝ) := by positivity
                      linarith)
  simp_rw [Real.rpow_natCast, Real.rpow_two] at h
  have he (z : ℂ) : weight z ^ 2 * ‖z‖ ^ k = ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2) / π := by
    rw [weight, div_pow, Real.sq_sqrt Real.pi_pos.le, sq, ← Real.exp_add,
      show -‖z‖ ^ 2 / 2 + -‖z‖ ^ 2 / 2 = -‖z‖ ^ 2 by ring]
    ring
  simp_rw [he]
  rw [integral_div, h]
  field_simp

theorem integrable_gaussian_moment (i j : ℕ) :
    Integrable (fun z : ℂ => (weight z : ℂ)^2 * z^i * conj z^j) := by
  apply (integrable_norm_iff (by unfold weight; fun_prop)).mp
  have he (z : ℂ) : ‖(weight z : ℂ)^2 * z^i * conj z^j‖ = weight z ^ 2 * ‖z‖ ^ (i+j) := by
    simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_add, mul_assoc]
  simp_rw [he]
  apply Integrable.of_integral_ne_zero
  rw [radial_moment]
  exact (Real.Gamma_pos_of_pos (by positivity)).ne'

/-- A rotation of order larger than both degrees separates the two characters. -/
private theorem mixed_zero (i j : ℕ) (hij : i ≠ j) :
    (∫ z : ℂ, (weight z : ℂ)^2 * z^i * conj z^j) = 0 := by
  let n := i + j + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let a := Complex.exp (2 * π * Complex.I / n)
  have ha : IsPrimitiveRoot a n := Complex.isPrimitiveRoot_exp n hn
  have hnorm := ha.norm'_eq_one hn
  let e := rotation (⟨a, mem_sphere_zero_iff_norm.2 hnorm⟩ : Circle)
  let f (z : ℂ) := (weight z : ℂ)^2 * z^i * conj z^j
  have he (z : ℂ) : f (e z) = a^i * conj a^j * f z := by
    have ew : weight (e z) = weight z := by simp [weight]
    unfold f
    rw [ew, show e z = a * z from rfl, map_mul, mul_pow, mul_pow]
    ring
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
  simp_rw [he] at h
  rw [integral_const_mul] at h
  have hne : a^i * conj a^j ≠ 1 := by
    intro heq
    apply hij
    apply ha.pow_inj (by unfold n; omega) (by unfold n; omega)
    simpa [mul_assoc, ← mul_pow, Complex.conj_mul', hnorm] using
      congrArg (fun x : ℂ => x * a^j) heq
  exact (mul_eq_zero.mp (sub_mul (a^i * conj a^j) 1 (∫ z, f z) |>.trans
    (by rw [h, one_mul, sub_self]))).resolve_left (sub_ne_zero.mpr hne)

theorem integral_gaussian_moment (i j : ℕ) :
    (∫ z : ℂ, (weight z : ℂ)^2 * z^i * conj z^j) =
      if i = j then (i.factorial : ℂ) else 0 := by
  split
  · subst j
    have he (z : ℂ) : (weight z : ℂ)^2 * z^i * conj z^i =
        ((weight z ^ 2 * ‖z‖ ^ (2*i) : ℝ) : ℂ) := by
      rw [mul_assoc, ← mul_pow, Complex.mul_conj', Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_pow, pow_mul]
    simp_rw [he]
    rw [integral_complex_ofReal, radial_moment]
    push_cast
    rw [show (2 * (i : ℝ) + 2) / 2 = i + 1 by ring, Real.Gamma_nat_eq_factorial]
    simp
  · exact mixed_zero i j ‹_›

end SparseEdge.Bulk
