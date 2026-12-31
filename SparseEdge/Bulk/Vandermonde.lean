module

public import SparseEdge.Bulk.Ordered
public import SparseEdge.Bulk.Gaussian
public import SparseEdge.Bulk.Monomial
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section


/-! # Ordered Schur factors and the full Ginibre correlation -/

noncomputable section
open Matrix
open scoped Real ENNReal
namespace SparseEdge.Bulk

variable {k : ℕ}

lemma deltaSq_nonneg (z : Fin k → ℂ) : 0 ≤ deltaSq z :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

@[fun_prop] lemma continuous_deltaSq (k : ℕ) : Continuous (deltaSq (k := k)) := by
  unfold deltaSq
  fun_prop

lemma schurDen_pos (n k : ℕ) : 0 < schurDen n k := by
  unfold schurDen
  exact mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun i _ => by
    exact_mod_cast Nat.factorial_pos (n+i))

@[fun_prop] lemma measurable_jac (n k : ℕ) : Measurable (jac n (k := k)) :=
  ((continuous_deltaSq k).div_const _).measurable.ennreal_ofReal

lemma deltaSq_cons (z : ℂ) (w : Fin k → ℂ) :
    deltaSq (Fin.cons z w) = (∏ i, ‖z - w i‖^2) * deltaSq w := by
  simp only [deltaSq, Finset.prod_filter]
  simp [Fin.prod_univ_succ]

@[simp] lemma jac_zero (n : ℕ) (z : Fin 0 → ℂ) : jac n z = 1 := by
  simp [jac, deltaSq, schurDen]

lemma jac_cons (n : ℕ) (z : ℂ) (w : Fin k → ℂ) :
    jac n (Fin.cons z w) = ENNReal.ofReal (1 / (π * (n+k).factorial)) *
      (∏ i, distances z (w i)) * jac n w := by
  have hd : schurDen n (k+1) = π * (n+k).factorial * schurDen n k := by
    rw [schurDen, schurDen, pow_succ, Finset.prod_range_succ]
    ring
  have hc : 0 ≤ 1 / (π * (n+k).factorial : ℝ) := by positivity
  have hp : 0 ≤ ∏ i, ‖z - w i‖^2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
  unfold jac distances
  rw [deltaSq_cons, hd, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc hp)]
  congr 1
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma vandermonde_sq (z : Fin k → ℂ) :
    ‖(vandermonde z).det‖^2 = deltaSq z := by
  simp only [det_vandermonde, norm_prod, ← Finset.prod_pow, deltaSq]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr ?_ fun j _ => ?_
  · ext j
    simp
  · rw [norm_sub_rev]

private lemma mode_det (z : Fin k → ℂ) :
    (Matrix.of fun i j : Fin k => mode j.val (z i)).det =
      (∏ i, (weight (z i) : ℂ)) *
        ((∏ j : Fin k, (Real.sqrt (j.val.factorial : ℝ) : ℂ)⁻¹) * (vandermonde z).det) := by
  rw [← det_mul_row, ← det_mul_column]
  congr 1
  ext i j
  simp only [of_apply, mode, vandermonde_apply]
  ring

private lemma weight_prod_sq (z : Fin k → ℂ) :
    ‖∏ i, (weight (z i) : ℂ)‖^2 = Real.exp (-(∑ i, ‖z i‖^2)) / π^k := by
  simp only [norm_prod, ← Finset.prod_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    weight_sq, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma factorial_prod_sq (k : ℕ) :
    ‖∏ j : Fin k, (Real.sqrt (j.val.factorial : ℝ) : ℂ)⁻¹‖^2 =
      (∏ j ∈ Finset.range k, (j.factorial : ℝ))⁻¹ := by
  simp only [norm_prod, ← Finset.prod_pow, norm_inv, inv_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), Finset.prod_inv_distrib]
  rw [Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ))]

/-- The correlation counts all orderings. The labelled probability density
has the additional divisor `m!`. -/
theorem truncCorr_eq_deltaSq (m : ℕ) (z : Fin m → ℂ) :
    corr (truncKernel m) z = deltaSq z / schurDen 0 m * Real.exp (-(∑ i, ‖z i‖^2)) := by
  let A := Matrix.of fun i j : Fin m => mode j.val (z i)
  have h : (Matrix.of fun i j => truncKernel m (z i) (z j)) = A * Aᴴ := by
    ext i j
    simp only [A, of_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def, truncKernel_eq_sum]
  rw [corr, h, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  dsimp only [A]
  rw [mode_det, norm_mul, mul_pow, norm_mul, mul_pow, weight_prod_sq,
    factorial_prod_sq, vandermonde_sq, schurDen]
  simp only [Nat.zero_add, div_eq_mul_inv, mul_inv]
  ring

theorem ofReal_truncCorr_eq_jac (m : ℕ) (z : Fin m → ℂ) :
    ENNReal.ofReal (corr (truncKernel m) z) =
      jac 0 z * ENNReal.ofReal (Real.exp (-(∑ i, ‖z i‖^2))) := by
  rw [truncCorr_eq_deltaSq, ENNReal.ofReal_mul
    (div_nonneg (deltaSq_nonneg z) (schurDen_pos 0 m).le), jac]

end SparseEdge.Bulk
