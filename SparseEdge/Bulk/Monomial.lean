module

public import SparseEdge.Bulk.MonomialMoment

@[expose] public section


/-! # Gaussian monomials and the finite Ginibre projection -/

noncomputable section
open MeasureTheory
open scoped Real ComplexConjugate
namespace SparseEdge.Bulk

/-- The normalized Gaussian monomial of degree `j` for Lebesgue area. -/
def mode (j : ℕ) (z : ℂ) : ℂ :=
  (weight z : ℂ) * z^j / (Real.sqrt (j.factorial : ℝ) : ℂ)

@[fun_prop] theorem continuous_mode (j : ℕ) : Continuous (mode j) := by
  unfold mode weight
  fun_prop

private theorem mode_product (i j : ℕ) (z : ℂ) :
    mode i z * conj (mode j z) = (weight z : ℂ)^2 * z^i * conj z^j /
      ((Real.sqrt (i.factorial : ℝ) : ℂ) * (Real.sqrt (j.factorial : ℝ) : ℂ)) := by
  simp only [mode, map_div₀, map_mul, map_pow, Complex.conj_ofReal, div_mul_div_comm]
  ring

private theorem sqrt_factorial_mul_self (j : ℕ) :
    (Real.sqrt (j.factorial : ℝ) : ℂ) * (Real.sqrt (j.factorial : ℝ) : ℂ) =
      (j.factorial : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

theorem integrable_mode_mul_conj (i j : ℕ) :
    Integrable (fun z : ℂ => mode i z * conj (mode j z)) := by
  simp_rw [mode_product]
  exact (integrable_gaussian_moment i j).div_const _

theorem integral_mode_mul_conj (i j : ℕ) :
    (∫ z : ℂ, mode i z * conj (mode j z)) = if i = j then 1 else 0 := by
  simp_rw [mode_product]
  rw [integral_div, integral_gaussian_moment]
  split
  · subst j
    rw [sqrt_factorial_mul_self, div_self (by exact_mod_cast (Nat.factorial_pos i).ne')]
  · exact zero_div _

theorem truncKernel_eq_sum (m : ℕ) (z w : ℂ) :
    truncKernel m z w = ∑ j : Fin m, mode j.val z * conj (mode j.val w) := by
  rw [truncKernel, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mode, map_div₀, map_mul, map_pow, Complex.conj_ofReal, div_mul_div_comm,
    sqrt_factorial_mul_self, mul_pow]
  ring

theorem integrable_truncKernel_diag (m : ℕ) :
    Integrable (fun u : ℂ => truncKernel m u u) := by
  simp_rw [truncKernel_eq_sum]
  exact integrable_finsetSum _ fun _ _ => integrable_mode_mul_conj _ _

theorem integral_truncKernel_diag (m : ℕ) :
    (∫ u : ℂ, truncKernel m u u) = (m : ℂ) := by
  simp_rw [truncKernel_eq_sum]
  rw [integral_finsetSum _ (fun _ _ => integrable_mode_mul_conj _ _)]
  simp [integral_mode_mul_conj]

private theorem kernel_product (m : ℕ) (z u w : ℂ) :
    truncKernel m z u * truncKernel m u w =
      ∑ i : Fin m, ∑ j : Fin m, (mode i z * conj (mode j w)) *
        (mode j u * conj (mode i u)) := by
  rw [truncKernel_eq_sum, truncKernel_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem integrable_truncKernel_mul (m : ℕ) (z w : ℂ) :
    Integrable (fun u : ℂ => truncKernel m z u * truncKernel m u w) := by
  simp_rw [kernel_product]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_mode_mul_conj _ _).const_mul _

theorem integral_truncKernel_mul (m : ℕ) (z w : ℂ) :
    (∫ u : ℂ, truncKernel m z u * truncKernel m u w) = truncKernel m z w := by
  simp_rw [kernel_product]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_mode_mul_conj _ _).const_mul _), truncKernel_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (integrable_mode_mul_conj _ _).const_mul _)]
  simp [integral_const_mul, integral_mode_mul_conj, Fin.val_inj, mul_ite]

end SparseEdge.Bulk
