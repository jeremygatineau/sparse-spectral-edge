module

public import SparseEdge.Bulk.EdgePositiveMean

@[expose] public section


open MeasureTheory Real Finset
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

lemma telescope (m : ℕ) (hm : 0 < m) :
    log (√m) - log 4 ≤ ∑ j : Fin m, ((m:ℝ)-j.val+3*√m)⁻¹ := by
  have h : (0:ℝ) < m := by positivity
  let F (j : ℕ) := log ((m:ℝ)-j+3*√m+1)
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m:ℝ)-(j:ℕ)+3*√m)⁻¹)]
  refine le_trans (b := ∑ j ∈ range m, (F j - F (j+1))) ?_ ?_
  · rw [sum_range_sub']
    unfold F
    rw [Nat.cast_zero,sub_zero,sub_self,zero_add,← log_div (by positivity) (by positivity),
      ← log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg m]
  refine sum_le_sum fun j hj => ?_
  have hj' : (j:ℝ) < m := by exact_mod_cast mem_range.mp hj
  let t := (m:ℝ)-j+3*√m
  have ht : 0 < t := by unfold t; positivity
  unfold F
  rw [Nat.cast_add,Nat.cast_one,show (m:ℝ)-(j+1)+3*√m+1 = t by unfold t; ring]
  change log (t+1) - log t ≤ t⁻¹
  rw [← log_div (by positivity) ht.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

lemma rho_eq (m : ℕ) (z : ℂ) : rho m z = ∑ j : Fin m, density j.val z := by
  rw [rho,truncKernel_eq_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  unfold mode density
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,div_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt (by positivity),← pow_mul,
    ← pow_mul,mul_comm j.val]

lemma lower (m : ℕ) (hm : 0 < m) (a : ℂ) (ha : ‖a‖^2 = m) :
    log (√m) - log 4 ≤ mean m (smooth a) := by
  have i (k : ℕ) : Integrable (fun z => smooth a z * density k z) := by
    refine (density_int k).mono' ((smooth_cont a).aestronglyMeasurable.mul
      (density_int k).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold smooth; positivity) (density_pos _ _))]
    exact mul_le_of_le_one_left (density_pos _ _) (smooth_le _ _)
  simp only [mean,rho_eq,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => i j.val]
  exact (telescope m hm).trans (sum_le_sum fun j _ => mode_lower j.isLt a ha)

end SparseEdge.Bulk.EdgePositive
