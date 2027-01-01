module

public import SparseEdge.Prediction.Interface

@[expose] public section


/-! # The time of the Gaussian copies

At the size m ~ T²/c the correlation 1-h/T is √m/(√m+t) with t = √m h/(T-h). If h_n → H, then t_n → H/√c
(`model_time`). This includes H = ∞ and h_n = T, where t_n = ∞. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw.Closing Assembly

/-- The time t = √m h/(T-h), infinite at h = T. -/
def modelTime (m : ℕ → ℕ) (h : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  h n*(ENNReal.ofReal √(m n:ℝ)/(ENNReal.ofReal (time n)-h n))

variable {d : ℝ} (hd : 1 < d) {m : ℕ → ℕ} (size : Sized d m)
include hd size

lemma root_ratio : Tendsto (fun n => √(m n:ℝ)/time n) atTop (𝓝 (√(d/(d-1)))⁻¹) := by
  have T2 : Tendsto (fun n => time n^2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp time_large
  have a : Tendsto (fun n => (m n:ℝ)/time n^2) atTop (𝓝 (d/(d-1))⁻¹) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_inv_atTop_zero.comp T2))
    have t := pow_pos (time_pos n) 2
    have T0 := (time_pos n).ne'
    rw [show (m n:ℝ)/time n^2-(d/(d-1))⁻¹ = ((m n:ℝ)-time n^2/(d/(d-1)))/time n^2 by field_simp,
      Real.norm_eq_abs, abs_div, abs_of_pos t, Function.comp_apply, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 t.le) (size n)
  rw [← Real.sqrt_inv]
  exact ((Real.continuous_sqrt.tendsto _).comp a).congr fun n => by
    rw [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (time_pos n).le]

/-- **The correlation 1-h_n/T is that of Gaussian copies at the time t_n → H/√c.** -/
theorem model_time {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hh : Tendsto h atTop (𝓝 H))
    (le : ∀ n, h n ≤ ENNReal.ofReal (time n)) : Tendsto (modelTime m h) atTop (𝓝 (scaled d H)) ∧
      ∀ᶠ n in atTop, 1-(h n).toReal/time n = correlation (m n) (modelTime m h n) := by
  have cp : 0 < √(d/(d-1)) := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have r := root_ratio hd size
  have fin (n) : h n ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le n)
  constructor
  · rw [scaled, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos cp]
    have pos : ENNReal.ofReal (√(d/(d-1)))⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 cp)).ne'
    by_cases top : H = ∞
    · subst H
      have l := ENNReal.Tendsto.mul hh (.inl ENNReal.top_ne_zero) (ENNReal.tendsto_ofReal r) (.inl pos)
      rw [ENNReal.top_mul pos] at l ⊢
      refine tendsto_nhds_top_mono l (.of_forall fun n => mul_le_mul_right ?_ _)
      rw [ENNReal.ofReal_div_of_pos (time_pos n)]
      exact ENNReal.div_le_div_left tsub_le_self _
    · refine ENNReal.Tendsto.mul hh (.inr ENNReal.ofReal_ne_top) ?_ (.inr top)
      have x := (ENNReal.tendsto_toReal top).comp hh
      have y : Tendsto (fun n => (√(m n:ℝ)/time n)/(1-(h n).toReal/time n)) atTop (𝓝 (√(d/(d-1)))⁻¹) := by
        have z := r.div ((x.div_atTop time_large).const_sub 1) (by norm_num)
        rwa [sub_zero, div_one] at z
      refine (ENNReal.tendsto_ofReal y).congr' ?_
      filter_upwards [x.eventually_lt_const (lt_add_one _), time_large.eventually_gt_atTop (H.toReal+1)] with n a b
      have T0 := time_pos n
      have lt : (h n).toReal < time n := by simp only [Function.comp_apply] at a; linarith
      conv_rhs => rw [← ENNReal.ofReal_toReal (fin n)]
      rw [← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_div_of_pos (sub_pos.2 lt)]
      congr 1
      have := (sub_pos.2 lt).ne'
      have e : 1-(h n).toReal/time n = (time n-(h n).toReal)/time n := by field_simp
      rw [e]; field_simp
  · filter_upwards [(sized_large hd size).eventually_gt_atTop 0] with n hn
    have T0 := time_pos n
    have s : 0 < √(m n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rcases (le n).eq_or_lt with e | e
    · have t : modelTime m h n = ∞ := by
        rw [modelTime, e, tsub_self, ENNReal.div_zero (ENNReal.ofReal_pos.2 s).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.2 T0).ne']
      rw [t, e, ENNReal.toReal_ofReal T0.le, div_self T0.ne', sub_self]
      simp [correlation]
    · have lt : (h n).toReal < time n := (ENNReal.lt_ofReal_iff_toReal_lt (fin n)).1 e
      have t : modelTime m h n = ENNReal.ofReal ((h n).toReal*(√(m n:ℝ)/(time n-(h n).toReal))) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_div_of_pos (sub_pos.2 lt),
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fin n), modelTime]
      have p := sub_pos.2 lt
      have h0 := ENNReal.toReal_nonneg (a := h n)
      rw [t, correlation, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
      have q : √(m n:ℝ)+(h n).toReal*(√(m n:ℝ)/(time n-(h n).toReal)) = √(m n:ℝ)*time n/(time n-(h n).toReal) := by
        field_simp; ring
      rw [q]; field_simp

end SparseEdge.Prediction
