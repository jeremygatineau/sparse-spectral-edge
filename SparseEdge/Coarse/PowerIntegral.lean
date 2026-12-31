module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! # The resolvent transform of the density `x^(1/3)`

`∫₀^∞ u^(1/3)/(1+u²) du = π/√3` (`power_integral`), and by scaling
`∫₀^∞ t/(x²+t²) x^(1/3) dx = t^(1/3) π/√3` (`power_integral_scaled`). The substitution `u = x^(3/2)` gives
the rational function `(3/2) x/(1+x³)`, which has an elementary primitive. -/
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace SparseEdge.SingularValues

/-- The primitive of `(3/2) x/(1+x³)`. -/
private def primitive (x : ℝ) :=
  log ((x^2-x+1)/(x+1)^2)/4+√3/2*arctan ((2*x-1)/√3)

private lemma primitive_deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt primitive (3/2*x/(1+x^3)) x := by
  have hq : 0 < x^2-x+1 := by nlinarith [sq_nonneg (x-1/2)]
  have h := hasDerivAt_id' x
  have hd := (((((h.pow 2).sub h).add_const 1).div ((h.add_const 1).pow 2) (by dsimp; positivity)).log
    (by dsimp; positivity)).div_const 4
  have ha := ((((h.const_mul 2).sub_const 1).div_const (√3)).arctan).const_mul (√3/2)
  convert hd.add ha using 1
  · ext y; simp [primitive]
  dsimp
  rw [show 1+((2*x-1)/√3)^2 = 4*(x^2-x+1)/3 by rw [div_pow, sq_sqrt zero_le_three]; ring,
    show 1+x^3 = (x+1)*(x^2-x+1) by ring]
  field_simp
  ring

private lemma primitive_limit : Tendsto primitive atTop (𝓝 (√3/2*(π/2))) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hr : Tendsto (fun x : ℝ => (x^2-x+1)/(x+1)^2) atTop (𝓝 1) := by
    have ht := ((hi.const_sub 1).add (hi.pow 2)).div ((hi.add_const 1).pow 2) (by norm_num)
    norm_num at ht
    refine ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun x hx => ?_)
    dsimp
    field_simp
    ring
  have hu : Tendsto (fun x : ℝ => (2*x-1)/√3) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) (tendsto_id.const_mul_atTop two_pos)).atTop_div_const (by positivity)
  unfold primitive
  simpa [Function.comp_def] using ((hr.log one_ne_zero).div_const 4).add
    (((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp hu).const_mul (√3/2))

/-- The transform of the density at unit scale. -/
theorem power_integral :
    (∫ u in Ioi (0:ℝ), u ^ (1/3:ℝ) / (1+u^2)) = π / √3 := by
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 3/2)]
  calc
    _ = ∫ x in Ioi (0:ℝ), 3/2*x/(1+x^3) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [smul_eq_mul, ← rpow_mul hx.le, ← rpow_mul_natCast hx.le, ← mul_div_assoc, mul_assoc, ← rpow_add hx,
        show (3/2:ℝ)-1+3/2*(1/3) = 1 by norm_num, show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num, rpow_natCast, rpow_one]
    _ = _ := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' primitive_deriv
        (fun x (hx : 0 < x) => by positivity) primitive_limit]
      have a : arctan (-1/√3) = -(π/6) := by
        rw [neg_div, arctan_neg, ← tan_pi_div_six, arctan_tan] <;> linarith [pi_pos]
      norm_num [primitive, a]
      field_simp
      nlinarith [sq_sqrt (zero_le_three (α := ℝ))]

/-- The same transform at any positive scale. -/
theorem power_integral_scaled {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), t / (x^2+t^2) * x ^ (1/3:ℝ)) = t ^ (1/3:ℝ) * (π / √3) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => t / (x^2+t^2) * x ^ (1/3:ℝ)) 0 ht
  rw [mul_zero, smul_eq_mul] at h
  rw [← mul_right_inj' (inv_ne_zero ht.ne'), ← h, ← power_integral, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [mul_rpow ht.le hx.le]
  field_simp
  ring

end SparseEdge.SingularValues
