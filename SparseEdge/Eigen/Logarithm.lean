module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import SparseEdge.Eigen.Tight
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The logarithm in the plane

For a test function f and a smooth function g we have ∫ g Δf = ∫ f Δg (`Test.by_parts`). The logarithm is the
fundamental solution, ∫ log|w-x| Δf(w) dw = 2π f(x) (`Test.integral_log`). To prove it we replace log|w| by the smooth
function ½log(|w|²+s²), whose Laplacian 2s²/(|w|²+s²)² has integral 2π, and let s → 0. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {f g : ℂ → ℝ} {s : ℝ}

/-- Green's formula for a test function and a smooth function. -/
theorem Test.by_parts (tf : Test f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ w, g w*(Δ f) w = ∫ w, f w*(Δ g) w := by
  obtain ⟨S, R, S0, R0, b⟩ := tf.bounded
  obtain ⟨χ, tχ, -, -, χ1, -⟩ := exists_cutoff (R+1) (by linarith)
  let F := tf.compact.toSchwartzMap tf.smooth
  let G := (tχ.compact.mul_right (f' := g)).toSchwartzMap (tχ.smooth.mul hg)
  have p := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume) F G
  simp only [SchwartzMap.laplacian_apply] at p
  have p : ∫ x, f x*(Δ (fun x => χ x*g x)) x = ∫ x, (Δ f) x*(χ x*g x) := p
  trans ∫ x, (Δ f) x*(χ x*g x)
  · congr 1; funext x
    rcases le_or_gt ‖x‖ R with h | h
    · rw [χ1 x (by linarith)]; ring
    · rw [((b x).2.2 h).2]; ring
  · rw [← p]; congr 1; funext x
    rcases le_or_gt ‖x‖ R with h | h
    · have e : (fun x => χ x*g x) =ᶠ[𝓝 x] g := by
        filter_upwards [ball_mem_nhds x one_pos] with y hy
        have := norm_le_norm_add_norm_sub' y x
        rw [χ1 y (by linarith [mem_ball_iff_norm.1 hy]), one_mul]
      rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]
    · rw [((b x).2.2 h).1]; ring

/-- The integral of the Laplacian of a test function is zero. -/
lemma Test.integral_laplacian (tf : Test f) : ∫ w, (Δ f) w = 0 := by
  have := tf.by_parts (g := fun _ => 1) contDiff_const
  simpa using this

lemma Test.laplacian_compact (tf : Test f) : HasCompactSupport (Δ f) :=
  HasCompactSupport.of_support_subset_isCompact tf.compact fun _ hx => by_contra fun c => hx (Test.laplacian_zero c)

/-- A smooth substitute for the logarithm of the absolute value. -/
def soft (s : ℝ) (x : ℂ) : ℝ := Real.log (‖x‖^2+s^2)/2

lemma soft_smooth (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (soft s) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).log fun x => by positivity).div_const _

private lemma line (a : ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log ((a+t)^2+c)/2) ((a+t)/((a+t)^2+c)) t) ∧
      HasDerivAt (fun t : ℝ => (a+t)/((a+t)^2+c)) ((c-a^2)/(a^2+c)^2) 0 := by
  have l (t : ℝ) : HasDerivAt (fun t : ℝ => a+t) 1 t := (hasDerivAt_id t).const_add a
  have q (t : ℝ) : HasDerivAt (fun t : ℝ => (a+t)^2+c) (2*(a+t)) t := by
    simpa using ((l t).pow 2).add_const c
  constructor
  · intro t
    have p : (a+t)^2+c ≠ 0 := by positivity
    convert! ((q t).log p).div_const 2 using 1
    field_simp
  · have p : (a+0)^2+c ≠ 0 := by positivity
    convert! (l 0).div (q 0) p using 1
    simp only [add_zero]; ring

lemma laplacian_soft (hs : 0 < s) (x : ℂ) : (Δ (soft s)) x = 2*s^2/(‖x‖^2+s^2)^2 := by
  have e (y : ℂ) : soft s y = Real.log (y.re^2+(y.im^2+s^2))/2 := by
    rw [soft, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  obtain ⟨u, u'⟩ := line x.re (c := x.im^2+s^2) (by positivity)
  obtain ⟨v, v'⟩ := line x.im (c := x.re^2+s^2) (by positivity)
  rw [laplacian_of_lines ((soft_smooth hs).contDiffAt.of_le (by simp)) (.of_forall fun t => ?_) u'
    (.of_forall fun t => ?_) v', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  · have : x.re^2+x.im^2+s^2 ≠ 0 := by positivity
    rw [show x.im^2+(x.re^2+s^2) = x.re^2+(x.im^2+s^2) by ring, ← add_div]; ring_nf
  · convert! u t using 1; funext t; rw [e]; simp
  · convert! v t using 1; funext t; rw [e]; simp; ring_nf

/-- The integral of 2/(1+|x|²)² over the plane. -/
lemma integral_plane : Integrable (fun x : ℂ => 2/(‖x‖^2+1)^2) ∧ ∫ x : ℂ, 2/(‖x‖^2+1)^2 = 2*π := by
  have d : ∀ y ∈ Ici (0:ℝ), HasDerivAt (fun y : ℝ => -(y^2+1)⁻¹) (y*(2/(y^2+1)^2)) y := fun y _ => by
    have p : y^2+1 ≠ 0 := by positivity
    convert! (((hasDerivAt_pow 2 y).add_const (1:ℝ)).inv p).neg using 1
    push_cast; ring
  have t : Tendsto (fun y : ℝ => -(y^2+1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_pow_atTop (α := ℝ) two_ne_zero))).neg
  have i : IntegrableOn (fun y : ℝ => y*(2/(y^2+1)^2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' d (fun y hy => mul_nonneg (mem_Ioi.1 hy).le (by positivity)) t
  constructor
  · refine (integrable_fun_norm_addHaar volume (f := fun y : ℝ => 2/(y^2+1)^2)).2 ?_
    simpa [Complex.finrank_real_complex] using i
  · rw [integral_fun_norm_addHaar volume (fun y : ℝ => 2/(y^2+1)^2)]
    simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' d i t]
    simp [Measure.real, Complex.volume_ball]

lemma log_integrable (x : ℂ) : LocallyIntegrable fun w : ℂ => Real.log ‖w-x‖ := by
  have i : LocallyIntegrable fun w : ℂ => Real.posLog ‖w‖⁻¹ :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) (.of_forall fun w => by
      rw [Real.norm_of_nonneg Real.posLog_nonneg, one_mul, Real.rpow_neg_one]
      exact max_le (by positivity) (Real.log_le_self (by positivity)))
      (Real.continuous_posLog.measurable.comp measurable_norm.inv).aestronglyMeasurable
  have l : LocallyIntegrable fun w : ℂ => Real.log ‖w‖ := by
    refine ((Real.continuous_posLog.comp continuous_norm).locallyIntegrable.sub i).congr (.of_forall fun w => ?_)
    exact Real.posLog_sub_posLog_inv
  have m := map_sub_right_eq_self (volume : Measure ℂ) x
  rw [← m] at l
  exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight x)).1 l

/-- The logarithm is the fundamental solution of the Laplace equation. -/
theorem Test.integral_log (tf : Test f) (x : ℂ) : ∫ w, Real.log ‖w-x‖*(Δ f) w = 2*π*f x := by
  obtain ⟨S, R, S0, R0, b⟩ := tf.bounded
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have t0 (n) : 0 < t n := by positivity
  have t1 (n) : t n ≤ 1 := div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have left : Tendsto (fun n => ∫ w, soft (t n) (w-x)*(Δ f) w) atTop (𝓝 (∫ w, Real.log ‖w-x‖*(Δ f) w)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w => (|Real.log ‖w-x‖|+soft 1 (w-x))*|(Δ f) w|) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (((soft_smooth (t0 n)).continuous.comp (continuous_id.sub continuous_const)).mul
        tf.laplacian_continuous).aestronglyMeasurable
    · have a : LocallyIntegrable fun w => |Real.log ‖w-x‖| := fun y => (log_integrable x y).norm
      have := (a.add ((soft_smooth one_pos).continuous.comp
        (continuous_id.sub (continuous_const (y := x)))).locallyIntegrable).integrable_smul_right_of_hasCompactSupport
        tf.laplacian_continuous.abs tf.laplacian_compact.abs
      exact this
    · filter_upwards [Measure.ae_ne volume x] with w hw
      have p := norm_pos_iff.2 (sub_ne_zero.2 hw)
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      have lo : Real.log ‖w-x‖ ≤ soft (t n) (w-x) := by
        have := Real.log_le_log (by positivity) (le_add_of_nonneg_right (sq_nonneg (t n)) : ‖w-x‖^2 ≤ ‖w-x‖^2+t n^2)
        rw [Real.log_pow] at this; push_cast at this; unfold soft; linarith
      have up : soft (t n) (w-x) ≤ soft 1 (w-x) := by
        unfold soft; have := t1 n; have := (t0 n).le; gcongr
      have up0 : 0 ≤ soft 1 (w-x) :=
        div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg ‖w-x‖])) zero_le_two
      exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log ‖w-x‖)], by linarith [abs_nonneg (Real.log ‖w-x‖)]⟩
    · filter_upwards [Measure.ae_ne volume x] with w hw
      have p := norm_pos_iff.2 (sub_ne_zero.2 hw)
      have l : Tendsto (fun n => soft (t n) (w-x)) atTop (𝓝 (Real.log (‖w-x‖^2+0^2)/2)) :=
        (((tendsto_const_nhds.add (tl.pow 2)).log (by positivity))).div_const 2
      rw [show Real.log (‖w-x‖^2+0^2)/2 = Real.log ‖w-x‖ by rw [zero_pow two_ne_zero, add_zero, Real.log_pow]; simp]
        at l
      exact l.mul_const _
  have right : Tendsto (fun n => ∫ u : ℂ, f (x+t n • u)*(2/(‖u‖^2+1)^2)) atTop (𝓝 (∫ u : ℂ, f x*(2/(‖u‖^2+1)^2))) := by
    refine tendsto_integral_of_dominated_convergence (fun u => S*(2/(‖u‖^2+1)^2)) (fun n => ?_)
      (integral_plane.1.const_mul S) (fun n => .of_forall fun u => ?_) (.of_forall fun u => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := tf.smooth.continuous
      have p (u : ℂ) : (‖u‖^2+1)^2 ≠ 0 := by positivity
      exact (this.comp (by fun_prop)).mul (continuous_const.div
        (((continuous_norm.pow 2).add continuous_const).pow 2) p)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/(‖u‖^2+1)^2)]
      gcongr; exact (b _).1
    · have l : Tendsto (fun n => x+t n • u) atTop (𝓝 (x+(0:ℝ) • u)) := tendsto_const_nhds.add (tl.smul_const u)
      rw [zero_smul, add_zero] at l
      exact ((tf.smooth.continuous.tendsto x).comp l).mul_const _
  rw [integral_const_mul, integral_plane.2, mul_comm] at right
  refine tendsto_nhds_unique left (right.congr fun n => ?_)
  have sm : ContDiff ℝ (⊤ : ℕ∞) fun w => soft (t n) (w-x) := (soft_smooth (t0 n)).comp (contDiff_id.sub contDiff_const)
  have la (w : ℂ) : (Δ fun w => soft (t n) (w-x)) w = (Δ (soft (t n))) (w-x) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_sub]
  rw [tf.by_parts sm]
  simp only [la, laplacian_soft (t0 n)]
  have sub := integral_sub_right_eq_self (μ := volume) (fun w : ℂ => f (x+w)*(2*t n^2/(‖w‖^2+t n^2)^2)) x
  have scale := Measure.integral_comp_smul_of_nonneg volume (fun w : ℂ => f (x+w)*(2*t n^2/(‖w‖^2+t n^2)^2))
    (t n) (hR := (t0 n).le)
  simp only [add_sub_cancel] at sub
  have p := (t0 n).ne'
  rw [Complex.finrank_real_complex, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 p),
    ← integral_const_mul] at scale
  rw [sub, ← scale]
  congr 1; funext u
  have q : ‖u‖^2+1 ≠ 0 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (t0 n).le, show (t n*‖u‖)^2+t n^2 = t n^2*(‖u‖^2+1) by ring]
  field_simp

end SparseEdge.Eigen
