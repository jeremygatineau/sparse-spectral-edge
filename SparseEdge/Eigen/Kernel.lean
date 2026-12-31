module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import SparseEdge.Eigen.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A smooth substitute for the logarithm

Let k ≥ 0 be a smooth bump supported in (-2,0), and h ≥ 0 the function with h'' = k and h = 0 on [0,∞). On (-∞,-2]
it is linear. Since log|x| is harmonic, Δ h(log|x|/R) = k(log(|x|/R))/|x|². So for 0 < s ≤ R the function

  G(x) = h(log(|x|/R)) - h(log(|x|/s))

is smooth, constant near zero, supported in |x| ≤ R, and Δ G = ker R - ker s with the scaled bumps
ker s (x) = k(log(|x|/s))/|x|² (`laplacian_radial`). As s → 0 this is a version of Jensen's formula with smooth averages
in place of circle averages, and its only input is one Laplacian. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen

/-! ### Laplacian from derivatives along the axes -/

/-- The chain rule along a line. -/
lemma along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {x v : ℂ} {t : ℝ} {f' : ℂ →L[ℝ] F}
    {y : ℂ} (h : HasFDerivAt f f' y) (e : y = x+t*v) : HasDerivAt (fun t : ℝ => f (x+t*v)) (f' v) t := by
  have line : HasDerivAt (fun t : ℝ => x+t*v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add x
  exact h.comp_hasDerivAt_of_eq t line e

lemma second_along {f : ℂ → ℝ} {x v : ℂ} (hf : ContDiffAt ℝ 2 f x) {a : ℝ → ℝ} {a' : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (x+t*v)) (a t) t) (h' : HasDerivAt a a' 0) :
    iteratedFDeriv ℝ 2 f x ![v, v] = a' := by
  have lim : Tendsto (fun t : ℝ => x+t*v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x+t*v := by fun_prop
    simpa using this.tendsto 0
  have near : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ f (x+t*v) :=
    lim.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero)
  have e : a =ᶠ[𝓝 0] fun t => fderiv ℝ f (x+t*v) v := by
    filter_upwards [h, near] with t ht hn
    exact ht.unique (along hn.hasFDerivAt rfl)
  have d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have c := (along (x := x) (t := 0) (v := v) d (by simp)).clm_apply (hasDerivAt_const 0 v)
  rw [map_zero, add_zero] at c
  rw [iteratedFDeriv_two_apply]
  exact (c.congr_of_eventuallyEq e).unique h'

/-- The Laplacian in the plane from the second derivatives along the two axes. -/
lemma laplacian_of_lines {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) {a b : ℝ → ℝ} {a' b' : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (x+t)) (a t) t) (h' : HasDerivAt a a' 0)
    (g : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (x+t*Complex.I)) (b t) t) (g' : HasDerivAt b b' 0) :
    (Δ f) x = a'+b' := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  exact congr_arg₂ _ (second_along hf (by simpa using h) h') (second_along hf g g')

/-! ### The profile -/

/-- A smooth bump, one on [-3/2,-1/2] and zero outside (-2,0). -/
def bump : ContDiffBump (-1:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- The integral of the bump from t to 0. -/
def slope (t : ℝ) : ℝ := ∫ u in t..0, bump u

/-- The convex profile with second derivative `bump` that vanishes on [0,∞). -/
def profile (t : ℝ) : ℝ := ∫ u in t..0, slope u

lemma bump_zero {t : ℝ} (h : t ≤ -2 ∨ 0 ≤ t) : bump t = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Real.dist_eq, show bump.rOut = 1 from rfl]
  rcases h with h | h
  · exact (by linarith : (1:ℝ) ≤ -(t- -1)).trans (neg_le_abs _)
  · exact (by linarith : (1:ℝ) ≤ t- -1).trans (le_abs_self _)

lemma bump_one {t : ℝ} (h : -(3/2) ≤ t) (h' : t ≤ -(1/2)) : bump t = 1 := by
  refine bump.one_of_mem_closedBall ?_
  rw [mem_closedBall, Real.dist_eq, show bump.rIn = 1/2 from rfl, abs_le]
  constructor <;> linarith

lemma slope_deriv (t : ℝ) : HasDerivAt slope (-bump t) t :=
  intervalIntegral.integral_hasDerivAt_left (bump.continuous.intervalIntegrable _ _)
    (bump.continuous.stronglyMeasurableAtFilter _ _) bump.continuous.continuousAt

lemma slope_continuous : Continuous slope := continuous_iff_continuousAt.2 fun t => (slope_deriv t).continuousAt

lemma profile_deriv (t : ℝ) : HasDerivAt profile (-slope t) t :=
  intervalIntegral.integral_hasDerivAt_left (slope_continuous.intervalIntegrable _ _)
    (slope_continuous.stronglyMeasurableAtFilter _ _) slope_continuous.continuousAt

open scoped ContDiff in
lemma profile_smooth : ContDiff ℝ ∞ profile := by
  have s : ContDiff ℝ ∞ slope := contDiff_infty_iff_deriv.2 ⟨fun t => (slope_deriv t).differentiableAt, by
    rw [show deriv slope = fun t => -bump t from funext fun t => (slope_deriv t).deriv]
    exact bump.contDiff.neg⟩
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (profile_deriv t).differentiableAt, ?_⟩
  rw [show deriv profile = fun t => -slope t from funext fun t => (profile_deriv t).deriv]
  exact s.neg

lemma slope_right {t : ℝ} (h : 0 ≤ t) : slope t = 0 := by
  rw [slope, intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
  · simp
  · rw [uIcc_of_ge h] at hu; exact bump_zero (.inr hu.1)

lemma profile_right {t : ℝ} (h : 0 ≤ t) : profile t = 0 := by
  rw [profile, intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
  · simp
  · rw [uIcc_of_ge h] at hu; exact slope_right hu.1

lemma slope_left {t : ℝ} (h : t ≤ -2) : slope t = slope (-2) := by
  rw [slope, slope, ← intervalIntegral.integral_add_adjacent_intervals (b := -2)
    (bump.continuous.intervalIntegrable _ _) (bump.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
  · simp
  · rw [uIcc_of_le h] at hu; exact bump_zero (.inl hu.2)

lemma slope_nonneg (t : ℝ) : 0 ≤ slope t := by
  rcases le_total t 0 with h | h
  · exact intervalIntegral.integral_nonneg h fun u _ => bump.nonneg
  · exact (slope_right h).ge

lemma slope_le (t : ℝ) : slope t ≤ 2 := by
  have b {t : ℝ} (h : -2 ≤ t) (h' : t ≤ 0) : slope t ≤ 2 := by
    have := intervalIntegral.integral_mono_on h' (bump.continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1:ℝ)) (μ := volume)) fun u _ => bump.le_one
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this.trans (by linarith)
  rcases le_total t 0 with h | h
  · rcases le_total t (-2) with g | g
    · exact (slope_left g).trans_le (b le_rfl (by norm_num))
    · exact b g h
  · exact (slope_right h).trans_le (by norm_num)

lemma profile_nonneg (t : ℝ) : 0 ≤ profile t := by
  rcases le_total t 0 with h | h
  · exact intervalIntegral.integral_nonneg h fun u _ => slope_nonneg u
  · exact (profile_right h).ge

lemma profile_anti : Antitone profile :=
  antitone_of_deriv_nonpos (fun t => (profile_deriv t).differentiableAt) fun t => by
    rw [(profile_deriv t).deriv]; exact neg_nonpos.2 (slope_nonneg t)

lemma profile_le {t : ℝ} (h : t ≤ 0) : profile t ≤ 2*(-t) := by
  have := intervalIntegral.integral_mono_on h (slope_continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (2:ℝ)) (μ := volume)) fun u _ => slope_le u
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  exact this.trans (by linarith)

lemma profile_left {t : ℝ} (h : t ≤ -2) : profile t = profile (-2)+slope (-2)*(-2-t) := by
  rw [profile, profile, ← intervalIntegral.integral_add_adjacent_intervals (b := -2)
    (slope_continuous.intervalIntegrable _ _) (slope_continuous.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => slope (-2)) fun u hu => ?_]
  · simp; ring
  · rw [uIcc_of_le h] at hu; exact slope_left hu.2

/-! ### The radial functions -/

/-- The scaled bump k(log(|x|/s))/|x|². -/
def ker (s : ℝ) (x : ℂ) : ℝ := bump (Real.log (‖x‖/s))/‖x‖^2

/-- The test function h(log(|x|/R)) - h(log(|x|/s)), with its limit at x = 0. -/
def radial (R s : ℝ) (x : ℂ) : ℝ :=
  if x = 0 then slope (-2)*(Real.log R-Real.log s) else profile (Real.log (‖x‖/R))-profile (Real.log (‖x‖/s))

private lemma line_one (a b c : ℝ) {t : ℝ} (h : (a+t)^2+b^2 ≠ 0) :
    HasDerivAt (fun t => profile (Real.log ((a+t)^2+b^2)/2-c))
      (-slope (Real.log ((a+t)^2+b^2)/2-c)*((a+t)/((a+t)^2+b^2))) t := by
  have q : HasDerivAt (fun t => (a+t)^2+b^2) (2*(a+t)) t := by
    simpa using (((hasDerivAt_id t).const_add a).pow 2).add_const (b^2)
  refine ((profile_deriv _).comp t (((q.log h).div_const 2).sub_const c)).congr_deriv ?_
  field_simp

private lemma line_two (a b c : ℝ) (h : a^2+b^2 ≠ 0) :
    HasDerivAt (fun t => -slope (Real.log ((a+t)^2+b^2)/2-c)*((a+t)/((a+t)^2+b^2)))
      (bump (Real.log (a^2+b^2)/2-c)*(a/(a^2+b^2))^2-
        slope (Real.log (a^2+b^2)/2-c)*((b^2-a^2)/(a^2+b^2)^2)) 0 := by
  have h' : (a+0)^2+b^2 ≠ 0 := by simpa using h
  have q : HasDerivAt (fun t => (a+t)^2+b^2) (2*(a+0)) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add a).pow 2).add_const (b^2)
  have l : HasDerivAt (fun t => a+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add a
  have := ((slope_deriv _).comp 0 (((q.log h').div_const 2).sub_const c)).neg.mul (l.div q h')
  refine this.congr_deriv ?_
  simp only [add_zero, Function.comp_apply, Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

open scoped ContDiff in
/-- The Laplacian of the profile at the logarithm. -/
lemma laplacian_profile {s : ℝ} (hs : 0 < s) {x : ℂ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℂ => profile (Real.log (‖x‖/s))) x ∧
      (Δ fun x : ℂ => profile (Real.log (‖x‖/s))) x = ker s x := by
  have eq (y : ℂ) (hy : y ≠ 0) : Real.log (‖y‖/s) = Real.log (y.re^2+y.im^2)/2-Real.log s := by
    rw [Real.log_div (norm_ne_zero_iff.2 hy) hs.ne', ← Complex.normSq_add_mul_I y.re y.im, Complex.re_add_im,
      Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  have pos {y : ℂ} (hy : y ≠ 0) : y.re^2+y.im^2 ≠ 0 := by
    rw [← Complex.normSq_add_mul_I y.re y.im, Complex.re_add_im]; exact (Complex.normSq_pos.2 hy).ne'
  have e : (fun x : ℂ => profile (Real.log (‖x‖/s))) =ᶠ[𝓝 x]
      fun y => profile (Real.log (y.re^2+y.im^2)/2-Real.log s) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [eq y hy]
  have re : ContDiff ℝ ∞ fun y : ℂ => y.re := Complex.reCLM.contDiff
  have im : ContDiff ℝ ∞ fun y : ℂ => y.im := Complex.imCLM.contDiff
  have cd : ContDiffAt ℝ ∞ (fun y : ℂ => profile (Real.log (y.re^2+y.im^2)/2-Real.log s)) x :=
    profile_smooth.contDiffAt.comp x
      (((((re.pow 2).add (im.pow 2)).contDiffAt.log (pos hx)).div_const 2).sub contDiffAt_const)
  refine ⟨cd.congr_of_eventuallyEq e, ?_⟩
  rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]
  have near (v : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, x+t*v ≠ 0 := by
    have : Continuous fun t : ℝ => x+t*v := by fun_prop
    exact (this.tendsto 0).eventually (isOpen_ne.mem_nhds (by simpa using hx))
  rw [laplacian_of_lines (cd.of_le (by simp))
    (a := fun t => -slope (Real.log ((x.re+t)^2+x.im^2)/2-Real.log s)*((x.re+t)/((x.re+t)^2+x.im^2)))
    (b := fun t => -slope (Real.log ((x.im+t)^2+x.re^2)/2-Real.log s)*((x.im+t)/((x.im+t)^2+x.re^2)))
    ?_ (line_two x.re x.im _ (pos hx)) ?_ (line_two x.im x.re _ (by rw [add_comm]; exact pos hx))]
  · have n : ‖x‖^2 = x.re^2+x.im^2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have := pos hx
    rw [ker, eq x hx, n, add_comm (x.im^2)]
    field_simp
    ring
  · filter_upwards [near 1] with t ht
    have := pos ht
    simpa using line_one x.re x.im (Real.log s) (t := t) (by simpa using this)
  · filter_upwards [near Complex.I] with t ht
    have := pos ht
    simpa [add_comm (x.re^2)] using line_one x.im x.re (Real.log s) (t := t) (by simpa [add_comm] using this)

/-! ### The test function -/
variable {R s : ℝ}

lemma radial_near (hs : 0 < s) (h : s ≤ R) {x : ℂ} (hx : ‖x‖ ≤ s*Real.exp (-2)) :
    radial R s x = slope (-2)*(Real.log R-Real.log s) := by
  unfold radial
  split_ifs with h0
  · rfl
  · have n := norm_pos_iff.2 h0
    have hR := hs.trans_le h
    have a : Real.log (‖x‖/s) ≤ -2 := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hs, mul_comm]; exact hx
    have b : Real.log (‖x‖/R) ≤ -2 := le_trans (Real.log_le_log (by positivity) (by gcongr)) a
    rw [profile_left a, profile_left b, Real.log_div n.ne' hs.ne', Real.log_div n.ne' hR.ne']
    ring

lemma ker_zero (hs : 0 < s) {x : ℂ} (h : ‖x‖ ≤ s*Real.exp (-2) ∨ s ≤ ‖x‖) : ker s x = 0 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [ker]
  have n := norm_pos_iff.2 h0
  rw [ker, bump_zero, zero_div]
  refine h.imp (fun h => ?_) fun h => Real.log_nonneg ((one_le_div hs).2 h)
  rwa [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hs, mul_comm]

lemma ker_nonneg (s : ℝ) (x : ℂ) : 0 ≤ ker s x := div_nonneg bump.nonneg (sq_nonneg _)

lemma ker_le (hs : 0 < s) (x : ℂ) : ker s x ≤ Real.exp 4/s^2 := by
  by_cases h : ‖x‖ ≤ s*Real.exp (-2)
  · rw [ker_zero hs (.inl h)]; positivity
  · have h := not_le.1 h
    have : 0 < s*Real.exp (-2) := by positivity
    calc ker s x ≤ 1/(s*Real.exp (-2))^2 := by unfold ker; gcongr; exact bump.le_one
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(-2) = -4 by norm_num, Real.exp_neg]
        field_simp

/-- The kernel is at least 1/s² for s·0.3 ≤ |x| ≤ s/2. -/
lemma ker_ge (hs : 0 < s) {x : ℂ} (h : 3/10*s ≤ ‖x‖) (h' : ‖x‖ ≤ s/2) : 1/s^2 ≤ ker s x := by
  have n : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) h
  have a : -(3/2) ≤ Real.log (‖x‖/s) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hs, Real.exp_neg]
    have : (10/3:ℝ) ≤ Real.exp (3/2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := 3/2) (by norm_num); linarith
    calc (Real.exp (3/2))⁻¹*s ≤ (10/3)⁻¹*s := by gcongr
      _ ≤ ‖x‖ := by linarith
  have b : Real.log (‖x‖/s) ≤ -(1/2) := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hs, Real.exp_neg]
    have : Real.exp (1/2) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num); linarith
    calc ‖x‖ ≤ 2⁻¹*s := by linarith
      _ ≤ _ := by gcongr
  rw [ker, bump_one a b]
  gcongr
  linarith

open scoped ContDiff in
lemma radial_smooth_laplacian (hs : 0 < s) (h : s ≤ R) (x : ℂ) :
    ContDiffAt ℝ ∞ (radial R s) x ∧ (Δ (radial R s)) x = ker R x-ker s x := by
  have hR := hs.trans_le h
  have ex : 0 < s*Real.exp (-2) := by positivity
  rcases eq_or_ne x 0 with rfl | h0
  · have e : radial R s =ᶠ[𝓝 0] fun _ => slope (-2)*(Real.log R-Real.log s) := by
      filter_upwards [ball_mem_nhds (0:ℂ) ex] with x hx
      exact radial_near hs h (by simpa using (mem_ball.1 hx).le)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, ?_⟩
    rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]
    simp [ker]
  · obtain ⟨a, a'⟩ := laplacian_profile hR h0
    obtain ⟨b, b'⟩ := laplacian_profile hs h0
    have e : radial R s =ᶠ[𝓝 x]
        (fun x : ℂ => profile (Real.log (‖x‖/R)))-fun x : ℂ => profile (Real.log (‖x‖/s)) := by
      filter_upwards [isOpen_ne.mem_nhds h0] with y hy
      exact ite_eq_right hy
    refine ⟨(a.sub b).congr_of_eventuallyEq e, ?_⟩
    rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, (a.of_le (by simp)).laplacian_sub (b.of_le (by simp)),
      a', b']

lemma radial_nonneg (hs : 0 < s) (h : s ≤ R) (x : ℂ) : 0 ≤ radial R s x := by
  have hR := hs.trans_le h
  unfold radial
  split_ifs with h0
  · exact mul_nonneg (slope_nonneg _) (sub_nonneg.2 (Real.log_le_log hs h))
  · have := norm_pos_iff.2 h0
    exact sub_nonneg.2 (profile_anti (Real.log_le_log (by positivity) (by gcongr)))

/-- The singular limit of `radial R s` as s → 0. -/
def pole (R : ℝ) (x : ℂ) : ℝ := profile (Real.log (‖x‖/R))

lemma radial_le_pole (R s : ℝ) {x : ℂ} (h : x ≠ 0) : radial R s x ≤ pole R x := by
  rw [radial, ite_eq_right h]; exact sub_le_self _ (profile_nonneg _)

lemma pole_nonneg (R : ℝ) (x : ℂ) : 0 ≤ pole R x := profile_nonneg _

lemma pole_zero (hR : 0 < R) {x : ℂ} (h : R ≤ ‖x‖) : pole R x = 0 :=
  profile_right (Real.log_nonneg ((one_le_div hR).2 h))

lemma radial_zero (hs : 0 < s) (h : s ≤ R) {x : ℂ} (hx : R ≤ ‖x‖) : radial R s x = 0 := by
  have hR := hs.trans_le h
  have : x ≠ 0 := norm_pos_iff.1 (hR.trans_le hx)
  exact le_antisymm ((radial_le_pole R s this).trans_eq (pole_zero hR hx)) (radial_nonneg hs h x)

/-- `radial R s`, moved to the point w, is a test function with Laplacian ker R - ker s. -/
theorem laplacian_radial (hs : 0 < s) (h : s ≤ R) (w : ℂ) :
    Test (fun x => radial R s (x-w)) ∧ (Δ fun x => radial R s (x-w)) = fun x => ker R (x-w)-ker s (x-w) := by
  have g := radial_smooth_laplacian hs h
  have sm : ContDiff ℝ _ (radial R s) := contDiff_iff_contDiffAt.2 fun x => (g x).1
  refine ⟨⟨sm.comp (contDiff_id.sub contDiff_const), ?_⟩, funext fun x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w R) fun x hx => ?_
    by_contra c
    rw [mem_closedBall, dist_eq_norm, not_le] at c
    exact hx (radial_zero hs h c.le)
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_comp_sub]
    rw [← (g (x-w)).2, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]

end SparseEdge.Eigen
