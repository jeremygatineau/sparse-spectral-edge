module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SparseEdge.Eigen.Kernel
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Values against averages

Let Z = μ - (2π)⁻¹ Δ Λ with Λ ≥ 0 and μ ≥ 0 (`Girko`). The test functions of `Eigen/Kernel` compare Λ(w) with a weighted
average of Λ over an annulus about w. With c = ∫ ker, for almost every w,

  ∫ Λ ker R(·-w) ≤ c Λ(w) + 2π ∫ G(x-w) μ(dx)   (`average_le`),
  c Λ(w) ≤ ∫ Λ ker R(·-w) + 2π ∑_{z ∈ Z} G(z-w)   (`value_le`),

where G has a logarithmic singularity. The first one drops the zeros, the second one the measure μ. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real Laplacian ENNReal
noncomputable section
namespace SparseEdge.Eigen
variable {R s : ℝ}

/-! ### The kernel as an approximate identity -/

lemma measurable_ker (s : ℝ) : Measurable (ker s) := by
  have := bump.continuous.measurable
  unfold ker; fun_prop

lemma measurable_pole (R : ℝ) : Measurable (pole R) := by
  have := profile_smooth.continuous.measurable
  unfold pole; fun_prop

lemma ker_support (hs : 0 < s) (x : ℂ) : ker s x ≤ (closedBall (0:ℂ) s).indicator (fun _ => Real.exp 4/s^2) x := by
  by_cases h : x ∈ closedBall (0:ℂ) s
  · rw [indicator_of_mem h]; exact ker_le hs x
  · rw [indicator_of_notMem h, ker_zero hs (.inr (by simpa using (not_le.1 (by simpa using h)).le))]

lemma integrable_ker (hs : 0 < s) : Integrable (ker s) := by
  have : Integrable ((closedBall (0:ℂ) s).indicator fun _ => Real.exp 4/s^2) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (measure_closedBall_lt_top.ne))
  refine this.mono' (measurable_ker s).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (ker_nonneg s x)]
  exact ker_support hs x

/-- The mass of the kernel. -/
def kerMass : ℝ := ∫ x, ker 1 x

lemma integral_ker (hs : 0 < s) : ∫ x, ker s x = kerMass := by
  have : ker s = fun x => (s^2)⁻¹*ker 1 (s⁻¹ • x) := by
    funext x
    rw [ker, ker, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, div_one, mul_pow, inv_pow, div_eq_inv_mul ‖x‖]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have := norm_pos_iff.2 hx
    field_simp
  rw [this, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le, Complex.finrank_real_complex,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, kerMass]

lemma kerMass_pos : 0 < kerMass := by
  have low : ∀ x : ℂ, (ball (2/5:ℂ) (1/10)).indicator (fun _ => (1:ℝ)) x ≤ ker 1 x := fun x => by
    refine indicator_le' (fun x hx => ?_) (fun x _ => ker_nonneg 1 x) x
    have n : ‖(2/5:ℂ)‖ = 2/5 := by norm_num
    have hx := mem_ball_iff_norm.1 hx
    have a := norm_sub_norm_le (2/5:ℂ) x
    have b := norm_sub_norm_le x (2/5:ℂ)
    rw [norm_sub_rev] at a
    simpa using ker_ge one_pos (x := x) (by linarith) (by linarith)
  have := integral_mono ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const
    (measure_ball_lt_top (μ := volume)).ne)) (integrable_ker one_pos) low
  refine lt_of_lt_of_le ?_ this
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne

variable {Λ : ℂ → ℝ}

lemma integrable_mul_ker (hΛ : LocallyIntegrable Λ) (hs : 0 < s) (w : ℂ) : Integrable fun x => Λ x*ker s (x-w) := by
  have i : IntegrableOn (fun x => Λ x*(Real.exp 4/s^2)) (closedBall w s) :=
    ((hΛ.integrableOn_isCompact (isCompact_closedBall w s))).mul_const _
  refine ((integrable_indicator_iff measurableSet_closedBall).2 i).mono
    (hΛ.aestronglyMeasurable.mul ((measurable_ker s).comp (measurable_id.sub_const w)).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  by_cases h : x ∈ closedBall w s
  · rw [indicator_of_mem h, norm_mul, norm_mul, Real.norm_of_nonneg (ker_nonneg s _)]
    gcongr
    exact (ker_le hs _).trans (le_abs_self _)
  · rw [ker_zero hs (.inr (by rw [mem_closedBall, dist_eq_norm] at h; exact (not_le.1 h).le))]
    simp

/-- At almost every point the scaled kernels recover the value. -/
lemma tendsto_ker (hΛ : LocallyIntegrable Λ) : ∀ᵐ w : ℂ, ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    Tendsto (fun n => ∫ x, Λ x*ker (t n) (x-w)) atTop (𝓝 (kerMass*Λ w)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hΛ 1] with w hw t t0 tlim
  have lim := hw (fun _ : ℕ => w) t (tendsto_nhdsWithin_iff.2 ⟨tlim, .of_forall t0⟩)
    (.of_forall fun n => mem_closedBall_self (by simpa using (t0 n).le))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using lim.const_mul (Real.exp 4*π))
  have ts := t0 n
  have k : ∫ x, Λ w*ker (t n) (x-w) = kerMass*Λ w := by
    rw [integral_const_mul, integral_sub_right_eq_self (ker (t n)), integral_ker ts, mul_comm]
  have ik : Integrable fun x => Λ w*ker (t n) (x-w) := ((integrable_ker ts).comp_sub_right w).const_mul _
  rw [← k, ← integral_sub (integrable_mul_ker hΛ ts w) ik]
  have loc : IntegrableOn (fun x => ‖Λ x-Λ w‖) (closedBall w (t n)) :=
    ((hΛ.integrableOn_isCompact (isCompact_closedBall w _)).sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  calc ‖∫ x, (Λ x*ker (t n) (x-w)-Λ w*ker (t n) (x-w))‖
      ≤ ∫ x, (closedBall w (t n)).indicator (fun x => Real.exp 4/(t n)^2*‖Λ x-Λ w‖) x := by
        refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
          (loc.const_mul _)) (.of_forall fun x => ?_)
        by_cases h : x ∈ closedBall w (t n)
        · rw [indicator_of_mem h, ← sub_mul, norm_mul, mul_comm, Real.norm_of_nonneg (ker_nonneg _ _)]
          gcongr
          exact ker_le ts _
        · rw [ker_zero ts (.inr (by rw [mem_closedBall, dist_eq_norm] at h; exact (not_le.1 h).le))]
          simp [indicator_of_notMem h]
    _ = _ := by
        rw [integral_indicator measurableSet_closedBall, integral_const_mul, setAverage_eq, measureReal_def,
          Complex.volume_closedBall, smul_eq_mul]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ts.le, ENNReal.coe_toReal,
          NNReal.coe_real_pi, Real.norm_eq_abs]
        field_simp

/-! ### The singularity -/

/-- The singular limit with its value at zero. -/
def poleTop (R : ℝ) (x : ℂ) : ℝ≥0∞ := if x = 0 then ⊤ else .ofReal (pole R x)

lemma measurable_poleTop (R : ℝ) : Measurable (poleTop R) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_pole R).ennreal_ofReal

lemma ofReal_radial_le (R s : ℝ) (x : ℂ) : ENNReal.ofReal (radial R s x) ≤ poleTop R x := by
  unfold poleTop
  split_ifs with h
  · exact le_top
  · exact ENNReal.ofReal_le_ofReal (radial_le_pole R s h)

lemma pole_sq_le (hR : 0 < R) (x : ℂ) : pole R x^2 ≤ 16*R*‖x‖^(-1:ℝ) := by
  rw [Real.rpow_neg_one]
  rcases le_or_gt R ‖x‖ with h | h
  · rw [pole_zero hR h, zero_pow two_ne_zero]; positivity
  rcases eq_or_ne x 0 with rfl | h0
  · simp [pole, profile_right le_rfl]
  have n := norm_pos_iff.2 h0
  have a := profile_le (t := Real.log (‖x‖/R)) (Real.log_nonpos (by positivity) ((div_le_one hR).2 h.le))
  rw [← Real.log_inv, inv_div] at a
  have b := Real.log_le_rpow_div (by positivity : 0 ≤ R/‖x‖) (by norm_num : (0:ℝ) < 1/2)
  have c : pole R x ≤ 4*(R/‖x‖)^(1/2:ℝ) := by unfold pole; linarith
  calc pole R x^2 ≤ (4*(R/‖x‖)^(1/2:ℝ))^2 := by gcongr; exact pole_nonneg R x
    _ = 16*R*‖x‖⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((R/‖x‖)^(1/2:ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num; ring

lemma integrable_pole_sq (hR : 0 < R) : Integrable fun x => pole R x^2 := by
  have i : LocallyIntegrable (fun x : ℂ => pole R x^2) :=
    locallyIntegrable_of_norm_le_rpow (C := 16*R) (α := 1) (by simp) (by simp)
      (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pole_sq_le hR x)
      ((measurable_pole R).pow_const 2).aestronglyMeasurable
  refine (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 R) fun x hx => ?_).1
    (i.integrableOn_isCompact (isCompact_closedBall 0 R))
  by_contra c
  exact hx (by simp [pole_zero hR (not_le.1 (by simpa using c)).le])

lemma lintegral_poleTop (hR : 0 < R) : ∫⁻ x, poleTop R x < ⊤ := by
  have b : ∀ᵐ x : ℂ, poleTop R x ≤ .ofReal (pole R x^2)+(closedBall (0:ℂ) R).indicator 1 x := by
    filter_upwards [Measure.ae_ne volume (0:ℂ)] with x hx
    rw [poleTop, ite_eq_right hx]
    by_cases h : x ∈ closedBall (0:ℂ) R
    · rw [indicator_of_mem h, Pi.one_apply, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) one_pos.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (pole R x-1)])
    · rw [pole_zero hR (not_le.1 (by simpa using h)).le]; simp
  refine (lintegral_mono_ae b).trans_lt ?_
  rw [lintegral_add_left (((measurable_pole R).pow_const 2).ennreal_ofReal),
    lintegral_indicator_one measurableSet_closedBall]
  exact ENNReal.add_lt_top.2 ⟨(integrable_pole_sq hR).lintegral_lt_top, measure_closedBall_lt_top⟩

/-! ### The two inequalities -/
variable {Z : Multiset ℂ} {μ : Measure ℂ}

/-- The defining identity for the test function of the kernels. -/
lemma Girko.kernels (h : Girko Z μ Λ) (hs : 0 < s) (hR : s ≤ R) (w : ℂ) :
    ∫ x, Λ x*ker s (x-w) = (∫ x, Λ x*ker R (x-w))+
      2*π*((Z.map fun z => radial R s (z-w)).sum-∫ x, radial R s (x-w) ∂μ) := by
  obtain ⟨t, l⟩ := laplacian_radial hs hR w
  have g := h.green _ t
  rw [l] at g
  simp only [mul_sub] at g
  rw [integral_sub (integrable_mul_ker h.integrable (hs.trans_le hR) w) (integrable_mul_ker h.integrable hs w)] at g
  rw [g]
  field_simp
  ring

private lemma scales (hR : 0 < R) : (∀ n : ℕ, 0 < R/(n+1)) ∧ (∀ n : ℕ, R/((n:ℝ)+1) ≤ R) ∧
    Tendsto (fun n : ℕ => R/((n:ℝ)+1)) atTop (𝓝 0) :=
  ⟨fun n => by positivity, fun n => div_le_self hR.le (by linarith [n.cast_nonneg (α := ℝ)]),
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)⟩

/-- The average over an annulus is bounded by the value at the centre and the mass nearby, at every point where the
kernels recover the value. -/
theorem Girko.average_le_of (h : Girko Z μ Λ) (hR : 0 < R) {w : ℂ} (hw : ∀ t : ℕ → ℝ, (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto (fun n => ∫ x, Λ x*ker (t n) (x-w)) atTop (𝓝 (kerMass*Λ w))) {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∫⁻ x, poleTop R (x-w) ∂μ ≤ .ofReal B) : ∫ x, Λ x*ker R (x-w) ≤ kerMass*Λ w+2*π*B := by
  obtain ⟨p, l, t⟩ := scales hR
  refine ge_of_tendsto ((hw _ p t).add_const (2*π*B)) (.of_forall fun n => ?_)
  have k := h.kernels (p n) (l n) w
  have z : 0 ≤ (Z.map fun z => radial R (R/(n+1)) (z-w)).sum :=
    Multiset.sum_nonneg (by simpa using fun a _ => radial_nonneg (p n) (l n) (a-w))
  have m : ∫ x, radial R (R/(n+1)) (x-w) ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => radial_nonneg (p n) (l n) _)
      (laplacian_radial (p n) (l n) w).1.smooth.continuous.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal B0 ((lintegral_mono fun x => ofReal_radial_le _ _ _).trans hB)
  rw [k]
  nlinarith [Real.pi_pos]

/-- The average over an annulus is bounded by the value at the centre and the mass nearby. -/
theorem Girko.average_le (h : Girko Z μ Λ) (hR : 0 < R) : ∀ᵐ w : ℂ, ∀ B, 0 ≤ B →
    ∫⁻ x, poleTop R (x-w) ∂μ ≤ .ofReal B → ∫ x, Λ x*ker R (x-w) ≤ kerMass*Λ w+2*π*B :=
  (tendsto_ker h.integrable).mono fun _ hw _ B0 hB => h.average_le_of hR hw B0 hB

/-- The value at the centre is bounded by the average over an annulus and the zeros nearby. -/
theorem Girko.value_le (h : Girko Z μ Λ) (hR : 0 < R) : ∀ᵐ w : ℂ,
    kerMass*Λ w ≤ (∫ x, Λ x*ker R (x-w))+2*π*(Z.map fun z => pole R (z-w)).sum := by
  obtain ⟨p, l, t⟩ := scales hR
  have nz : ∀ᵐ w : ℂ, w ∉ Z.toFinset := measure_eq_zero_iff_ae_notMem.1 (Z.toFinset.finite_toSet.measure_zero _)
  filter_upwards [tendsto_ker h.integrable, nz] with w hw wz
  refine le_of_tendsto (hw _ p t) (.of_forall fun n => ?_)
  have z : (Z.map fun z => radial R (R/(n+1)) (z-w)).sum ≤ (Z.map fun z => pole R (z-w)).sum := by
    refine Multiset.sum_map_le_sum_map _ _ fun z hz => radial_le_pole _ _ (sub_ne_zero.2 ?_)
    rintro rfl
    exact wz (Multiset.mem_toFinset.2 hz)
  have m : 0 ≤ ∫ x, radial R (R/(n+1)) (x-w) ∂μ := integral_nonneg fun x => radial_nonneg (p n) (l n) _
  rw [h.kernels (p n) (l n) w]
  nlinarith [Real.pi_pos]

end SparseEdge.Eigen
