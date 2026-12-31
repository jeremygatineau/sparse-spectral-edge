module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import SparseEdge.Balance.Budgets
public import SparseEdge.Entrance.Sparse

@[expose] public section


/-! # Two traces are close with a rate

The equation for waves says E χ U_k e^{iyX} = i m(y) E χ e^{iyX} + O(r) with r = e+D/T, for every primary
coordinate U_k and a mean m(y) that does not depend on k. For X = Y (U_k - U_l) the difference of the
equations for k and l gives E χ X e^{iyX} = O(r) for y ∈ [0,1]. Averaged over y with the weight 1-y this is E
χ (1 - sin X/X) = O(r), so |U_k - U_l| > δ has probability O(r) (`coordinate_close`). No separation of the
shifts is used, the two indices may belong to nearly equal shifts. The second differences are small with the
same rate (`bend_tail`). -/

open MeasureTheory ProbabilityTheory Topology Set Filter
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift

/-- The average of the wave over its frequency. -/
lemma sin_average (x : ℝ) : ∫ y in (0:ℝ)..1, (1-y)*(x*Real.sin (y*x)) = 1-Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  have d (y : ℝ) : HasDerivAt (fun y => (y-1)*Real.cos (y*x)-Real.sin (y*x)/x) ((1-y)*(x*Real.sin (y*x))) y := by
    have m : HasDerivAt (fun y : ℝ => y*x) x y := by simpa using (hasDerivAt_id y).mul_const x
    refine ((((hasDerivAt_id y).sub_const 1).mul m.cos).sub (m.sin.div_const x)).congr_deriv ?_
    simp only [id_eq]
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
    (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sinc_of_ne_zero h]
  simp; ring

/-- **A tail bound from the truncated waves.** -/
lemma wave_tail {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {χ X : Ω → ℝ} {R : ℝ} (hχ : ∀ w, χ w ∈ Icc (0:ℝ) 1)
    (h : ∀ y ∈ Icc (0:ℝ) 1, |∫ w, χ w*(X w*Real.sin (y*X w)) ∂P| ≤ R) :
    P.real {w | 2 ≤ |X w|} ≤ ∫ w, 1-χ w ∂P+2*R := by
  have R0 : 0 ≤ R := (abs_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have a : ∫ w, χ w*(1-Real.sinc (X w)) ∂P ≤ R := by
    have e : ∫ w, χ w*(1-Real.sinc (X w)) ∂P =
        ∫ y in (0:ℝ)..1, (1-y)*∫ w, χ w*(X w*Real.sin (y*X w)) ∂P := by
      have f (g : Ω → ℝ) : ∫ w, g w ∂P = ∑ w, P.real {w}*g w := integral_fintype .of_finite
      rw [f]
      simp_rw [f, ← sin_average, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun w _ => Continuous.intervalIntegrable (by fun_prop) _ _]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1; funext y; ring
    rw [e]
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C := R)
        fun y hy => ?_).trans
      (by simp : R*|(1:ℝ)-0| ≤ R))
    rw [uIoc_of_le zero_le_one] at hy
    rw [norm_mul, Real.norm_of_nonneg (by linarith [hy.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hy.1])).trans (h y ⟨hy.1.le, hy.2⟩)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  have p (w) : {w | 2 ≤ |X w|}.indicator (1 : Ω → ℝ) w ≤ (1-χ w)+2*(χ w*(1-Real.sinc (X w))) := by
    have s := Real.sinc_le_one (X w)
    obtain ⟨c0, c1⟩ := hχ w
    have q := mul_nonneg c0 (sub_nonneg.2 s)
    by_cases b : 2 ≤ |X w|
    · rw [indicator_of_mem (by exact b), Pi.one_apply]
      have n : X w ≠ 0 := fun z => by rw [z, abs_zero] at b; linarith
      have := (Real.sinc_le_inv_abs n).trans (inv_anti₀ two_pos b)
      nlinarith
    · rw [indicator_of_notMem (by exact b)]; linarith
  integrate p
  linarith

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ} {T a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
  {e D : ℕ → ℝ} (hd : 1 < d) (hT : Tendsto T atTop atTop) (ho : ∀ r i, |o r i| ≤ O)
  (inp : ∀ᶠ n in atTop, Sparse d T a z o e D n)
include hd hT ho inp

/-- **Two primary coordinates are close with a rate.** -/
theorem coordinate_close (k l : Γ × Fin 3) {δ : ℝ} (hδ : 0 < δ) : ∃ C, ∀ᶠ n in atTop, (tiltedLaw d T n).real
    {w : Sample n | δ ≤ |(primary d T a z o n w).1 k-(primary d T a z o n w).1 l|} ≤ C*(e n+D n/T n) := by
  let Y := 2/δ
  have Y0 : 0 < Y := by positivity
  let ξ : Γ × Fin 3 → ℝ := Y • (Pi.single k 1-Pi.single l 1)
  obtain ⟨C, hC⟩ := primary_wave hd hT ho inp ξ 0
  refine ⟨1+2*(Y*(2*C)), ?_⟩
  filter_upwards [hC, inp, hT.eventually_gt_atTop 0] with n h i T0
  set u := primary d T a z o n
  let X w := Y*((u w).1 k-(u w).1 l)
  have s (f : Γ × Fin 3 → ℝ) : ∑ j, ξ j*f j = Y*(f k-f l) := by
    simp [ξ, mul_assoc, ← Finset.mul_sum, sub_mul, Pi.single_apply]
  have s1 : ∑ j, ξ j = 0 := by simpa using s 1
  have δ0 : 0 ≤ D n/T n := div_nonneg (by linarith [i.crude]) T0.le
  have tail := wave_tail (P := tiltedLaw d T n) (χ := cutoff d T a z n) (X := X) (R := Y*(2*C*(e n+D n/T n)))
    (fun w => cut_mem _ _) fun y hy => ?_
  · refine (measureReal_mono (s₂ := {w | 2 ≤ |X w|}) fun w hw => ?_).trans (tail.trans ?_)
    · have hw : δ ≤ |(u w).1 k-(u w).1 l| := hw
      change 2 ≤ |X w|
      rw [abs_mul, abs_of_pos Y0]
      calc (2:ℝ) = Y*δ := by simp only [Y]; field_simp
        _ ≤ _ := by gcongr
    · have := cutoff_loss i.trace
      nlinarith
  · have hk := h y hy k
    have hl := h y hy l
    simp only [s, s1, mul_zero, zero_mul, add_zero, Complex.ofReal_zero, sub_zero] at hk hl
    let f w := (cutoff d T a z n w : ℂ)*Complex.exp ((y*X w : ℝ)*Complex.I)
    have e1 : ∫ w, ((X w : ℝ) : ℂ)*f w ∂tiltedLaw d T n =
        Y*(∫ w, ((u w).1 k : ℂ)*f w ∂tiltedLaw d T n-∫ w, ((u w).1 l : ℂ)*f w ∂tiltedLaw d T n) := by
      rw [← FiniteMean.sub, ← integral_const_mul]
      congr 1; funext w; simp only [X]; push_cast; ring
    have b : ‖∫ w, ((X w : ℝ) : ℂ)*f w ∂tiltedLaw d T n‖ ≤ Y*(2*C*(e n+D n/T n)) := by
      rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg Y0.le]
      gcongr
      exact (norm_sub_le _ _).trans ((add_le_add hk hl).trans_eq (by ring))
    have im : (∫ w, ((X w : ℝ) : ℂ)*f w ∂tiltedLaw d T n).im =
        ∫ w, cutoff d T a z n w*(X w*Real.sin (y*X w)) ∂tiltedLaw d T n := by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ .of_finite]
      congr 1; funext w
      simp only [f, Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      ring
    rw [← im]
    exact (Complex.abs_im_le_norm _).trans b

/-- **A second difference is small with a rate.** -/
theorem bend_tail (ha : ∀ n, 0 < a n) (ht : ∀ n, 0 < T n) {ε κ : ℝ} (hκ : 0 ≤ κ)
    (rate : Tendsto (fun n => T n^ε*(e n+D n/T n)) atTop (𝓝 0)) (r : Γ) {c : ℝ} (hc : 0 < c) (c1 : c ≤ 1) :
    ∀ᶠ n in atTop, (tiltedLaw d T n).real
    {w : Sample n | c*T n^(-κ) ≤ matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n)} ≤
      T n^(κ-ε) := by
  filter_upwards [(bend_rate hd hT ho inp ha ht rate r).eventually_le_const hc, hT.eventually_ge_atTop 1] with n h T1
  have T0 := ht n
  have p : 0 < T n^(-κ) := Real.rpow_pos_of_pos T0 _
  have p1 : T n^(-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos T1 (by linarith)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := tiltedLaw d T n)
    (f := fun w => min 1 (matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n)))
    (.of_forall fun w => le_min zero_le_one (matrixBend_nonneg _ (ha n) T0)) .of_finite (c*T n^(-κ))
  have s : {w : Sample n | c*T n^(-κ) ≤ matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n)} ⊆
      {w : Sample n | c*T n^(-κ) ≤ min 1 (matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n))} := fun w hw =>
    le_min ((mul_le_of_le_one_left p.le c1).trans p1) hw
  refine (measureReal_mono s).trans ?_
  have E := (Real.rpow_pos_of_pos T0 ε)
  rw [← le_div_iff₀' (by positivity)] at m h
  refine m.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.rpow_neg T0.le, mul_left_comm, ← Real.rpow_add T0]; congr 2; ring

end SparseEdge.Nearby
