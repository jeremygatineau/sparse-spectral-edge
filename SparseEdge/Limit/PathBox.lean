module

public import Batteries.Tactic.OpenPrivate
public import SparseEdge.Nearby.EntranceRates
public import SparseEdge.Walks.PathStein
public import SparseEdge.Walks.PathMixedTest

@[expose] public section


/-! # The two trace bounds for the polynomial comparison

Use the Gaussian comparison at arbitrary thinning power, both for the
logarithmic box and for the squared truncated coordinate. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ContDiff
noncomputable section
namespace SparseEdge.Limit.PathPolynomial
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Rate Walks.PathPolynomial

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
  {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O θ ε : ℝ}
  (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ)
include hd ho rad θ8 e0 eθ

/-- I.8, the log box simultaneously for the primary coordinates. -/
theorem polynomial_box : ∃ C : ℝ, ∀ᶠ n in atTop, (tiltedLaw d (power θ) n).real
    {w : Sample n | ∃ j, Real.log n ≤ |(primary d (power θ) scale z o n w).1 j|} ≤ C*((n:ℝ)^ε/power θ n) := by
  obtain ⟨K,hK⟩ := Nearby.log_test (Γ × Fin 3)
  obtain ⟨C,C0,hC⟩ := Rate.entrance_power hd ho rad θ8 e0 eθ 0
  let γ := gaussianReal 0 (1/((d:ℝ)-1)).toNNReal
  let g (x : ℝ) := Real.exp (2*x)+Real.exp (-2*x)
  have ig : Integrable g γ := (integrable_exp_mul_gaussianReal 2).add (integrable_exp_mul_gaussianReal (-2))
  let B := ∫ x, g x ∂γ
  have B0 : 0 ≤ B := integral_nonneg fun x => by unfold g; positivity
  refine ⟨C*K+B, ?_⟩
  filter_upwards [hC, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n comp l hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨F,s,b,m,out,inn⟩ := hK (Real.log n) l
  let U w := (primary d (power θ) scale z o n w).1
  let P := tiltedLaw d (power θ) n
  let ψ (p : ℝ) := F fun _ => p
  have cψ : Continuous ψ := s.continuous.comp (continuous_pi fun _ => continuous_id)
  have j : Integrable ψ γ := .of_bound cψ.aestronglyMeasurable 1 (.of_forall fun p => by
    rw [Real.norm_of_nonneg (m _).1]; exact (m _).2)
  have dot : (∫ p, ψ p.1 ∂gaussPair (1/((d:ℝ)-1)) (1/√d)) = ∫ p, ψ p ∂γ := by
    unfold γ; rw [← gaussPair_fst hd, integral_map measurable_fst.aemeasurable cψ.aestronglyMeasurable]
  have diff : |(∫ w, F (U w) ∂P)-∫ p, ψ p ∂γ| ≤ C*K*((n:ℝ)^ε/power θ n) := by
    rw [← dot, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← integral_complex_ofReal,
      ← integral_complex_ofReal]
    simpa only [U, P, ψ, power, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] using! comp F K s b
  have tail : 1-(∫ p, ψ p ∂γ) ≤ B/n := by
    have q (p : ℝ) : 1-ψ p ≤ g p/n := by
      have gn : 0 < g p := by unfold g; positivity
      by_cases a : |p| ≤ Real.log n/2
      · rw [show ψ p = 1 from inn p a, sub_self]; positivity
      have e : (n:ℝ) ≤ g p := by
        rw [← Real.exp_log n0]
        unfold g
        rcases le_total 0 p with h | h
        · rw [abs_of_nonneg h] at a
          exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        · rw [abs_of_nonpos h] at a
          exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by linarith))
      exact (sub_le_self _ (m _).1).trans ((one_le_div n0).2 e)
    have u := integral_mono ((integrable_const 1).sub j) (ig.div_const n) q
    simpa [integral_sub (integrable_const _) j, integral_div, B] using u
  have error : 1/(n:ℝ) ≤ (n:ℝ)^ε/power θ n := by
    rw [power_eq (e0.trans_le eθ).le hn]
    calc _ ≤ 1/(n:ℝ)^θ := one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_self_of_one_le n1 (by linarith))
      _ ≤ _ := div_le_div_of_nonneg_right (Real.one_le_rpow n1 e0.le) (by positivity)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine (FiniteMean.mono (g := fun w => 1-F (U w)) fun w => ?_).trans ?_
  · unfold Set.indicator; split_ifs with q
    · obtain ⟨j,hj⟩ := q
      rw [out _ j hj]; simp
    · exact sub_nonneg.mpr (m _).2
  · rw [FiniteMean.sub, integral_const, probReal_univ, one_smul]
    have a := mul_le_mul_of_nonneg_left error B0
    rw [← mul_div_assoc, mul_one] at a
    unfold P at *
    linarith [abs_le.mp diff]

theorem clipped_upper {K : ℝ} (b : Jet 3 K 1 ramp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ α : Γ × Fin 3,
      (∫ w, cutoff d (power θ) scale z n w *
        (clip (Real.log n) ((primary d (power θ) scale z o n w).1 α))^2 ∂tiltedLaw d (power θ) n) ≤
          1/((d:ℝ)-1)+C*(Real.log n)^2*((n:ℝ)^ε/power θ n) := by
  obtain ⟨C,C0,hC⟩ := Rate.entrance_power hd ho rad θ8 e0 eθ 0
  have kp := b.nonneg
  refine ⟨8*C*K^2,by positivity,?_⟩
  filter_upwards [hC, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n comp hl α
  let L := Real.log n
  change 1 ≤ L at hl
  let f (y : ℝ) := (clip L y)^2
  let H : (Γ × Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj α
  have hH : ‖H‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y α
  have a : Jet 3 (L*K) 1 (clip L) :=
    relax (clip_jet b hl) ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ hl⟩
  have j : Jet 3 (2^3*(L*K*(L*K))) 1 f := by simpa only [f,sq] using a.mul a zero_le_one
  have bd (k : ℕ) (hk : k ≤ 3) (y : Γ × Fin 3 → ℝ) :
      ‖iteratedFDeriv ℝ k (f ∘ H) y‖ ≤ 2^3*(L*K*(L*K)) := by
    rw [H.iteratedFDeriv_comp_right j.smooth y (by exact_mod_cast hk)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hH))).trans ?_)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    simpa using j.bound k hk (H y)
  let γ := gaussianReal 0 (1/((d:ℝ)-1)).toNNReal
  let U w := (primary d (power θ) scale z o n w).1 α
  let P := tiltedLaw d (power θ) n
  have g : (∫ y, f y ∂γ) ≤ 1/((d:ℝ)-1) := by
    have i : Integrable (fun y : ℝ => y^2) γ := (memLp_id_gaussianReal 2).integrable_sq
    have v := variance_id_gaussianReal (μ := 0) (v := (1/((d:ℝ)-1)).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal,
      Real.coe_toNNReal _ (by exact div_nonneg zero_le_one (by linarith))] at v
    refine (integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) i (.of_forall fun y => ?_)).trans_eq v
    rw [show f y = (y*window L y)^2 from rfl, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (window_mem L y).1 (window_mem L y).2)
  have dot : (∫ p, f p.1 ∂gaussPair (1/((d:ℝ)-1)) (1/√d)) = ∫ p, f p ∂γ := by
    unfold γ; rw [← gaussPair_fst hd, integral_map measurable_fst.aemeasurable j.smooth.continuous.aestronglyMeasurable]
  have diff : |(∫ w, f (U w) ∂P)-∫ p, f p ∂γ| ≤ C*(2^3*(L*K*(L*K)))*((n:ℝ)^ε/power θ n) := by
    rw [← dot, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← integral_complex_ofReal,
      ← integral_complex_ofReal]
    simpa only [Function.comp_apply, U, P, H, ContinuousLinearMap.proj_apply, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, one_mul] using! comp (f ∘ H) _ (j.smooth.comp H.contDiff) bd
  refine le_trans (b := ∫ w, f (U w) ∂P) (FiniteMean.mono fun w =>
    mul_le_of_le_one_left (sq_nonneg _) (cut_mem _ _).2) ?_
  change _ ≤ 1/((d:ℝ)-1)+8*C*K^2*L^2*((n:ℝ)^ε/power θ n)
  linarith [(abs_le.mp diff).2]

end SparseEdge.Limit.PathPolynomial
