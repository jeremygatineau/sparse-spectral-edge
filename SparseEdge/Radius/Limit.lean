module

public import SparseEdge.Radius.Concentration

@[expose] public section


/-! # One configuration determines the parameter

Under the Ginibre edge law of parameter θ, almost surely (R(κ)-κ^(4/3))/κ^(2/3) → θ/3 as κ → ∞ (`excess_ae`). Along the
integers this follows from `concentration`, because the second moments of the errors are at most C κ^(-4/3), which is
summable. Between two integers R is monotone and κ^(4/3) changes by O(κ^(1/3)) (`tendsto_of_nat`).

So `param`, a measurable function on the space of configurations, is almost surely equal to θ (`param_ae`). -/
open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Radius
open MicroLaw MicroLaw.Process MicroLaw.Replace SingularValues

/-! ### From integers to real widths -/

/-- The deviation (f(κ)-κ^(4/3))/κ^(2/3). -/
def normalized (f : ℝ → ℝ) (κ : ℝ) : ℝ := (f κ-κ^(4/3:ℝ))/κ^(2/3:ℝ)

/-- A shift of the argument by at most one does not change the limit. -/
lemma tendsto_shift {f : ℝ → ℝ} {ℓ : ℝ} (h : Tendsto (fun n : ℕ => normalized f n) atTop (𝓝 ℓ)) {u : ℝ → ℕ}
    (hu : ∀ᶠ κ in atTop, |(u κ:ℝ)-κ| ≤ 1) :
    Tendsto (fun κ => (f (u κ)-κ^(4/3:ℝ))/κ^(2/3:ℝ)) atTop (𝓝 ℓ) := by
  have small (s : ℝ) (hs : 0 < s) : Tendsto (fun κ : ℝ => 3*κ^(-s)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hs).const_mul 3
  have r1 : Tendsto (fun κ => (u κ:ℝ)/κ) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    filter_upwards [hu, eventually_gt_atTop 0] with κ a k0
    rw [Real.norm_eq_abs, show (u κ:ℝ)/κ-1 = (u κ-κ)/κ by field_simp, abs_div, abs_of_pos k0, inv_eq_one_div]
    gcongr
  have top : Tendsto u atTop atTop := tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' (f₁ := fun κ : ℝ => κ-1) atTop
    (hu.mono fun κ a => by linarith [(abs_le.1 a).1]) (tendsto_atTop_add_const_right _ _ tendsto_id))
  have rest : Tendsto (fun κ => κ^(2/3:ℝ)*(((u κ:ℝ)/κ)^(4/3:ℝ)-1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small (1/3) (by norm_num))
    filter_upwards [hu, eventually_ge_atTop 2] with κ a k2
    have k0 : 0 < κ := by linarith
    have a' := abs_le.1 a
    have u0 : 0 < (u κ:ℝ) := by linarith
    have q0 : 0 < (u κ:ℝ)/κ := by positivity
    have e : |((u κ:ℝ)/κ)^(4/3:ℝ)-1| ≤ |((u κ:ℝ)/κ)^(2:ℝ)-1| := by
      rcases le_total ((u κ:ℝ)/κ) 1 with l | l
      · have x := Real.rpow_le_rpow_of_exponent_ge q0 l (show (4/3:ℝ) ≤ 2 by norm_num)
        have y := Real.rpow_le_one q0.le l (show (0:ℝ) ≤ 4/3 by norm_num)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have x := Real.rpow_le_rpow_of_exponent_le l (show (4/3:ℝ) ≤ 2 by norm_num)
        have y := Real.one_le_rpow l (show (0:ℝ) ≤ 4/3 by norm_num)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have e' : |((u κ:ℝ)/κ)^(2:ℝ)-1| ≤ 3/κ := by
      rw [Real.rpow_two, show ((u κ:ℝ)/κ)^2-1 = (u κ-κ)/κ*((u κ+κ)/κ) by field_simp; ring, abs_mul, abs_div,
        abs_of_pos k0, abs_of_pos (show 0 < ((u κ:ℝ)+κ)/κ by positivity)]
      calc _ ≤ 1/κ*3 := by
            gcongr
            rw [div_le_iff₀ k0]; linarith
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ κ^(2/3:ℝ)*(3/κ) := by gcongr; exact e.trans e'
      _ = 3*(κ^(2/3:ℝ)*κ^(-1:ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add k0]; norm_num
  have main := ((h.comp top).mul (r1.rpow_const (p := (2/3:ℝ)) (.inl one_ne_zero))).add rest
  rw [Real.one_rpow, mul_one, add_zero] at main
  refine main.congr' ?_
  filter_upwards [hu, eventually_ge_atTop 2] with κ a k2
  have k0 : 0 < κ := by linarith
  have u0 : 0 < (u κ:ℝ) := by linarith [(abs_le.1 a).1]
  have s : κ^(4/3:ℝ) = κ^(2/3:ℝ)*κ^(2/3:ℝ) := by rw [← Real.rpow_add k0]; norm_num
  simp only [Function.comp_apply, normalized, Real.div_rpow u0.le k0.le]
  have := Real.rpow_pos_of_pos k0 (2/3)
  have := Real.rpow_pos_of_pos u0 (2/3)
  rw [s]
  field_simp
  ring

/-- For a monotone function the limit along the integers is the limit along the reals. -/
lemma tendsto_of_nat {f : ℝ → ℝ} (mono : MonotoneOn f (Set.Ici 0)) {ℓ : ℝ}
    (h : Tendsto (fun n : ℕ => normalized f n) atTop (𝓝 ℓ)) : Tendsto (normalized f) atTop (𝓝 ℓ) := by
  have lo := tendsto_shift h (u := fun κ => ⌊κ⌋₊) ((eventually_ge_atTop 0).mono fun κ k0 =>
    abs_le.2 ⟨by linarith [Nat.lt_floor_add_one κ], by linarith [Nat.floor_le k0]⟩)
  have hi := tendsto_shift h (u := fun κ => ⌈κ⌉₊) ((eventually_ge_atTop 0).mono fun κ k0 =>
    abs_le.2 ⟨by linarith [Nat.le_ceil κ], by linarith [Nat.ceil_lt_add_one k0]⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 0] with κ k0 <;> unfold normalized <;> gcongr
  · exact mono (Set.mem_Ici.2 (Nat.cast_nonneg _)) k0 (Nat.floor_le k0)
  · exact mono k0 (Set.mem_Ici.2 (Nat.cast_nonneg _)) (Nat.le_ceil κ)

/-! ### The regularized count of a configuration -/

/-- The count increases with the width. -/
lemma trace_mono (w : Cloud) : MonotoneOn w.trace (Set.Ici 0) := fun κ hκ κ' hκ' le => by
  rcases (show 0 ≤ κ from hκ).eq_or_lt with rfl | k0
  · have : w.trace 0 = 0 := by
      rw [Cloud.trace, show weight 0 = 0 by ext; simp [weight], map_zero]
    rw [this]; exact w.integral_nonneg (weight_nonneg _)
  refine w.integral_mono fun x => ?_
  have k1 : 0 < κ' := k0.trans_le le
  have pos {k : ℝ} (hk : 0 < k) : 0 < 1-x.1+k^2*x.1 := by
    rcases x.2.2.eq_or_lt with e | l
    · rw [e]; positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 l) (mul_nonneg (sq_nonneg k) x.2.1)
  change κ^2/(1-x.1+κ^2*x.1) ≤ κ'^2/(1-x.1+κ'^2*x.1)
  rw [div_le_div_iff₀ (pos k0) (pos k1)]
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k0.le le 2) (sub_nonneg.2 x.2.2)
  linarith

/-- The deviation (R(κ)-κ^(4/3))/κ^(2/3) of the regularized count. -/
def excess (w : Cloud) : ℝ → ℝ := normalized w.trace

/-- **The parameter of a configuration**, 3 lim (R(κ)-κ^(4/3))/κ^(2/3). -/
def param (w : Cloud) : ℝ := 3*limsup (fun n : ℕ => excess w n) atTop

lemma measurable_excess (κ : ℝ) : Measurable fun w => excess w κ :=
  (((Cloud.continuous_trace κ).sub continuous_const).div_const _).measurable

lemma measurable_param : Measurable param := (Measurable.limsup fun n => measurable_excess (n:ℝ)).const_mul 3

lemma param_eq {w : Cloud} {θ : ℝ} (h : Tendsto (excess w) atTop (𝓝 (θ/3))) : param w = θ := by
  have := (h.comp tendsto_natCast_atTop_atTop).limsup_eq
  rw [param, show (fun n : ℕ => excess w n) = excess w ∘ Nat.cast from rfl, this]; ring

/-- The leading order of the regularized count. -/
lemma trace_ratio {w : Cloud} {θ : ℝ} (h : Tendsto (excess w) atTop (𝓝 θ)) :
    Tendsto (fun κ => w.trace κ/κ^(4/3:ℝ)) atTop (𝓝 1) := by
  have := (h.mul (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num))).const_add 1
  rw [mul_zero, add_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun κ k => ?_)
  have s : κ^(4/3:ℝ) = κ^(2/3:ℝ)*κ^(2/3:ℝ) := by rw [← Real.rpow_add k]; norm_num
  have p := Real.rpow_pos_of_pos k (2/3)
  simp only [excess, normalized, Real.rpow_neg k.le, s]
  generalize κ^(2/3:ℝ) = q at *
  field_simp
  ring

/-! ### Almost sure convergence -/

/-- Nonnegative functions with summable means tend to zero almost surely. -/
lemma ae_zero_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ} (nn : ∀ n ω, 0 ≤ f n ω)
    (i : ∀ n, Integrable (f n) μ) {b : ℕ → ℝ} (hb : Summable b) (le : ∀ n, ∫ ω, f n ω ∂μ ≤ b n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have m (n) : AEMeasurable (fun ω => ENNReal.ofReal (f n ω)) μ := (i n).1.aemeasurable.ennreal_ofReal
  have fin : ∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum m]
    refine ne_top_of_le_ne_top hb.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (i n) (.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal (le n)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) fin] with ω hω
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  exact this.congr fun n => ENNReal.toReal_ofReal (nn n ω)

/-- **One configuration determines the parameter.** Under the Ginibre edge law of parameter θ, almost surely
(R(κ)-κ^(4/3))/κ^(2/3) → θ/3 as κ → ∞ along the reals. -/
theorem excess_ae {N : Noise} {ϑ : ℝ} (h : Kind N ϑ) (θ : ℝ) :
    ∀ᵐ w ∂(ginibreEdge N θ : Measure Cloud), Tendsto (excess w) atTop (𝓝 (θ/3)) := by
  -- from the width K on the concentration bound applies
  obtain ⟨K, K1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, |θ|^3 ≤ (((n+K:ℕ):ℝ)^(1/3:ℝ))^2 := by
    have t : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))^2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (t.eventually_ge_atTop (|θ|^3))
    exact ⟨max K 1, le_max_right _ _, fun n => hK _ (by omega)⟩
  let κ (n : ℕ) : ℝ := (n+K:ℕ)
  have κ1 (n) : 1 ≤ κ n := by simp only [κ]; exact_mod_cast (by omega : 1 ≤ n+K)
  let t (n : ℕ) : ℝ := κ n^(1/3:ℝ)
  have t1 (n) : 1 ≤ t n := Real.one_le_rpow (κ1 n) (by norm_num)
  have pw (n m : ℕ) (s : ℝ) (e : (1/3:ℝ)*m = s) : t n^m = κ n^s := by
    rw [← e, Real.rpow_mul_natCast (zero_le_one.trans (κ1 n))]
  have e3 (n) : t n^3 = κ n := (pw n 3 1 (by norm_num)).trans (Real.rpow_one _)
  have dev (n) (w : Cloud) : (excess w (κ n)-θ/3)^2 = (w.trace (t n^3)-(t n^4+θ*t n^2/3))^2*(1/κ n^(4/3:ℝ)) := by
    have p2 := pw n 2 (2/3) (by norm_num)
    have p4 := pw n 4 (4/3) (by norm_num)
    have s0 := pow_pos (one_pos.trans_le (t1 n)) 2
    rw [excess, normalized, ← p2, ← p4, e3, show t n^4 = (t n^2)^2 by ring]
    generalize t n^2 = s, w.trace (κ n) = x at *
    rw [show (x-s^2)/s-θ/3 = (x-(s^2+θ*s/3))/s by field_simp; ring, div_pow]; ring
  have z := ae_zero_of_summable (μ := (ginibreEdge N θ : Measure Cloud)) (f := fun n w => (excess w (κ n)-θ/3)^2)
    (b := fun n => 350000*(1/κ n^(4/3:ℝ))) (fun _ _ => sq_nonneg _)
    (fun n => by simp only [dev]; exact (concentration h (t1 n) (hK n)).1.mul_const _)
    (((summable_nat_add_iff K).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1:ℝ) < 4/3))).mul_left _)
    (fun n => by
      have := one_pos.trans_le (κ1 n)
      simp only [dev, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (concentration h (t1 n) (hK n)).2 (by positivity))
  filter_upwards [z] with w hw
  refine tendsto_of_nat (trace_mono w) ((tendsto_add_atTop_iff_nat K).1 ?_)
  have := (tendsto_zero_iff_abs_tendsto_zero _).2 (by simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using hw.sqrt)
  have := this.add_const (θ/3)
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The parameter is a measurable function of the configuration, up to a null set. -/
theorem param_ae {N : Noise} {ϑ : ℝ} (h : Kind N ϑ) (θ : ℝ) : ∀ᵐ w ∂(ginibreEdge N θ : Measure Cloud), param w = θ :=
  (excess_ae h θ).mono fun _ => param_eq

end SparseEdge.Radius
