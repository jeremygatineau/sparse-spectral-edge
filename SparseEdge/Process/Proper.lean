module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SparseEdge.Process.Gauss

@[expose] public section


/-! # The limiting configurations are genuine

Almost surely a configuration of `gaussLaw` has no mass at infinity (`gaussLaw_loss`), is not empty
(`gaussLaw_nonempty`) and has no point at zero (`gaussLaw_pos`). All three statements come from the loop equation.

The bound E (Tr K)³ ≤ C κ⁴ at widths κ ≥ 1 passes to the limit (`gaussLaw_moment`). Since Tr K ≥ κ² r for the mass r
at infinity, E r³ ≤ C κ⁻², so r = 0. The other two statements follow from the loop equation E e^{-λx} P = 0 of the limit
law, x = Tr K, when its parameters degenerate:

* κ = 1 and λ → ∞: the integrand converges to 1/c if the configuration is empty and to 0 otherwise;
* κ → 0 with λ = 1/2: it converges to -e^{-r/2} r² (r-(1-ϑ)/2), where r is now the number of points at zero.

The integrands are bounded uniformly (`loop_bound`), so these limits have mean zero (`integral_limit`). Each has a sign,
hence it vanishes almost surely. -/

open MeasureTheory Finset Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues

variable {N : Noise} {ϑ p c : ℝ}

/-! ### Mass at infinity -/

/-- **Third moments of all wide traces in the limit.** -/
theorem gaussLaw_moment (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ k in atTop, ∀ η : ℝ, 1 ≤ η →
      ∫ w, w.trace η^3 ∂(gaussCloud N p c k : Measure Cloud) ≤ C*η^4) ∧ ∀ η : ℝ, 1 ≤ η →
    Integrable (fun w => w.trace η^3) (gaussLaw N p c : Measure Cloud) ∧
      ∫ w, w.trace η^3 ∂(gaussLaw N p c : Measure Cloud) ≤ C*η^4 := by
  obtain ⟨C, C0, hC⟩ := gauss_cubic h hc p
  refine ⟨C, C0, hC, fun η he => ?_⟩
  have cont : Continuous fun w : Cloud => w.trace η^3 := (Cloud.continuous_trace η).pow 3
  have nn (w : Cloud) : 0 ≤ w.trace η^3 := pow_nonneg (w.integral_nonneg (weight_nonneg η)) 3
  have a : ∫⁻ w, .ofReal (w.trace η^3) ∂(gaussLaw N p c : Measure Cloud) ≤ .ofReal (C*η^4) := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure cont nn fun G hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (gauss_tendsto h hc p) hG).trans ?_
    refine liminf_le_of_frequently_le' (hC.mono fun k hk => ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (gaussCloud_integrable cont) (.of_forall nn)]
    exact ENNReal.ofReal_le_ofReal (hk η he)
  have i : Integrable (fun w : Cloud => w.trace η^3) (gaussLaw N p c : Measure Cloud) :=
    ⟨cont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall nn)).2 (a.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall nn)] at a
  exact ⟨i, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 a⟩

/-- The mass at infinity enters each trace with the weight κ². -/
lemma Cloud.loss_le_trace (w : Cloud) (κ : ℝ) : κ^2*w.loss ≤ w.trace κ := by
  have : weight κ origin = κ^2 := by simp [weight, origin]
  rw [mul_comm, ← this]
  exact le_add_of_nonneg_right (tsum_nonneg fun j => mul_nonneg (w.pt_nonneg j) (weight_nonneg κ _))

/-- **No mass at infinity**, because κ⁶ loss³ ≤ (Tr K)³ has mean O(κ⁴). -/
theorem gaussLaw_loss (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∀ᵐ w ∂(gaussLaw N p c : Measure Cloud), w.loss = 0 := by
  obtain ⟨C, -, -, hC⟩ := gaussLaw_moment h hc p
  have nn (w : Cloud) : 0 ≤ w.loss^3 := pow_nonneg w.loss_nonneg 3
  have le (κ : ℝ) (w : Cloud) : κ^6*w.loss^3 ≤ w.trace κ^3 :=
    (by ring : κ^6*w.loss^3 = (κ^2*w.loss)^3).trans_le
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg κ) w.loss_nonneg) (w.loss_le_trace κ) 3)
  have i : Integrable (fun w : Cloud => w.loss^3) (gaussLaw N p c : Measure Cloud) := (hC 1 le_rfl).1.mono'
    (Cloud.measurable_loss.pow_const 3).aestronglyMeasurable (.of_forall fun w => by
      simpa [Real.norm_of_nonneg (nn w)] using le 1 w)
  have b (n : ℕ) : ∫ w : Cloud, w.loss^3 ∂(gaussLaw N p c : Measure Cloud) ≤ C*(1/((n:ℝ)+1))^2 := by
    obtain ⟨j, b⟩ := hC ((n:ℝ)+1) (by simp)
    have := (integral_mono (i.const_mul (((n:ℝ)+1)^6)) j (le _)).trans b
    rw [integral_const_mul] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (by positivity : 0 < ((n:ℝ)+1)^6)
    field_simp
  have z := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C) b
  rw [zero_pow two_ne_zero, mul_zero] at z
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn i).1 (z.antisymm (integral_nonneg nn))] with w hw
  exact pow_eq_zero_iff three_ne_zero |>.1 hw

/-! ### Degenerate parameters -/

/-- The loop equation passes to pointwise limits, as long as κ ≤ 1 and λ ≥ 1/2. -/
lemma integral_limit (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) {κ l : ℕ → ℝ} (hκ : ∀ n, 0 < κ n ∧ κ n ≤ 1)
    (hl : ∀ n, 1/2 ≤ l n) {Φ : Cloud → ℝ} (lim : ∀ w, Tendsto (fun n =>
      loop ϑ (κ n^4*(1/c)) (κ n^2*(p/c)) 0 (l n) (w.power (κ n))) atTop (𝓝 (Φ w))) :
    Integrable Φ (gaussLaw N p c : Measure Cloud) ∧ ∫ w, Φ w ∂(gaussLaw N p c : Measure Cloud) = 0 := by
  have l0 (n) : 0 < l n := one_half_pos.trans_le (hl n)
  have meas (n) := (loop_continuous ϑ (κ n^4*(1/c)) (κ n^2*(p/c)) 0 (l n) (κ n)).aestronglyMeasurable
    (μ := (gaussLaw N p c : Measure Cloud))
  have hB (n) (w : Cloud) : ‖loop ϑ (κ n^4*(1/c)) (κ n^2*(p/c)) 0 (l n) (w.power (κ n))‖
      ≤ 1*(1/c)+1*|p/c| * 2+12*(1+|0|)^2*(1+2)^3 := by
    have m : 1/l n ≤ 2 := by rw [div_le_iff₀ (l0 n)]; linarith [hl n]
    refine (loop_bound h _ _ 0 (l0 n) _ w).trans ?_
    have := l0 n; have := (hκ n).1.le
    rw [abs_mul (κ n^2), abs_of_nonneg (by positivity : 0 ≤ κ n^4*(1/c)), abs_of_nonneg (sq_nonneg (κ n))]
    gcongr <;> exact pow_le_one₀ this (hκ n).2
  refine ⟨.of_bound (aestronglyMeasurable_of_tendsto_ae atTop meas (.of_forall lim)) _ (.of_forall fun w =>
    le_of_tendsto (lim w).norm (.of_forall fun n => hB n w)), ?_⟩
  have t := tendsto_integral_of_dominated_convergence _ meas (integrable_const _) (fun n => .of_forall (hB n))
    (.of_forall lim)
  simp only [gaussLaw_loop h hc p (hκ _).1 (l0 _)] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

/-- **The configuration is not empty.** -/
theorem gaussLaw_nonempty (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∀ᵐ w ∂(gaussLaw N p c : Measure Cloud), 0 < w.pt 0 := by
  have lim := integral_limit h hc p (κ := fun _ => 1) (l := fun n => n+1) (fun n => ⟨one_pos, le_rfl⟩)
    (fun n => by linarith [n.cast_nonneg (α := ℝ)]) (Φ := fun w => if w.mass = 0 then 1/c else 0) fun w => ?_
  · filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => by dsimp; split_ifs <;> positivity) lim.1).1 lim.2,
      gaussLaw_loss h hc p] with w hw lo
    refine (w.pt_nonneg 0).lt_of_ne' fun z => ?_
    have zero (j : ℕ) : w.pt j = 0 := ((w.pt_anti j.zero_le).trans_eq z).antisymm (w.pt_nonneg j)
    rw [ite_eq_left (by simpa [Cloud.loss, zero] using lo)] at hw
    exact (by positivity : 1/c ≠ 0) hw
  · have k0 (j) := (w.power_facts 1 j).1
    have k1 (j) := (w.power_facts 1 j).2.1
    have e : w.power 1 1 = w.mass := by rw [w.power_one, w.trace_one]
    simp only [e] at k1
    split_ifs with m
    · have z (j) : w.power 1 (j+1) = 0 := ((k1 j).trans_eq m).antisymm (k0 j)
      simp [loop, loopPoly, fun j => z (j+1), e, m]
    · have T : Tendsto (fun n : ℕ => w.mass*((n:ℝ)+1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (w.mass_nonneg.lt_of_ne' m)
      have E (i : ℕ) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp T
      let f (l : ℝ) := loopPoly ϑ (1^4*(1/c)) (1^2*(p/c)) 0 l (w.power 1)
      have eq (l : ℝ) : loop ϑ (1^4*(1/c)) (1^2*(p/c)) 0 l (w.power 1) = f 0*((w.mass*l)^0*Real.exp (-(w.mass*l)))
          +(f 1-f (-1))/(2*w.mass)*((w.mass*l)^1*Real.exp (-(w.mass*l)))
          +((f 1+f (-1))/2-f 0)/w.mass^2*((w.mass*l)^2*Real.exp (-(w.mass*l))) := by
        simp only [loop, e, f, loopPoly, show -l*w.mass = -(w.mass*l) by ring]
        field_simp; ring
      simp only [eq]
      simpa using (((E 0).const_mul _).add ((E 1).const_mul _)).add ((E 2).const_mul _)

/-- At narrow width only the points at zero contribute to the power sums. -/
lemma Cloud.power_narrow (w : Cloud) : Tendsto (fun n : ℕ => w.power (1/((n:ℝ)+1))) atTop
    (𝓝 fun _ => ∑' i, w.pt i*(if w.pt i = 1 then 1 else 0)) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  let κ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let f (n : ℕ) : C(Interval, ℝ) := weight (κ n)*level (κ n)^(j-1)
  have κ0 (n) : 0 < κ n := by positivity
  have κ1 (n) : κ n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have f0 (n) : 0 ≤ f n := fun x => mul_nonneg (weight_nonneg _ x) (pow_nonneg (level_nonneg _ x) _)
  have fw (n) : f n ≤ weight (κ n) := fun x =>
    mul_le_of_le_one_right (weight_nonneg _ x) (pow_le_one₀ (level_nonneg _ x) (level_le _ x))
  have f1 (n) : f n ≤ 1 := fun x => (fw n x).trans (div_le_one_of_le₀
    (by nlinarith [x.2.1, x.2.2, pow_le_one₀ (n := 2) (κ0 n).le (κ1 n)])
    (add_nonneg (sub_nonneg.2 x.2.2) (mul_nonneg (sq_nonneg _) x.2.1)))
  have t (x : Interval) : Tendsto (fun n => f n x) atTop (𝓝 (if x.1 = 1 then 1 else 0)) := by
    split_ifs with e
    · refine tendsto_const_nhds.congr fun n => ?_
      change 1 = κ n^2/(1-x.1+κ n^2*x.1)*(x.1*(κ n^2/(1-x.1+κ n^2*x.1)))^(j-1)
      simp [e, (κ0 n).ne']
    · have : ContinuousAt (fun t => t^2/(1-x.1+t^2*x.1)) 0 := by
        fun_prop (disch := simpa [sub_eq_zero] using Ne.symm e)
      exact squeeze_zero (f0 · x) (fw · x)
        ((this.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat).trans_eq (by simp))
  have := ((t origin).const_mul w.loss).add (tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n i => w.pt i*f n (w.ipt i)) w.pt_summable (fun i => (t (w.ipt i)).const_mul (w.pt i))
    (.of_forall fun n i => by
      rw [norm_mul, Real.norm_of_nonneg (w.pt_nonneg i), Real.norm_of_nonneg (r := f n _) (f0 n _)]
      exact mul_le_of_le_one_right (w.pt_nonneg i) (f1 n _)))
  refine this.trans_eq (congrArg 𝓝 ?_)
  rw [ite_eq_right (show origin.1 ≠ 1 from zero_ne_one), mul_zero, zero_add]; rfl

/-- **There is no point at zero.** -/
theorem gaussLaw_pos (h : Kind N ϑ) (hc : 0 < c) (p : ℝ) : ∀ᵐ w ∂(gaussLaw N p c : Measure Cloud), w.pt 0 < 1 := by
  let R (w : Cloud) : ℝ := ∑' i, w.pt i*(if w.pt i = 1 then 1 else 0)
  have dich (w : Cloud) : R w = 0 ∧ w.pt 0 < 1 ∨ 1 ≤ R w := by
    rcases (w.pt_le 0).lt_or_eq with l | e
    · refine .inl ⟨?_, l⟩
      simp [R, fun i => ((w.pt_anti (Nat.zero_le i)).trans_lt l).ne]
    · refine .inr ?_
      have nn (i) : 0 ≤ w.pt i*(if w.pt i = 1 then 1 else 0) := mul_nonneg (w.pt_nonneg i) (by split_ifs <;> simp)
      have s := w.pt_summable.of_nonneg_of_le nn fun i => mul_le_of_le_one_right (w.pt_nonneg i) (by split_ifs <;> simp)
      simpa [R, e] using s.le_tsum 0 fun i _ => nn i
  have gap (w : Cloud) (hw : 1 ≤ R w) : 0 < R w^2*(R w+ϑ-(1+ϑ)/2) := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mul_pos (by positivity) (by linarith)
  have lim := integral_limit h hc p (κ := fun n => 1/((n:ℝ)+1)) (l := fun n => 1/2)
    (fun n => ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩) (fun n => le_rfl)
    (Φ := fun w => -(Real.exp (-(R w/2))*(R w^2*(R w+ϑ-(1+ϑ)/2)))) fun w => ?_
  · obtain ⟨i, z⟩ := lim
    rw [integral_neg, neg_eq_zero, integral_eq_zero_iff_of_nonneg (fun w => ?_) (by simpa using i.neg)] at z
    · filter_upwards [z] with w hw
      exact (dich w).elim And.right fun r => absurd hw (mul_pos (Real.exp_pos _) (gap w r)).ne'
    · refine mul_nonneg (Real.exp_pos _).le ?_
      rcases dich w with ⟨r, -⟩ | r
      exacts [by simp [r], (gap w r).le]
  · have c : Continuous fun z : ℝ × (ℕ → ℝ) => loop ϑ (z.1^4*(1/c)) (z.1^2*(p/c)) 0 (1/2) z.2 := by
      simp only [loop, loopPoly]; fun_prop
    refine ((c.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds w.power_narrow)).trans_eq
      (congrArg 𝓝 ?_)
    change loop ϑ _ _ 0 (1/2) (fun _ => R w) = _
    simp only [loop, loopPoly, neg_mul, show 1/2*R w = R w/2 by ring]
    ring

end SparseEdge.MicroLaw.Process
