module

public import SparseEdge.Nearby.DataInputs

@[expose] public section


/-! # The smoothed zeros leave every disk

By the one-shift estimate the normalized count Y_w is close to a constant L, with L = 0 at the width one and
L = 1 at the width T, uniformly in probability for w in a disk (`level_limit`). With the uniform integrability
this gives E W Y_w² → L² (`mean_square`). So the first moment formula and ∫ ∂̄f = 0 give E W μ_κ(f) → 0 for
f ≥ 0, and the mass of the smoothed zeros on every disk tends to zero in probability (`mass_small`). -/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing Resolvent Eigen

/-- The limit of Y_w: zero at the width one and one at the width T. -/
lemma level_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {κ : ℕ → ℝ}
    (hκ : Width κ) : ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ ((∀ n, κ n = 1) → L = 0) ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (tiltedLaw d time n).real {A | ¬ |level d (v n) κ w n A-L| ≤ ε} ≤ ε := by
  let c := (d:ℝ)/(d-1)
  -- a deterministic error on the good event
  let τ : ℕ → ℝ := fun n => (√(time n)+(2*ρ+c+2))/time n
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have a : Tendsto (fun n => (√(time n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp time_large)
    have b : Tendsto (fun n => (√(time n))⁻¹+(2*ρ+c+2)/time n) atTop (𝓝 0) := by
      simpa using a.add ((tendsto_const_nhds (x := 2*ρ+c+2)).div_atTop time_large)
    refine b.congr fun n => ?_
    simp only [τ]; rw [add_div (√(time n)), Real.sqrt_div_self', one_div]
  have c0 : 0 ≤ c := div_nonneg d.2 (by linarith)
  have event {L : ℝ} (det : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ, ∀ A, Good d 1 (u n) (v n) w n A →
      |‖inverse d (u n) 0 n A‖^2-time n| ≤ √(time n) → |level d (v n) κ w n A-L| ≤ 2*τ n) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ, (tiltedLaw d time n).real {A | ¬ |level d (v n) κ w n A-L| ≤ ε} ≤ ε := by
    have t := eventually_inProbability.1 (trace_tight hd hu one_pos)
    simp only [one_mul] at t
    have p := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp time_large
    filter_upwards [det, good_uniform hd hu hv hρ one_pos, t.eventually_le_const (half_pos hε),
      p.eventually_le_const (half_pos hε), hτ.eventually_le_const (half_pos hε)] with n det g t p τ w hw
    refine (measureReal_mono (s₂ := {A | ¬ Good d 1 (u n) (v n) w n A} ∪ {A | ¬ |‖inverse d (u n) 0 n A‖^2-time n| ≤ √(time n)})
      fun A hA => ?_).trans ((measureReal_union_le _ _).trans (by linarith [(g w hw).trans p]))
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hA ((det w hw A h.1 h.2).trans (by linarith))
  -- the bounds of the scaled inverse on the good event
  have bounds (n : ℕ) (w : ℂ) (hw : w ∈ closedBall (0:ℂ) ρ) (A : Sample n) (g : Good d 1 (u n) (v n) w n A)
      (t : |‖inverse d (u n) 0 n A‖^2-time n| ≤ √(time n)) :
      |‖inverse d (v n) w n A‖^2-time n| ≤ √(time n)+(2*ρ+1) ∧
        ‖inverse d (v n) w n A*(inverse d (v n) w n A)ᴴ‖^2 ≤ c+1 := by
    have a : |(conj (v n)*w).re| ≤ ρ := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj, hv, one_mul]; exact mem_closedBall_zero_iff.1 hw)
    have a := abs_le.1 a
    have b := abs_le.1 g.two
    have t := abs_le.1 t
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by have := (abs_le.1 g.four).2; simp only [c]; linarith⟩
  cases hκ
  · refine ⟨0, le_rfl, zero_le_one, fun _ => rfl, event ?_⟩
    filter_upwards [time_large.eventually_ge_atTop 1, hτ.eventually_le_const one_pos] with n T1 τ1 w hw A g t
    obtain ⟨b, -⟩ := bounds n w hw A g t
    have T0 := time_pos n
    have l := (level_bounds g.det T0).1
    rw [← inverse_eq] at l
    have nn := level_nonneg .one (d := d) (v := v n) w n A
    have e : level d (v n) (fun _ => 1) w n A = reg 1 (nearby d (v n) w n A) := div_one _
    rw [sub_zero, abs_of_nonneg nn, e]
    have s1 : 1 ≤ √(time n) := Real.one_le_sqrt.2 T1
    have : time n*τ n = √(time n)+(2*ρ+c+2) := by simp only [τ]; field_simp
    have τ0 : time n ≤ time n*τ n*time n := by rw [this]; nlinarith
    refine l.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := (abs_le.1 b).2
    nlinarith
  · have large : ¬∀ n, time n = 1 := fun h => by
      obtain ⟨n, hn⟩ := (time_large.eventually_gt_atTop 1).exists
      exact hn.ne' (h n)
    refine ⟨1, zero_le_one, le_rfl, fun h => (large h).elim, event (.of_forall fun n w hw A g t => ?_)⟩
    obtain ⟨b, q⟩ := bounds n w hw A g t
    have T0 := time_pos n
    obtain ⟨-, l1, l2⟩ := level_bounds g.det T0
    rw [← inverse_eq] at l1 l2
    have b := abs_le.1 b
    have : τ n = (√(time n)+(2*ρ+c+2))/time n := rfl
    have e : level d (v n) time w n A-1 = (reg (time n) (nearby d (v n) w n A)-time n)/time n := by
      rw [level, sub_div, div_self T0.ne']
    have s0 := Real.sqrt_nonneg (time n)
    have τ0 : 0 ≤ τ n := by rw [this]; positivity
    refine le_trans ?_ (by linarith : τ n ≤ 2*τ n)
    rw [e, abs_div, abs_of_pos T0, this]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The weighted second moment of Y_w is constant in the limit**, uniformly for w in the disk. -/
theorem mean_square {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {κ : ℕ → ℝ} (hκ : Width κ)
    {W : ∀ n, Sample n → ℝ} (inp : Inputs d v ρ W) : ∃ L : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      |∫ A, W n A*level d (v n) κ w n A^2 ∂tiltedLaw d time n-L| ≤ ε := by
  obtain ⟨L, L0, L1, -, lim⟩ := level_limit hd hv hv hρ hκ
  refine ⟨L^2, fun ε hε => ?_⟩
  obtain ⟨y, tail⟩ := inp.tail κ hκ (ε/4) (by positivity)
  let y' := max y 2
  have y2 : 2 ≤ y' := le_max_right _ _
  let η := min 1 (ε/(4*(y'^2+4)))
  have η0 : 0 < η := by positivity
  have ηε : η*(y'^2+4) ≤ ε/4 := by
    calc _ ≤ ε/(4*(y'^2+4))*(y'^2+4) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have m := (inp.mass.const_sub 1).eventually_le_const (u := ε/4) (by simpa using by positivity)
  filter_upwards [tail, lim η η0, m] with n tail lim m w hw
  set P := tiltedLaw d time n
  let Y := level d (v n) κ w n
  let B : Set (Sample n) := {A | ¬ |Y A-L| ≤ η}
  have p (A) : |W n A*Y A^2-L^2| ≤ W n A*{A | y < Y A}.indicator (fun A => Y A^2) A+(y'^2+1)*B.indicator 1 A+3*η+
      (1-W n A) := by
    have w0 := inp.nonneg n A
    have w1 := inp.le_one n A
    have Y0 : 0 ≤ Y A := level_nonneg hκ w n A
    have LL : L^2 ≤ 1 := pow_le_one₀ L0 L1
    have η1 : η ≤ 1 := min_le_left _ _
    have LL0 := sq_nonneg L
    by_cases b : A ∈ B
    · rw [indicator_of_mem b, Pi.one_apply]
      by_cases h : y < Y A
      · rw [indicator_of_mem (by exact h)]
        have := mul_nonneg w0 (sq_nonneg (Y A))
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · rw [indicator_of_notMem (by exact h)]
        have : Y A^2 ≤ y'^2 := pow_le_pow_left₀ Y0 ((not_lt.1 h).trans (le_max_left _ _)) 2
        have := mul_nonneg w0 (sq_nonneg (Y A))
        have : W n A*Y A^2 ≤ Y A^2 := mul_le_of_le_one_left (sq_nonneg _) w1
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · have h : |Y A-L| ≤ η := not_not.1 b
      have h := abs_le.1 h
      have i : 0 ≤ W n A*{A | y < Y A}.indicator (fun A => Y A^2) A :=
        mul_nonneg w0 (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      rw [indicator_of_notMem b]
      have q : |Y A^2-L^2| ≤ 3*η := by
        rw [show Y A^2-L^2 = (Y A-L)*(Y A+L) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Y A+L), mul_comm 3]
        exact mul_le_mul (abs_le.2 h) (by linarith) (by linarith) η0.le
      have q := abs_le.1 q
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have one : |∫ A, (W n A*Y A^2-L^2) ∂P| ≤ ε := by
    refine (FiniteMean.abs_le p).trans ?_
    have iB : ∫ A, B.indicator (1 : Sample n → ℝ) A ∂P = P.real B :=
        integral_indicator_one (Set.toFinite _).measurableSet
    rw [FiniteMean.add, FiniteMean.add, FiniteMean.add, integral_const_mul, iB, FiniteMean.const]
    have m' : ∫ A, 1-W n A ∂P ≤ ε/4 := by rw [FiniteMean.sub, FiniteMean.const]; exact m
    have := lim w hw
    have : (y'^2+1)*P.real B ≤ (y'^2+1)*η := by gcongr
    have tl : ∫ A, W n A*{A | y < Y A}.indicator (fun A => Y A^2) A ∂P ≤ ε/4 := tail w hw
    linarith
  rwa [FiniteMean.sub, FiniteMean.const] at one

/-- The count is continuous in the shift. -/
lemma level_continuous (d : ℝ) (v : ℂ) {κ : ℕ → ℝ} (hκ : Width κ) (n : ℕ) (A : Sample n) :
    Continuous fun w => level d v κ w n A := by
  have κ0 := hκ.pos n
  have g : Continuous (Resolvent.gram (κ n) : Matrix (Fin n) (Fin n) ℂ → _) := by unfold Resolvent.gram; fun_prop
  have k : Continuous (K (κ n) : Matrix (Fin n) (Fin n) ℂ → _) := by
    have e (Q : Matrix (Fin n) (Fin n) ℂ) :
        K (κ n) Q = (Resolvent.gram (κ n) Q).det⁻¹ • (Resolvent.gram (κ n) Q).adjugate := by
      unfold K; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [funext e]
    exact (g.matrix_det.inv₀ fun Q => (gram_unit κ0 Q).ne_zero).smul g.matrix_adjugate
  have p : Continuous fun w => nearby d v w n A := by
    rw [← funext fun w => nearby_pencil d v w n A]; unfold pencil; fun_prop
  unfold level
  simp only [reg_trace κ0]
  exact (continuous_const.mul (Complex.continuous_re.comp (k.comp p).matrix_trace)).div_const _

/-- **The smoothed zeros leave every disk.** -/
theorem mass_small {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1) {R : ℝ} (hR : 0 ≤ R) {κ : ℕ → ℝ} (hκ : Width κ)
    {W : ∀ n, Sample n → ℝ} (inp : Inputs d v (R+2) W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in inProbability (tiltedLaw d time) atTop,
      pencilMass (κ x.1) (nearby d (v x.1) 0 x.1 x.2) (slopeOf x.1) (closedBall 0 R) ≤ .ofReal δ := by
  let χ : ContDiffBump (0:ℂ) := ⟨R+1, R+2, by positivity, by linarith⟩
  have tχ : Test χ := ⟨χ.contDiff, χ.hasCompactSupport⟩
  have sχ : tsupport χ ⊆ closedBall 0 (R+2) := χ.tsupport_eq.le
  obtain ⟨L, lim⟩ := mean_square hd hv (by positivity) hκ inp
  let h n w := ∫ A, W n A*level d (v n) κ w n A^2 ∂tiltedLaw d time n
  let m (x : Σ n, Sample n) : ℝ := ∫ w, χ w ∂pencilMass (κ x.1) (nearby d (v x.1) 0 x.1 x.2) (slopeOf x.1)
  have ch n : Continuous (h n) := by
    simp only [h, integral_fintype .of_finite]
    refine continuous_finsetSum _ fun A _ => ?_
    have := level_continuous d (v n) hκ n A
    fun_prop
  have cd := dbar_continuous tχ
  have cs : HasCompactSupport (dbar χ) := χ.hasCompactSupport.mono' fun w hw => by
    by_contra c; exact hw (dbar_support c)
  have int : Tendsto (fun n => ∫ w, dbar χ w*(h n w : ℂ)) atTop (𝓝 0) := by
    have id := cd.norm.integrable_of_hasCompactSupport (μ := volume) cs.norm
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let I := ∫ w, ‖dbar χ w‖
    have I0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    filter_upwards [lim (ε/(2*(I+1))) (by positivity)] with n hn
    have e : ∫ w, dbar χ w*(h n w : ℂ) = ∫ w, dbar χ w*((h n w-L : ℝ) : ℂ) := by
      have a : Integrable fun w => dbar χ w*(h n w : ℂ) :=
        (cd.mul (Complex.continuous_ofReal.comp (ch n))).integrable_of_hasCompactSupport cs.mul_right
      have b : Integrable fun w => dbar χ w*(L:ℂ) := (cd.integrable_of_hasCompactSupport cs).mul_const _
      have : ∫ w, dbar χ w*(L:ℂ) = 0 := by rw [integral_mul_const, integral_dbar tχ, zero_mul]
      calc _ = (∫ w, dbar χ w*(h n w : ℂ))-∫ w, dbar χ w*(L:ℂ) := by rw [this, sub_zero]
        _ = _ := by rw [← integral_sub a b]; congr 1; funext w; push_cast; ring
    rw [dist_zero_right, e]
    calc _ ≤ ∫ w, ‖dbar χ w‖*(ε/(2*(I+1))) := by
          refine norm_integral_le_of_norm_le (id.mul_const _) (.of_forall fun w => ?_)
          rw [norm_mul, Complex.norm_real]
          by_cases c : w ∈ tsupport χ
          · gcongr; exact hn w (sχ c)
          · rw [dbar_support c]; simp
      _ = I*(ε/(2*(I+1))) := integral_mul_const _ _
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have E : Tendsto (fun n => ∫ A, W n A*m ⟨n, A⟩ ∂tiltedLaw d time n) atTop (𝓝 0) := by
    have rot : Tendsto (fun n => conj (v n)/π*∫ w, dbar χ w*(h n w : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (.of_forall fun n => ?_) (by simpa using int.norm.const_mul (1/π))
      rw [norm_mul, norm_div, Complex.norm_conj, hv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
    have a := (inp.mean κ hκ χ tχ (fun _ => χ.nonneg) sχ).add rot
    simp only [add_zero, h, sub_add_cancel] at a
    exact (Complex.continuous_re.tendsto 0).comp a
  have m0 (x) : 0 ≤ m x := integral_nonneg fun _ => χ.nonneg
  have t1 := tendsto_of_mean (P := tiltedLaw d time) (f := fun x => W x.1 x.2*m x)
    (fun x => mul_nonneg (inp.nonneg _ _) (m0 x)) E
  have t2 := tendsto_of_mean (P := tiltedLaw d time) (f := fun x => 1-W x.1 x.2)
    (fun x => sub_nonneg.2 (inp.le_one _ _)) (by
      have := inp.mass.const_sub 1
      rw [sub_self] at this
      exact this.congr fun n => by rw [FiniteMean.sub, FiniteMean.const])
  filter_upwards [t1.eventually_le_const (half_pos hδ), t2.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    tendsto_index.eventually (eventually_gt_atTop 0)] with x h1 h2 hn
  have g := girko_pencil (hκ.pos x.1) (slope_ne hn) (nearby d (v x.1) 0 x.1 x.2)
  have small : m x ≤ δ := by nlinarith [m0 x]
  have := g.locallyFinite
  have i : Integrable χ (pencilMass (κ x.1) (nearby d (v x.1) 0 x.1 x.2) (slopeOf x.1)) :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  rw [← ENNReal.ofReal_toReal (g.finite R).ne]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ small)
  rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (g.finite R).ne)) i
    fun x => indicator_le' (fun x hx => ((χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((mem_closedBall_zero_iff.1 hx).trans (by simp [χ])))).ge)) (fun x _ => χ.nonneg) x

end SparseEdge.Nearby
