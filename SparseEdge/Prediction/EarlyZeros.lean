module

public import SparseEdge.Prediction.EarlyMass
public import SparseEdge.Prediction.EarlyMoment

@[expose] public section


/-! # The smoothed zeros leave every disk at the time n^θ

Let T = n^θ with 0 < θ ≤ 1/16 and let the width κ be 1 or T. The first moment formula, the limit of E W Y_w² and
∫ ∂̄f = 0 give E W μ_κ(f) → 0 for the smoothed zeros μ_κ and every test function f (`mean_mass`). So the mass of the
smoothed zeros on every disk tends to zero in probability (`mass_small`). -/
open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Prediction.Early
open MicroLaw MicroLaw.Drift MicroLaw.Closing Resolvent
open Eigen hiding dbar
open Nearby (slopeOf slope_ne dbar dbar_continuous dbar_support integral_dbar)
open Nearby.First (height shiftAt units Weighs first_moment_mass moments_tail weight_mean dbar_bound)

variable {θ : ℝ}

lemma nearby_zero (θ d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : nearbyAt θ d v 0 n A = units d (power θ n) v A := by
  rw [nearbyAt, zero_div, add_zero]; rfl

lemma power_time (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) (n : ℕ) : 0 ≤ power θ n ∧ power θ n ≤ Closing.time n := by
  refine ⟨(power_pos θ n).le, max_le (le_max_left _ _) ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow θ0.ne']; exact (time_pos 0).le
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) θ16).trans (le_max_right _ _)

/-- **The weighted mean of the smoothed zeros tends to zero**, for the widths κ = 1 and κ = T and one weight. -/
theorem mean_mass (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
    {ρ : ℝ} (ρ0 : 0 < ρ) : ∃ (W : ∀ n, Sample n → ℝ) (α : ℝ), Weighs d (power θ) v ρ α 40 W ∧
      ∀ (b : Bool) (f : ℂ → ℝ), Test f → tsupport f ⊆ closedBall 0 ρ → Tendsto (fun n =>
        ∫ A, W n A*∫ z, f z ∂pencilMass (width θ b n) (nearbyAt θ d (v n) 0 n A) (slopeOf n) ∂tiltedLaw d (power θ) n)
          atTop (𝓝 0) := by
  have θ8 : θ ≤ 1/8 := by linarith
  obtain ⟨W, α, β, D, β0, D0, w, M⟩ := first_moment hd (power_time θ0 θ16) (κ := width θ) (K := 1) width_one
    (fun b => by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
        with n hn
      have t := (power_time θ0 θ16 n).2.trans (max_le hn le_rfl)
      cases b; exacts [hn, t])
    (fun b n => by have := power_pos θ n; cases b <;> simp only [width, Bool.false_eq_true, ite_false, ite_true] <;> linarith)
    hv ρ0
  refine ⟨W, α, w, fun b f tf sf => ?_⟩
  have M := M b
  have sq {ε : ℝ} (hε : 0 < ε) := mean_square θ0 θ8 hd hv ρ0.le b w.nonneg w.le_one (weight_mean w)
    (fun ε hε => moments_tail β0 D0 M hε) hε
  have lev {ε : ℝ} (hε : 0 < ε) := mean_level θ0 b w.nonneg w.le_one (fun ε hε => sq hε) hε
  obtain ⟨S, hS⟩ := dbar_bound tf
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  obtain ⟨C, C0, first⟩ := first_moment_mass hv ρ0.le D0.le w.nonneg (width_one b) M tf sf hS
  let Y n (z : ℂ) (A : Sample n) := height d (power θ n) (width θ b n) (shiftAt (v n) z n) A
  let h n z := ∫ A, W n A*Y n z A^2 ∂tiltedLaw d (power θ) n
  let L : ℝ := if b then 1 else 0
  have cd := dbar_continuous tf
  have cs : HasCompactSupport (dbar f) := tf.compact.mono' fun z hz => by
    by_contra c; exact hz (dbar_support c)
  let V := volume.real (closedBall (0:ℂ) (ρ))
  have V0 : 0 ≤ V := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η := ε/(4*(S*V+1))
  have η0 : 0 < η := by positivity
  have ηS : S*V*η ≤ ε/4 := by
    calc _ = S*V/(S*V+1)*(ε/4) := by simp only [η]; field_simp
      _ ≤ 1*(ε/4) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  have t1 := ((tendsto_rpow_neg_atTop β0).comp tendsto_natCast_atTop_atTop)
  have t2 := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have t := (t1.add t2).const_mul C
  simp only [add_zero, mul_zero] at t
  filter_upwards [first, sq η0, lev (half_pos η0), t.eventually_le_const (show 0 < ε/4 by positivity)] with n first sq lev t
  have k0 := width_pos (θ := θ) b n
  have ch : Continuous (h n) := by
    simp only [h, integral_fintype .of_finite]
    exact continuous_finsetSum _ fun A _ =>
      (continuous_const.mul ((Nearby.First.height_continuous k0 d (power θ n) (v n) A).pow 2)).const_smul
        ((tiltedLaw d (power θ) n).real {A})
  -- the main term, since the integral of ∂̄f is zero
  have e : ∫ z, dbar f z*(h n z : ℂ) = ∫ z, dbar f z*((h n z-L : ℝ) : ℂ) := by
    have a : Integrable fun z => dbar f z*(h n z : ℂ) :=
      (cd.mul (Complex.continuous_ofReal.comp ch)).integrable_of_hasCompactSupport cs.mul_right
    have b : Integrable fun z => dbar f z*(L:ℂ) := (cd.integrable_of_hasCompactSupport cs).mul_const _
    have : ∫ z, dbar f z*(L:ℂ) = 0 := by rw [integral_mul_const, integral_dbar tf, zero_mul]
    calc _ = (∫ z, dbar f z*(h n z : ℂ))-∫ z, dbar f z*(L:ℂ) := by rw [this, sub_zero]
      _ = _ := by rw [← integral_sub a b]; congr 1; funext z; push_cast; ring
  have main : ‖∫ z, dbar f z*(h n z : ℂ)‖ ≤ ε/4 := by
    rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:ℂ) (ρ)) fun z hz => by
      rw [dbar_support fun c => hz (sf c), zero_mul]]
    refine (norm_setIntegral_le_of_norm_le_const (C := S*η) (isCompact_closedBall _ _).measure_lt_top fun z hz => ?_).trans
      (le_of_eq_of_le (by ring) ηS)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hS z) (sq z hz) (norm_nonneg _) S0
  have rot : ‖conj (v n)/π*∫ z, dbar f z*(h n z : ℂ)‖ ≤ ε/4 := by
    rw [norm_mul, norm_div, Complex.norm_conj, hv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans main
    rw [div_le_one Real.pi_pos]; linarith [Real.one_le_pi_div_two]
  -- the error term
  have err : 2*S/width θ b n*(∫ z in closedBall (0:ℂ) (ρ), ∫ A, W n A*Y n z A ∂tiltedLaw d (power θ) n) ≤ ε/4 := by
    have q := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0:ℂ) (ρ))
      (f := fun z => ∫ A, W n A*Y n z A ∂tiltedLaw d (power θ) n)
      (C := width θ b n*(η/2)) (isCompact_closedBall _ _).measure_lt_top fun z hz => by
        rw [Real.norm_of_nonneg (integral_nonneg fun A => mul_nonneg (w.nonneg n A) (height_nonneg _ _ b _ n A))]
        exact lev z hz
    calc _ ≤ 2*S/width θ b n*(width θ b n*(η/2)*V) := by gcongr; exact (le_abs_self _).trans q
      _ = S*V*η := by field_simp
      _ ≤ _ := ηS
  rw [dist_zero_right, ← Complex.norm_real]
  simp only [← nearby_zero] at first
  have t : C*((n:ℝ)^(-β)+(√(n:ℝ))⁻¹) ≤ ε/4 := t
  have := (norm_le_norm_sub_add _ _).trans (add_le_add (first.trans (add_le_add err t)) rot)
  exact this.trans_lt (by linarith)

/-- **The smoothed zeros leave every disk**, for the widths κ = 1 and κ = T. -/
theorem mass_small (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (b : Bool) : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop,
      pencilMass (width θ b x.1) (nearbyAt θ d (v x.1) 0 x.1 x.2) (slopeOf x.1) (closedBall 0 R) ≤ .ofReal δ := by
  obtain ⟨W, α, w, E⟩ := mean_mass θ0 θ16 hd hv (by positivity : 0 < R+2)
  let χ : ContDiffBump (0:ℂ) := ⟨R+1, R+2, by positivity, by linarith⟩
  have tχ : Test χ := ⟨χ.contDiff, χ.hasCompactSupport⟩
  have sχ : tsupport χ ⊆ closedBall 0 (R+2) := χ.tsupport_eq.le
  let m (x : Σ n, Sample n) : ℝ := ∫ z, χ z ∂pencilMass (width θ b x.1) (nearbyAt θ d (v x.1) 0 x.1 x.2) (slopeOf x.1)
  have m0 (x) : 0 ≤ m x := integral_nonneg fun _ => χ.nonneg
  have t1 := tendsto_of_mean (P := tiltedLaw d (power θ)) (f := fun x => W x.1 x.2*m x)
    (fun x => mul_nonneg (w.nonneg _ _) (m0 x)) (E b χ tχ sχ)
  have t2 : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, W x.1 x.2 = 1 := eventually_inProbability.2 w.lim
  filter_upwards [t1.eventually_le_const hδ, t2, tendsto_index.eventually (eventually_gt_atTop 0)] with x h1 h2 hn
  have g := girko_pencil (width_pos (θ := θ) b x.1) (slope_ne hn) (nearbyAt θ d (v x.1) 0 x.1 x.2)
  rw [h2, one_mul] at h1
  have := g.locallyFinite
  have i : Integrable χ (pencilMass (width θ b x.1) (nearbyAt θ d (v x.1) 0 x.1 x.2) (slopeOf x.1)) :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  rw [← ENNReal.ofReal_toReal (g.finite R).ne]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h1)
  rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (g.finite R).ne)) i
    fun x => indicator_le' (fun x hx => ((χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((mem_closedBall_zero_iff.1 hx).trans (by simp [χ])))).ge)) (fun x _ => χ.nonneg) x

end SparseEdge.Prediction.Early
