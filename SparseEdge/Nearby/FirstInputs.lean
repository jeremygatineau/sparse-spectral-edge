module

public import SparseEdge.Nearby.FirstMass
public import SparseEdge.Nearby.Data

@[expose] public section


/-! # The inputs of the data of the thinned graph

The hypothesis `Inputs` of `nearby_data` holds for every direction v on the unit circle, 1 and -1 included, and every disk
(`inputs`). The weight is that of `first_moment` for the two widths κ = 1 and κ = T. In the first moment of the smoothed zeros
the error κ⁻¹ ∫ E W Y_w dw tends to zero: for κ = T since E W Y_w is bounded, and for κ = 1 since Y_w → 0 in probability. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate Real NNReal
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw MicroLaw.Drift Eigen

lemma width_regime {κ : ℕ → ℝ} (h : Width κ) : Regime Closing.time κ where
  tilt n := ⟨(Closing.time_pos n).le, le_rfl⟩
  width := by cases h; exacts [.inl ⟨1, le_rfl, fun _ => rfl⟩, .inr rfl]
  slow := ⟨1, fun n => by have := Closing.time_pos n; cases h <;> linarith⟩

lemma level_eq (d : ℝ) (v w : ℂ) (κ : ℕ → ℝ) (n : ℕ) (A : Sample n) :
    level d v κ w n A = height d (Closing.time n) (κ n) (shiftAt v w n) A := rfl

lemma nearby_zero (d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : nearby d v 0 n A = units d (Closing.time n) v A := by
  rw [nearby, zero_div, add_zero]; rfl

lemma dbar_bound {f : ℂ → ℝ} (tf : Test f) : ∃ S, ∀ w, ‖dbar f w‖ ≤ S :=
  HasCompactSupport.exists_bound_of_continuous (tf.compact.mono' fun w hw => by
    by_contra c; exact hw (dbar_support c)) (dbar_continuous tf)

/-- A weight which tends to one in probability tends to one in the mean. -/
lemma weight_mean {d : ℝ} {s : ℕ → ℝ} {z : ℕ → ℂ} {ρ α K : ℝ} {W : ∀ n, Sample n → ℝ} (h : Weighs d s z ρ α K W) :
    Tendsto (fun n => ∫ A, W n A ∂tiltedLaw d s n) atTop (𝓝 1) := by
  have a : Tendsto (fun n => 1-(tiltedLaw d s n).real {A | W n A ≠ 1}) atTop (𝓝 1) := by simpa using h.lim.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have pt (A : Sample n) : 1-{A | W n A ≠ 1}.indicator 1 A ≤ W n A := by
      by_cases c : W n A = 1
      · rw [Set.indicator_of_notMem (by simpa using c), c]; norm_num
      · rw [Set.indicator_of_mem (by exact c)]; simpa using h.nonneg n A
    have := FiniteMean.mono (P := tiltedLaw d s n) pt
    rwa [FiniteMean.sub, FiniteMean.const, integral_indicator_one (Set.toFinite _).measurableSet] at this
  · have := FiniteMean.mono (P := tiltedLaw d s n) (h.le_one n)
    rwa [FiniteMean.const] at this

/-- The tail in the form with ε. -/
lemma moments_tail {d : ℝ} {s κ : ℕ → ℝ} {z : ℕ → ℂ} {ρ β D : ℝ} {W : ∀ n, Sample n → ℝ} (β0 : 0 < β) (D0 : 0 < D)
    (M : Moments d s κ z ρ β D W) {ε : ℝ} (hε : 0 < ε) : ∃ y : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ A, W n A*{A | y < height d (s n) (κ n) (shiftAt (z n) w n) A}.indicator
        (fun A => height d (s n) (κ n) (shiftAt (z n) w n) A^2) A ∂tiltedLaw d s n ≤ ε := by
  have t := ((tendsto_rpow_neg_atTop β0).comp tendsto_natCast_atTop_atTop).eventually_le_const
    (show 0 < ε/(2*D) by positivity)
  refine ⟨max D (2*D/ε), ?_⟩
  filter_upwards [M.tail, t] with n h t w hw
  refine (h w (mem_closedBall_zero_iff.1 hw) _ (le_max_left _ _)).trans ?_
  have a : 1/max D (2*D/ε) ≤ ε/(2*D) := by
    calc _ ≤ 1/(2*D/ε) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = _ := by field_simp
  calc _ ≤ D*(ε/(2*D)+ε/(2*D)) := by gcongr; exact t
    _ = _ := by field_simp; ring

/-- The error of the first moment of the smoothed zeros tends to zero for the two widths. -/
lemma mean_level {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1) {ρ β D : ℝ} (hρ : 0 ≤ ρ) (D0 : 0 < D)
    {W : ∀ n, Sample n → ℝ} (W0 : ∀ n A, 0 ≤ W n A) (W1 : ∀ n A, W n A ≤ 1) {κ : ℕ → ℝ} (hκ : Width κ)
    (M : Moments d Closing.time κ v ρ β D W) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (∫ A, W n A*level d (v n) κ w n A ∂tiltedLaw d Closing.time n)/κ n ≤ ε := by
  have split {n : ℕ} (w : ℂ) (t η : ℝ) (t0 : 0 < t) (η0 : 0 ≤ η) :
      ∫ A, W n A*level d (v n) κ w n A ∂tiltedLaw d Closing.time n ≤ η+(t*∫ A, W n A*level d (v n) κ w n A^2 ∂tiltedLaw d Closing.time n
        +1/t*(tiltedLaw d Closing.time n).real {A | ¬ level d (v n) κ w n A ≤ η}) := by
    rw [← integral_const_mul, ← integral_indicator_one (Set.toFinite {A | ¬ level d (v n) κ w n A ≤ η}).measurableSet,
      ← integral_const_mul, ← FiniteMean.add]
    have := FiniteMean.const (P := tiltedLaw d Closing.time n) η
    rw [← this, ← FiniteMean.add, this]
    refine FiniteMean.mono fun A => ?_
    have w0 := W0 n A; have w1 := W1 n A
    have Y0 := level_nonneg hκ (d := d) (v := v n) w n A
    have q : 0 ≤ t*(W n A*level d (v n) κ w n A^2) := by positivity
    by_cases c : level d (v n) κ w n A ≤ η
    · rw [Set.indicator_of_notMem (by simpa using c), mul_zero]
      have := mul_le_of_le_one_left Y0 w1
      linarith
    · rw [Set.indicator_of_mem (by exact c), Pi.one_apply, mul_one]
      have a : level d (v n) κ w n A ≤ t*level d (v n) κ w n A^2+1/t := by
        have e : t*level d (v n) κ w n A^2+1/t-level d (v n) κ w n A = ((t*level d (v n) κ w n A-1/2)^2+3/4)/t := by field_simp; ring
        have : 0 ≤ ((t*level d (v n) κ w n A-1/2)^2+3/4)/t := by positivity
        linarith
      have b := mul_le_mul_of_nonneg_left a w0
      have : W n A*(1/t) ≤ 1/t := mul_le_of_le_one_left (by positivity) w1
      nlinarith
  obtain ⟨L, -, -, one, lim⟩ := level_limit hd hv hv hρ hκ
  cases hκ
  · have L0 := one fun _ => rfl
    subst L0
    let t := ε/(3*D)
    let η := min (ε/3) (t*(ε/3))
    have t0 : 0 < t := by positivity
    have η0 : 0 < η := by positivity
    filter_upwards [lim η η0, M.second] with n l m w hw
    rw [div_one]
    refine (split w t η t0 η0.le).trans ?_
    have a : t*∫ A, W n A*level d (v n) (fun _ => 1) w n A^2 ∂tiltedLaw d Closing.time n ≤ ε/3 := by
      calc _ ≤ t*D := by gcongr; exact m w (mem_closedBall_zero_iff.1 hw)
        _ = _ := by simp only [t]; field_simp
    have b : 1/t*(tiltedLaw d Closing.time n).real {A | ¬ level d (v n) (fun _ => 1) w n A ≤ η} ≤ ε/3 := by
      have : (tiltedLaw d Closing.time n).real {A | ¬ level d (v n) (fun _ => 1) w n A ≤ η} ≤ η := by
        refine (measureReal_mono (s₂ := {A | ¬ |level d (v n) (fun _ => 1) w n A-0| ≤ η}) fun A hA hB => ?_).trans (l w hw)
        rw [sub_zero] at hB; exact hA ((le_abs_self _).trans hB)
      calc _ ≤ 1/t*(t*(ε/3)) := by gcongr; exact this.trans (min_le_right _ _)
        _ = _ := by field_simp
    have : η ≤ ε/3 := min_le_left _ _
    linarith
  · filter_upwards [M.second, Closing.time_large.eventually_ge_atTop ((D+1)/ε)] with n m T w hw
    have T0 := Closing.time_pos n
    rw [div_le_iff₀ T0]
    have s := split (n := n) w 1 0 one_pos le_rfl
    have a := m w (mem_closedBall_zero_iff.1 hw)
    have b : (tiltedLaw d Closing.time n).real {A | ¬ level d (v n) Closing.time w n A ≤ 0} ≤ 1 := measureReal_le_one
    have c := (div_le_iff₀ hε).1 T
    simp only [level_eq] at s b ⊢
    linarith

/-- **The inputs of the data of the thinned graph** hold for every unit direction and every disk. -/
theorem inputs {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ W, Inputs d v ρ W := by
  let κ : Bool → ℕ → ℝ := fun b => if b then Closing.time else fun _ => 1
  have wide (b : Bool) : Width (κ b) := by cases b; exacts [.one, .time]
  have ofW {k : ℕ → ℝ} (h : Width k) : ∃ b, k = κ b := by cases h; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨W, α, β, D, β0, D0, w, M⟩ := first_moment hd (fun n => ⟨(Closing.time_pos n).le, le_rfl⟩)
    (fun b => width_regime (wide b)) hv (by positivity : 0 < ρ+1)
  have sub : closedBall (0:ℂ) ρ ⊆ closedBall 0 (ρ+1) := closedBall_subset_closedBall (by linarith)
  refine ⟨W, w.nonneg, w.le_one, weight_mean w, fun k hk ε hε => ?_, fun k hk f tf f0 sf => ?_⟩
  · obtain ⟨b, rfl⟩ := ofW hk
    obtain ⟨y, h⟩ := moments_tail β0 D0 (M b) hε
    exact ⟨y, h.mono fun n h x hx => h x (sub hx)⟩
  · obtain ⟨b, rfl⟩ := ofW hk
    obtain ⟨S, hS⟩ := dbar_bound tf
    have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
    obtain ⟨C, C0, h⟩ := first_moment_mass hv (by positivity) D0.le w.nonneg (width_regime hk).one_le (M b) tf
      (sf.trans sub) hS
    simp only [nearby_zero]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let V := volume.real (closedBall (0:ℂ) (ρ+1))
    have V0 : 0 ≤ V := measureReal_nonneg
    have t1 := ((tendsto_rpow_neg_atTop β0).comp tendsto_natCast_atTop_atTop)
    have t2 := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    have t := (t1.add t2).const_mul C
    simp only [add_zero, mul_zero] at t
    filter_upwards [h, mean_level hd hv (by positivity) D0 w.nonneg w.le_one hk (M b)
      (show 0 < ε/(4*(2*S*V+1)) by positivity), t.eventually_le_const (show 0 < ε/4 by positivity)] with n h m t
    rw [dist_zero_right]
    refine h.trans_lt ?_
    have k0 := hk.pos n
    have int : ∫ x in closedBall (0:ℂ) (ρ+1), ∫ A, W n A*height d (Closing.time n) (κ b n) (shiftAt (v n) x n) A
        ∂tiltedLaw d Closing.time n ≤ κ b n*(ε/(4*(2*S*V+1)))*V := by
      have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0:ℂ) (ρ+1))
        (f := fun x => ∫ A, W n A*height d (Closing.time n) (κ b n) (shiftAt (v n) x n) A ∂tiltedLaw d Closing.time n)
        (C := κ b n*(ε/(4*(2*S*V+1)))) (isCompact_closedBall _ _).measure_lt_top fun x hx => by
          have p : 0 ≤ ∫ A, W n A*height d (Closing.time n) (κ b n) (shiftAt (v n) x n) A ∂tiltedLaw d Closing.time n :=
            integral_nonneg fun A => mul_nonneg (w.nonneg n A) (level_nonneg hk x n A)
          rw [Real.norm_of_nonneg p, mul_comm, ← div_le_iff₀ k0]
          exact m x hx
      exact (le_abs_self _).trans b
    have a : 2*S/κ b n*(∫ x in closedBall (0:ℂ) (ρ+1), ∫ A, W n A*height d (Closing.time n) (κ b n) (shiftAt (v n) x n) A
        ∂tiltedLaw d Closing.time n) ≤ ε/4 := by
      calc _ ≤ 2*S/κ b n*(κ b n*(ε/(4*(2*S*V+1)))*V) := by gcongr
        _ = 2*S*V/(2*S*V+1)*(ε/4) := by field_simp
        _ ≤ 1*(ε/4) := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    have t' : C*((n:ℝ)^(-β)+(√(n:ℝ))⁻¹) ≤ ε/4 := t
    linarith

/-- **The data of the thinned graph at nearby shifts**, without a hypothesis: for finitely many directions on the unit circle
the conclusions of `nearby_data` hold. -/
theorem thinned_data {d : ℝ≥0} (hd : 1 < (d:ℝ)) {Γ : Type*} [Finite Γ] {v : ℕ → Γ → ℂ} (hv : ∀ n r, ‖v n r‖ = 1) {u : ℂ}
    (hu : ‖u‖ = 1) :
    TendstoInDistribution (fun n A => (common d u n A, S d Closing.time n A)) atTop id (tiltedLaw d Closing.time)
      (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) ∧
    (∀ ρ ε, 0 ≤ ρ → 0 < ε → ∀ᶠ x in inProbability (tiltedLaw d Closing.time) atTop, DataOn d (v x.1) u ρ ε x.1 x.2) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : Γ) (w : ι → ℂ), ∀ᶠ x in inProbability (tiltedLaw d Closing.time) atTop,
      Pencil.Admissible (Closing.time x.1) (1/48) fun q => nearby d (v x.1 r) (w q) x.1 x.2 :=
  nearby_data hd hv hu fun r _ hρ => inputs hd (fun n => hv n r) hρ

end SparseEdge.Nearby.First
