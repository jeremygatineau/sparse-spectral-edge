module

public import SparseEdge.Nearby.DataMass
public import SparseEdge.Nearby.FirstInputs
public import SparseEdge.Prediction.EarlyShift

@[expose] public section


/-! # The normalized count at the time n^θ

Let T = n^θ with 0 < θ ≤ 1/8 and let the width κ be 1 or T (`width`). By the one-shift estimate the normalized count Y_w is
close to L = 0 for κ = 1 and to L = 1 for κ = T, uniformly in probability for w in a disk (`level_limit`). With a
weight W that makes Y_w² uniformly integrable, E W Y_w² → L² (`mean_square`), so E W Y_w/κ → 0 (`mean_level`). -/
open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Prediction.Early
open MicroLaw MicroLaw.Drift MicroLaw.Closing Resolvent Eigen
open Nearby (level_bounds)
open Nearby.First (height shiftAt units)

/-- The two widths κ = 1 and κ = T. -/
def width (θ : ℝ) (b : Bool) (n : ℕ) : ℝ := if b then power θ n else 1

variable {θ : ℝ}

lemma width_one (b : Bool) (n : ℕ) : 1 ≤ width θ b n := by cases b; exacts [le_rfl, power_one θ n]
lemma width_pos (b : Bool) (n : ℕ) : 0 < width θ b n := one_pos.trans_le (width_one b n)

lemma height_nonneg (d s : ℝ) (b : Bool) (z : ℂ) (n : ℕ) (A : Sample n) : 0 ≤ height d s (width θ b n) z A :=
  div_nonneg (reg_nonneg (width_pos b n) _) (width_pos b n).le

section
variable (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
include θ0 θ8 hd hv

/-- **The limit of Y_w**: zero at the width one and one at the width T. -/
lemma level_limit {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Bool) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
    (tiltedLaw d (power θ) n).real {A | ¬ |height d (power θ n) (width θ b n) (shiftAt (v n) w n) A-if b then 1 else 0| ≤ ε} ≤ ε := by
  let c := (d:ℝ)/(d-1)
  have c0 : 0 ≤ c := div_nonneg d.2 (by linarith)
  have T8 := power_large θ0
  -- a deterministic error on the good event
  let τ : ℕ → ℝ := fun n => (√(power θ n)+(2*ρ+c+2))/power θ n
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have a : Tendsto (fun n => (√(power θ n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp T8)
    have b : Tendsto (fun n => (√(power θ n))⁻¹+(2*ρ+c+2)/power θ n) atTop (𝓝 0) := by
      simpa using a.add ((tendsto_const_nhds (x := 2*ρ+c+2)).div_atTop T8)
    refine b.congr fun n => ?_
    simp only [τ]; rw [add_div (√(power θ n)), Real.sqrt_div_self', one_div]
  have t := eventually_inProbability.1 (trace_tight θ0 θ8 hd hv one_pos)
  simp only [one_mul] at t
  have p := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp T8
  filter_upwards [good_uniform θ0 θ8 hd hv hv hρ one_pos, t.eventually_le_const (half_pos hε),
    p.eventually_le_const (half_pos hε), hτ.eventually_le_const (half_pos hε), hτ.eventually_le_const one_pos] with n g t p τε τ1 w hw
  refine (measureReal_mono (s₂ := {A | ¬ Good θ d 1 (v n) (v n) w n A} ∪
    {A | ¬ |‖inverse θ d (v n) 0 n A‖^2-power θ n| ≤ √(power θ n)})
    fun A hA => ?_).trans ((measureReal_union_le _ _).trans (by linarith [(g w hw).trans p]))
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  refine hA (le_trans ?_ (by linarith : 2*τ n ≤ ε))
  obtain ⟨g, t⟩ := h
  -- the bounds of the scaled inverse
  have a : |(conj (v n)*w).re| ≤ ρ := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj, hv, one_mul]; exact mem_closedBall_zero_iff.1 hw)
  have a := abs_le.1 a
  have two := abs_le.1 g.two
  have four := (abs_le.1 g.four).2
  have t := abs_le.1 t
  have T0 := power_pos θ n
  have s1 : 1 ≤ √(power θ n) := Real.one_le_sqrt.2 (power_one θ n)
  have eτ : power θ n*τ n = √(power θ n)+(2*ρ+c+2) := by simp only [τ]; field_simp
  have cc : c = d/(d-1) := rfl
  obtain ⟨l0, l1, l2⟩ := level_bounds g.det T0
  rw [← inverse_eq] at l0 l1 l2
  cases b
  · have nn := height_nonneg (θ := θ) d (power θ n) false (shiftAt (v n) w n) n A
    have e : height d (power θ n) (width θ false n) (shiftAt (v n) w n) A = reg 1 (nearbyAt θ d (v n) w n A) := div_one _
    rw [ite_eq_right (by simp), sub_zero, abs_of_nonneg nn, e]
    have τ0 : power θ n ≤ power θ n*τ n*power θ n := by rw [eτ]; nlinarith
    refine l0.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have τ0 : 0 ≤ τ n := by simp only [τ]; positivity
    have e : height d (power θ n) (width θ true n) (shiftAt (v n) w n) A-1 =
        (reg (power θ n) (nearbyAt θ d (v n) w n A)-power θ n)/power θ n := by
      rw [sub_div, div_self T0.ne']; rfl
    refine le_trans ?_ (by linarith : τ n ≤ 2*τ n)
    rw [ite_eq_left rfl, e, abs_div, abs_of_pos T0]
    simp only [τ]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The weighted second moment of Y_w is constant in the limit**, uniformly for w in the disk. -/
theorem mean_square {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Bool) {W : ∀ n, Sample n → ℝ} (W0 : ∀ n A, 0 ≤ W n A) (W1 : ∀ n A, W n A ≤ 1)
    (mass : Tendsto (fun n => ∫ A, W n A ∂tiltedLaw d (power θ) n) atTop (𝓝 1))
    (tail : ∀ ε > 0, ∃ y : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ A, W n A*{A | y < height d (power θ n) (width θ b n) (shiftAt (v n) w n) A}.indicator
        (fun A => height d (power θ n) (width θ b n) (shiftAt (v n) w n) A^2) A ∂tiltedLaw d (power θ) n ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      |∫ A, W n A*height d (power θ n) (width θ b n) (shiftAt (v n) w n) A^2 ∂tiltedLaw d (power θ) n-if b then 1 else 0| ≤ ε := by
  obtain ⟨y, tail⟩ := tail (ε/4) (by positivity)
  let L : ℝ := if b then 1 else 0
  have L0 : 0 ≤ L := by simp only [L]; split_ifs <;> norm_num
  have L1 : L ≤ 1 := by simp only [L]; split_ifs <;> norm_num
  have L2 : L^2 = L := by simp only [L]; split_ifs <;> norm_num
  let y' := max y 2
  have y2 : 2 ≤ y' := le_max_right _ _
  let η := min 1 (ε/(4*(y'^2+4)))
  have η0 : 0 < η := by positivity
  have ηε : η*(y'^2+4) ≤ ε/4 := by
    calc _ ≤ ε/(4*(y'^2+4))*(y'^2+4) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have m := (mass.const_sub 1).eventually_le_const (u := ε/4) (by simpa using by positivity)
  filter_upwards [tail, level_limit θ0 θ8 hd hv hρ b η0, m] with n tail lim m w hw
  set P := tiltedLaw d (power θ) n
  let Y (A : Sample n) := height d (power θ n) (width θ b n) (shiftAt (v n) w n) A
  let B : Set (Sample n) := {A | ¬ |Y A-L| ≤ η}
  have p (A) : |W n A*Y A^2-L^2| ≤ W n A*{A | y < Y A}.indicator (fun A => Y A^2) A+(y'^2+1)*B.indicator 1 A+3*η+
      (1-W n A) := by
    have w0 := W0 n A
    have w1 := W1 n A
    have Y0 : 0 ≤ Y A := height_nonneg _ _ b _ n A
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
    have : P.real B ≤ η := lim w hw
    have : (y'^2+1)*P.real B ≤ (y'^2+1)*η := by gcongr
    have tl : ∫ A, W n A*{A | y < Y A}.indicator (fun A => Y A^2) A ∂P ≤ ε/4 := tail w hw
    linarith
  rwa [FiniteMean.sub, FiniteMean.const, L2] at one

omit θ8 hd hv in
/-- The error E W Y_w/κ of the first moment of the smoothed zeros tends to zero for the two widths. -/
lemma mean_level {ρ : ℝ} (b : Bool) {W : ∀ n, Sample n → ℝ} (W0 : ∀ n A, 0 ≤ W n A) (W1 : ∀ n A, W n A ≤ 1)
    (sq : ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      |∫ A, W n A*height d (power θ n) (width θ b n) (shiftAt (v n) w n) A^2 ∂tiltedLaw d (power θ) n-if b then 1 else 0| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (∫ A, W n A*height d (power θ n) (width θ b n) (shiftAt (v n) w n) A ∂tiltedLaw d (power θ) n) ≤ width θ b n*ε := by
  have split {n : ℕ} (w : ℂ) {t : ℝ} (t0 : 0 < t) :
      ∫ A, W n A*height d (power θ n) (width θ b n) (shiftAt (v n) w n) A ∂tiltedLaw d (power θ) n ≤
        t+1/t*∫ A, W n A*height d (power θ n) (width θ b n) (shiftAt (v n) w n) A^2 ∂tiltedLaw d (power θ) n := by
    rw [← integral_const_mul]
    have c := FiniteMean.const (P := tiltedLaw d (power θ) n) t
    rw [← c, ← FiniteMean.add, c]
    refine FiniteMean.mono fun A => ?_
    have w0 := W0 n A; have w1 := W1 n A
    generalize height d (power θ n) (width θ b n) (shiftAt (v n) w n) A = Y
    have a : Y ≤ t+1/t*Y^2 := by
      have e : t+1/t*Y^2-Y = ((t-Y/2)^2+3/4*Y^2)/t := by field_simp; ring
      have : 0 ≤ ((t-Y/2)^2+3/4*Y^2)/t := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left a w0
    have := mul_le_of_le_one_left t0.le w1
    linarith
  cases b
  · filter_upwards [sq ((ε/2)^2) (by positivity)] with n h w hw
    refine (split w (half_pos hε)).trans ?_
    have := (abs_le.1 (h w hw)).2
    simp only [Bool.false_eq_true, ite_false, sub_zero] at this
    calc _ ≤ ε/2+1/(ε/2)*(ε/2)^2 := by gcongr
      _ = 1*ε := by field_simp; ring
  · filter_upwards [sq 1 one_pos, (power_large θ0).eventually_ge_atTop (3/ε)] with n h T w hw
    refine (split w one_pos).trans ?_
    have := (abs_le.1 (h w hw)).2
    simp only [ite_true] at this
    have := (div_le_iff₀ hε).1 T
    change _ ≤ power θ n*ε
    linarith

end

end SparseEdge.Prediction.Early
