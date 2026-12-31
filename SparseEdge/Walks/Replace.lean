module

public import SparseEdge.Noise.TypicalRates
public import SparseEdge.Walks.Interface
public import SparseEdge.Walks.Moment
public import SparseEdge.Walks.ReplaceWeight
public import SparseEdge.Walks.ReplaceWords

@[expose] public section


/-! # Replacement with walks

`walk_replacement` proves `WalkReplacement`: in a test of the counts and of the walk statistic the removed edges can be
replaced by Gaussian noise. The statistic is not a coordinate of the test. A function of it is a weight in the
interpolation of `Noise/FlowTotal`, since it depends on the coins only.

The weight at time `s` is `g(S̃_s)`, where `S̃_s` is the polynomial in the entries centered at `p_s` with the coefficients
of the walk statistic at time 0. Three facts suffice.

* `S̃_s` has no drift (`poly_deriv`), at time 0 it is the walk statistic, and at time `T` it is close to it, because
  the coefficients at the two times agree up to a factor tending to one (`frozen_close`).
* The squares of its jumps sum up to at most `k E S̃_s²/√n` per unit time (`cut_sq`), and `E S̃_s² ≤ E S̃_0²`.
* The squares of the jumps of the test of the counts sum up to O(1) per unit time (`sample_jump`).

By Cauchy–Schwarz the new terms are O(n^(-1/4)) per unit time, and `T ≤ n^(1/8)`. No bound for the degrees and no
estimate of walks with repeated edges is needed. The only input on walks is a bound for the second moment of
the statistic of the sparse matrix (`walkStat_second_moment`). -/
open MeasureTheory Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Process SingularValues Resolvent

/-! ### The entry probability at the two ends -/

lemma tilt_zero {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) : (tilt d 0 n : ℝ) = d/n := by
  simp [tilt_formula hd hn]

/-- Positive sequences with ratio tending to one. -/
lemma near_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Near (max (x/y) (y/x)) x y :=
  ⟨hx.le, hy.le, (div_le_iff₀ hy).1 (le_max_left _ _), (div_le_iff₀ hx).1 (le_max_right _ _)⟩

/-- **The factors of the coefficients** at the two ends agree up to a factor tending to one. -/
lemma factors_limit {d : ℝ} (hd : 0 < d) {T : ℕ → ℝ} (h : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 1) ∧ ∀ᶠ n : ℕ in atTop, Factors (ρ n) (d/n) (tilt d (T n) n) := by
  let p (n : ℕ) : ℝ := d/n
  let q (n : ℕ) : ℝ := tilt d (T n) n
  let v (x : ℝ) := x*(1-x)
  let u (x : ℝ) := 1-2*x
  have nn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto p atTop (𝓝 0) := tendsto_const_nhds.div_atTop nn
  have deg := tilt_degree hd h
  have hq : Tendsto q atTop (𝓝 0) := by
    refine (deg.div_atTop nn).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [q]; field_simp
  have one {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (a : ℝ) : Tendsto (fun n => 1-a*x n) atTop (𝓝 1) := by
    simpa using (hx.const_mul a).const_sub 1
  have rp : Tendsto (fun n => p n/q n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := d)).div deg hd.ne'
    rw [div_self hd.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [p, q, Pi.div_apply]; field_simp
  have rv : Tendsto (fun n => v (p n)/v (q n)) atTop (𝓝 1) := by
    have := rp.mul ((one hp 1).div (one hq 1) one_ne_zero)
    simpa [v, mul_div_mul_comm] using this
  have ru : Tendsto (fun n => u (p n)/u (q n)) atTop (𝓝 1) := by
    have := (one hp 2).div (one hq 2) one_ne_zero
    rwa [div_one] at this
  have flip {x y : ℕ → ℝ} (h : Tendsto (fun n => x n/y n) atTop (𝓝 1)) :
      Tendsto (fun n => max (x n/y n) (y n/x n)) atTop (𝓝 1) := by
    simpa using h.max (by simpa using h.inv₀ one_ne_zero : Tendsto (fun n => y n/x n) atTop (𝓝 1))
  refine ⟨fun n => max 1 (max (max (v (p n)/v (q n)) (v (q n)/v (p n))) (max (u (p n)/u (q n)) (u (q n)/u (p n)))),
    by simpa using (tendsto_const_nhds (x := (1:ℝ))).max ((flip rv).max (flip ru)), ?_⟩
  filter_upwards [hp.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    hq.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num), deg.eventually_const_lt hd, eventually_gt_atTop 0]
    with n hp2 hq2 hq0 hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p0 : 0 < p n := by simp only [p]; positivity
  have q0 : 0 < q n := (mul_pos_iff_of_pos_left n0).1 hq0
  exact ⟨le_max_left _ _,
    (near_ratio (mul_pos p0 (by linarith)) (mul_pos q0 (by linarith))).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (near_ratio (show 0 < 1-2*p n by linarith) (show 0 < 1-2*q n by linarith)).mono
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ### The end of the interpolation -/

/-- The mean of the absolute value is at most the root of the mean square. -/
lemma avg_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    avg p (fun A => |f A|) ≤ √(avg p fun A => f A^2) := by
  set m := avg p fun A => |f A|
  refine Real.le_sqrt_of_sq_le ?_
  have h := avg_nonneg h0 h1 fun A => sq_nonneg (|f A|-m)
  have e : (fun A => (|f A|-m)^2) = fun A => (f A^2+(-2*m)*|f A|)+m^2 := by
    funext A; rw [← sq_abs (f A)]; ring
  rw [e, avg_add, avg_add, avg_mul, avg_const] at h
  change 0 ≤ _+-2*m*m+m^2 at h
  linarith [sq m]

/-- The walk statistic and the polynomial with the coefficients of `p` give nearly the same means at `p' ≤ p`. -/
lemma end_close {d p ρ C M B : ℝ} {n k : ℕ} {p' : unitInterval} (hd : 0 < d) (h : Factors ρ p p') (hp : (p':ℝ) ≤ p)
    (h1 : p ≤ 1/2) {g : ℝ → ℝ} (hg : Smooth g C) {H : Sample n → ℝ} (hB : ∀ w, |H w| ≤ B)
    (square : avg p (fun A : Fin n × Fin n → Bool => poly (coeffs d p k) p A^2) ≤ M) :
    |(∫ w, g (poly (coeffs d p k) p' fun e => w e.1 e.2)*H w ∂bernoulliMatrix n p')
      -∫ w, g (walkStat d p' k w)*H w ∂bernoulliMatrix n p'| ≤ C*B*((ρ^k-1)*√M) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ _ => false)
  have R0 : 0 ≤ ρ^k-1 := sub_nonneg.2 (one_le_pow₀ h.one)
  have C0 := hg.nonneg
  have p0 : 0 ≤ (p':ℝ) := p'.2.1
  let X (A : Fin n × Fin n → Bool) := poly (coeffs d p k) p' A-poly (coeffs d p' k) p' A
  rw [matrix_avg, matrix_avg, ← avg_sub]
  refine (avg_abs p0 p'.2.2 _).trans ((avg_mono p0 p'.2.2 (g := fun A => C*B* |X A|) fun A => ?_).trans ?_)
  · rw [← sub_mul, abs_mul, walkStat_poly]
    calc _ ≤ C* |X A| *B := mul_le_mul (hg.lip _ _) (hB _) (abs_nonneg _) (mul_nonneg C0 (abs_nonneg _))
      _ = _ := by ring
  · rw [avg_mul]
    refine mul_le_mul_of_nonneg_left ((avg_abs_le p0 p'.2.2 X).trans ?_) (mul_nonneg C0 B0)
    rw [← Real.sqrt_sq R0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt ((frozen_close hd h p0 hp h1 k).trans (mul_le_mul_of_nonneg_left square (sq_nonneg _)))

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

omit [DecidableEq Γ] in
/-- Products of smooth means are bounded. -/
lemma smooth_bound {J : Type} [Fintype J] {F : Γ → (J → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) : ∃ B : ℝ, ∀ (Z : Γ → Noise) (η : J → ℝ) (n : ℕ)
      (Q : Γ → Matrix (Fin n) (Fin n) ℂ) (a T : ℝ), |∏ r, smoothMean (Z r) η (F r) (Q r) a T| ≤ B := by
  choose b hb using fun r => (hF r).continuous.bounded_above_of_compact_support (hs r)
  refine ⟨∏ r, b r, fun Z η n Q a T => ?_⟩
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ =>
    (norm_integral_le_of_norm_le_const (.of_forall fun x => hb r _)).trans_eq (by simp)

/-! ### The replacement -/

/-- The second moment of the walk statistic of the sparse matrix is bounded, by its limit. -/
lemma square_bound {d : ℝ} (hd : 0 < d) (k : ℕ) : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
    avg (d/n) (fun A : Fin n × Fin n → Bool => poly (coeffs d (d/n) k) (d/n) A^2) ≤ M := by
  refine ⟨walkVar d k+1, ?_⟩
  filter_upwards [(walkStat_second_moment hd (tilt_degree hd (T := fun _ => 0) (by simp)) k).eventually_le_const
    (lt_add_one _), tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n h hn
  rw [matrix_avg, tilt_zero hd hn] at h
  simpa only [walkStat_poly] using h

/-- **A function of the walk statistic is a weight with small errors.** At time s it is the function g of the
polynomial with the coefficients of the walk statistic at time 0. -/
lemma walk_weight {d : ℝ} (d0 : 0 < d) {T : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) (k : ℕ) {g : ℝ → ℝ} {C : ℝ} (hC : Smooth g C) :
    ∃ (δ : ℕ → ℝ) (W' : ∀ n, ℝ → (Fin n × Fin n → Bool) → ℝ),
      (∀ᶠ n : ℕ in atTop, Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (T n)
        C (δ n) (fun s A => g (poly (coeffs d (d/n) k) (tilt d s n) A)) (W' n)) ∧
      Tendsto (fun n => T n*δ n) atTop (𝓝 0) ∧ Tendsto (fun n => T n*√(δ n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := square_bound d0 k
  refine ⟨fun n => (C+C^2)*(1/√n*(k*M)), fun n s A => deriv g (poly (coeffs d (d/n) k) (tilt d s n) A)*
    ((tilt d s n : ℝ)*(1-tilt d s n)/√n*∑ e, poly (cut e (coeffs d (d/n) k)) (tilt d s n) A), ?_, ?_, ?_⟩
  · filter_upwards [hM, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*d)] with n h hn
    have hn' : d ≤ n := by linarith
    have half : d/n ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact poly_weight hC (coeffs_degree d (d/n) k) (by positivity)
      (continuous_iff_continuousAt.2 fun s => (tilt_deriv d0 hn' s).continuousAt) (fun s _ => tilt_deriv d0 hn' s)
      (fun s _ => ⟨(tilt d s n).2.1, (tilt d s n).2.2, by ring⟩)
      fun s hs => (poly_sq_mono _ (tilt d s n).2.1 (tilt_le d0 hn' hs.1.le) half).trans h
  · have := (time_small ht slow).mul_const ((C+C^2)*(k*M))
    rw [zero_mul] at this
    exact this.congr fun n => by ring
  · refine squeeze_zero' (.of_forall fun n => mul_nonneg (ht n).le (Real.sqrt_nonneg _)) ?_
      (by simpa using root_large.inv_tendsto_atTop.const_mul √((C+C^2)*(k*M)))
    filter_upwards [slow, eventually_gt_atTop 0] with n h hn
    have x1 := root_one n
    have x0 := root_pos n
    have s : √((C+C^2)*(1/√n*(k*M))) = √((C+C^2)*(k*M))*(1/root40 n^10) := by
      have r : √(n:ℝ) = root40 n^20 := by
        rw [(root_scale hn).1, show root40 n^40 = (root40 n^20)^2 by ring, Real.sqrt_sq (by positivity)]
      have : (C+C^2)*(1/√n*(k*M)) = (C+C^2)*(k*M)*(1/root40 n^10)^2 := by rw [r]; ring
      rw [this, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [(root_scale hn).2.2] at h
    rw [s]
    have t : T n*(1/root40 n^10) ≤ (root40 n)⁻¹ := by
      calc _ ≤ root40 n^5*(1/root40 n^10) := by gcongr
        _ ≤ _ := by scale
    calc _ = √((C+C^2)*(k*M))*(T n*(1/root40 n^10)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg _)

/-- At the time T the coefficients of the walk statistic may be changed to those of the thinned matrix, in the mean with
any bounded functions J_n. -/
lemma walk_end {d : ℝ} (d0 : 0 < d) {T : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) (k : ℕ) {g : ℝ → ℝ} {C : ℝ} (hC : Smooth g C)
    {J : ∀ n, Sample n → ℝ} {B : ℝ} (hB : ∀ n w, |J n w| ≤ B) :
    Tendsto (fun n : ℕ => (∫ w, g (poly (coeffs d (d/n) k) (tilt d (T n) n) fun e => w e.1 e.2)*J n w ∂tiltedLaw d T n)
      -∫ w, g (walkStat d (tilt d (T n) n) k w)*J n w ∂tiltedLaw d T n) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := square_bound d0 k
  obtain ⟨ρ, hρ, fac⟩ := factors_limit d0 (time_small ht slow)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n => C*B*((ρ n^k-1)*√M)) atTop (𝓝 0) by
    simpa using (((hρ.pow k).sub_const 1).mul_const √M).const_mul (C*B))
  filter_upwards [fac, hM, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*d)] with n f h hn
  rw [Real.norm_eq_abs]
  exact end_close d0 f (tilt_le d0 (by linarith) (ht n).le) (by rw [div_le_iff₀ (by linarith)]; linarith) hC (hB n) h

/-- **Replacement with walks**. The inputs are those of `replacement_of_trace_weight`, with the
correlation bound for every finite family of widths. -/
theorem walk_replacement {d α : ℝ} (hd : 1 < d) (hα : 0 < α) {T a : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ))
    (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3)
    (z v : Γ → ℕ → ℂ) (hv : ∀ r n, ‖v r n‖ = 1) (near : ∀ᶠ n in atTop, ∀ r, ‖z r n-v r n‖ ≤ 1/(n:ℝ)^α)
    (Z : Γ → Noise) (wide : WideTrace d T a z Z) (corr : Correlation d T a z Z) (k : ℕ) :
    WalkReplacement d T a z Z k := by
  intro J _ _ η F g good h hh
  obtain ⟨D, bd⟩ := hh.2 0
  have bh (x) : |h x| ≤ D := by simpa using bd x
  have d0 : 0 < d := by linarith
  obtain ⟨μ, -, decay, cb⟩ := corr J η good.pos
  obtain ⟨C, hC⟩ := smooth_of_flat good.flat
  obtain ⟨B, hB⟩ := smooth_bound good.smooth good.supp
  obtain ⟨δ, W', weight, e1, e2⟩ := walk_weight d0 ht slow k hC
  have main := replacement_of_trace_weight (J := fun _ => J) (η := fun _ => η) hd hα ht slow scale z v hv near
    (fun _ => good.pos) good.smooth good.supp Z hh wide decay cb weight e1 e2
  have last := walk_end d0 ht slow k hC (B := D*B) (J := fun n w => h (S d T n w)*
    ∏ r, smoothMean (Z r) η (F r) (tiltedQ d (T n) (z r n) w) (a n) (T n)) fun n w => by
      rw [abs_mul]
      exact mul_le_mul (bh _) (hB Z η n _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (bh 0))
  refine (add_zero (0:ℝ) ▸ main.add last).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  simp only [tilt_zero d0 hn, walkStat_poly]
  ring

end SparseEdge.Walks
