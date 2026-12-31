module

public import SparseEdge.Noise.Frame
public import SparseEdge.Noise.Replace
public import SparseEdge.Noise.Typical
public import SparseEdge.Tools.Scale

@[expose] public section


/-! # The noise replacement at the rates of the sparse model

All scales are powers of `x = n^(1/40)`: the entries have the size `a = x^(-30)` and the time is at most `x^5`. The
auxiliary width is `υ = x^12`, the count there is at most `R = x^17`, where `x^16` is expected, and the diagonal
bounds are `ξ = x^(-39)` and `ξ' = x^(-34)`. With these choices every error of `noisy_compare_weight` has the order
`x^(-6)`, which gives the main theorem.

`replacement_of_trace_weight`: the sparse mean of a flat test of the score and compactly supported tests of the counts
agrees in the limit with the mean of the tilted law, where the counts are smoothed by a Gaussian matrix of
variance `T`. It has two inputs, `WideTrace`, a tail bound for the count at the auxiliary width, and a bound for the
weighted correlation of the lower rows. The weight depends on the time and the coins. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open Green SingularValues Drift Resolvent

/-- The basic scale. -/
def root40 (n : ℕ) := max 1 ((n:ℝ)^(1/40:ℝ))

lemma root_one (n : ℕ) : 1 ≤ root40 n := le_max_left _ _
lemma root_pos (n : ℕ) : 0 < root40 n := zero_lt_one.trans_le (root_one _)
lemma root_large : Tendsto root40 atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).comp tendsto_natCast_atTop_atTop)

/-- The powers of `n` in terms of the basic scale. -/
lemma root_scale {n : ℕ} (hn : 0 < n) :
    (n:ℝ) = root40 n ^ 40 ∧ ((n:ℝ)^(-(1/4):ℝ))^3 = 1/root40 n^30 ∧
    (n:ℝ)^(1/8:ℝ) = root40 n^5 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' := zero_lt_one.trans_le h
  simp only [root40,max_eq_right (Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/40)),
    ← Real.rpow_mul_natCast h'.le]
  norm_num [Real.rpow_neg h'.le]

/-- The time of the interpolation is small compared with `√n`. -/
lemma time_small {T : ℕ → ℝ} (ht : ∀ n, 0 < T n) (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) :
    Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => div_nonneg (ht n).le (Real.sqrt_nonneg _)) ?_
    root_large.inv_tendsto_atTop
  filter_upwards [slow, eventually_gt_atTop 0] with n h hn
  have t := ht n
  have p := root_pos n
  have x1 := root_one n
  rw [(root_scale hn).2.2] at h
  rw [(root_scale hn).1]
  change _ ≤ (root40 n)⁻¹
  scale

/-- A subpower function is at most `x`. -/
lemma subpower_le {c : ℕ → ℝ} (hc : Micro.Subpower c) : ∀ᶠ n in atTop, c n ≤ root40 n := by
  filter_upwards [(hc (1/40) (by norm_num)).eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n h hn
  exact ((div_le_one (by positivity)).1 h).trans (le_max_right _ _)

lemma fixed_cap {c : ℕ → ℝ} (hc : Micro.Subpower c) (hc0 : ∀ᶠ n in atTop, 0 ≤ c n)
    (K : ℝ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ n in atTop, diagLimit n (1/root40 n^30) w (c n) K ≤ 1/root40 n^39 := by
  filter_upwards [subpower_le (hc.mul (Micro.sp_const ((1+K)/w+w))), hc0, eventually_gt_atTop 0] with n h h0 hn
  have x1 := root_one n
  have p := root_pos n
  unfold diagLimit
  rw [(root_scale hn).1]
  calc _ ≤ c n*((1+K)/(root40 n^40*w)+(1/root40 n^40)*w) := by gcongr; scale
    _ = c n*((1+K)/w+w)/root40 n^40 := by field_simp
    _ ≤ root40 n/root40 n^40 := by gcongr
    _ = _ := by field_simp

lemma wide_cap {n : ℕ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (h : c*3 ≤ root40 n) :
    diagLimit n (1/root40 n^30) (root40 n^12) c (root40 n^17) ≤ 1/root40 n^34 := by
  have x1 := root_one n
  have p := root_pos n
  have h17 : 1 ≤ root40 n^17 := one_le_pow₀ x1
  unfold diagLimit
  rw [(root_scale hn).1]
  calc _ ≤ c*((root40 n^17+root40 n^17)/(root40 n^40*root40 n^12)+1/root40 n^35) := by gcongr; scale
    _ = c*3/root40 n^35 := by field_simp; ring
    _ ≤ root40 n/root40 n^35 := by gcongr
    _ = _ := by field_simp

lemma risk_cap {n : ℕ} {c s : ℝ} (hn : 0 < n) (hc : c ≤ root40 n)
    (hs : 0 ≤ s) (h : s ≤ root40 n^5) :
    diagRisk n c (1/root40 n^30*√s) 5 ≤ (2+2*momC 6)/root40 n^39 := by
  have m := momC_nonneg 6
  have p := root_pos n
  have x1 := root_one n
  unfold diagRisk
  rw [(root_scale hn).1, mul_pow _ _ 2, Real.sq_sqrt hs, add_div]
  refine add_le_add ?_ ?_
  · calc _ ≤ 2*root40 n/root40 n^40 := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ 2*(root40 n^40*(momC 6*(root40 n^40*((1/root40 n^30)^2*root40 n^5))^6)) := by gcongr
      _ = 2*momC 6*(1/root40 n^50) := by field_simp
      _ ≤ 2*momC 6*(1/root40 n^39) := by gcongr ?_*?_; scale
      _ = _ := by ring

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {T a : ℕ → ℝ}

/-- One auxiliary count tail, with a little slack in the exponent. -/
def WideTrace (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (Z : Γ → Noise) : Prop :=
  ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n),
    noisy d (a n) (fun r => z r n) Z n s
      ((wideBad Γ n (root40 n^12) (root40 n^17)).indicator fun _ => 1) ≤ 1/root40 n^6

/-- All errors of the comparison are at most of the order `x^(-6)`, and the time is at most `x^5`. -/
lemma errors_le {x t μ d C K : ℝ} (hx : 1 ≤ x) (ht : 0 < t) (tx : t ≤ x^5) (hd : 0 < d) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    t*(K*(μ+1/x^30*x^20+(t/x^20+(t^2+2*d)/x^40)+(1+d^2)*(1/x^9)+x^17/(x^12)^2+(1/x^6+C/x^39))) ≤
      K*(t*μ)+K*(6+2*d+d^2+C)*x⁻¹ := by
  have x0 : 0 < x := by linarith
  have less (k : ℕ) (hk : 6 ≤ k) : 1/x^k ≤ 1/x^6 := by gcongr
  have b1 : 1/x^30*x^20 ≤ 1/x^6 := by scale
  have b2 : t/x^20+(t^2+2*d)/x^40 ≤ (2+2*d)*(1/x^6) := by
    calc _ ≤ x^5/x^20+((x^5)^2+2*d)/x^40 := by gcongr
      _ = 1/x^15+1/x^30+2*d*(1/x^40) := by field_simp; ring
      _ ≤ 1/x^6+1/x^6+2*d*(1/x^6) := by gcongr ?_+?_+_*?_ <;> exact less _ (by norm_num)
      _ = _ := by ring
  have b3 : x^17/(x^12)^2 ≤ 1/x^6 := by scale
  have b4 := mul_le_mul_of_nonneg_left (less 39 (by norm_num)) hC
  have b5 := mul_le_mul_of_nonneg_left (less 9 (by norm_num)) (show 0 ≤ 1+d^2 by positivity)
  have b6 : t*(1/x^6) ≤ x⁻¹ := by
    calc _ ≤ x^5*(1/x^6) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ t*(K*(μ+(6+2*d+d^2+C)*(1/x^6))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) ht.le
        rw [← mul_one_div C]; linarith
    _ = K*(t*μ)+K*(6+2*d+d^2+C)*(t*(1/x^6)) := by ring
    _ ≤ _ := by gcongr

/-- The diagonal bounds exclude resonances up to the sizes at the auxiliary width. -/
lemma off_le {ι : Type*} [Fintype ι] {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d) {η : ι → ℝ} (he : ∀ l, 0 < η l)
    (h : 32*(1/d*(1+∑ l, (1+2/η l))) ≤ x) :
    1/(d*(1/x^30)^2)*((1/x^30)^2/x^40+∑ l, ((1/x^39)^2+2*(x^12/η l*(1/x^39*(1/x^34))))) ≤ 1/32 := by
  have x0 : 0 < x := by linarith
  calc _ = 1/d*(1/x^40+∑ l, (1/x^18+2/η l*(1/x))) := by
        rw [mul_add, mul_sum, mul_add, mul_sum]
        congr 1
        · field_simp
        · exact sum_congr rfl fun l _ => by have := he l; field_simp
    _ ≤ 1/d*(1/x+∑ l, (1/x+2/η l*(1/x))) := by
        gcongr <;> exact le_self_pow₀ hx (by decide)
    _ = 1/d*(1+∑ l, (1+2/η l))/x := by
        have e : ∑ l, (1/x+2/η l*(1/x)) = (∑ l, (1+2/η l))*(1/x) := by
          rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
        rw [e]; ring
    _ ≤ _ := by rw [div_le_iff₀ x0]; linarith

/-- With `x = n^(1/40)` the noise width and the smoothing width are below `x^-9`. -/
lemma widths_le {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) :
    1/(s*x^20) ≤ 1/x^9 ∧ 1/x^39/(s*(1/x^30)) ≤ 1/x^9 := by
  have x0 : 0 < x := by linarith
  refine ⟨one_div_le_one_div_of_le (by positivity) ?_, ?_⟩
  · exact (pow_le_pow_right₀ hx (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hs)
  · rw [show 1/x^39/(s*(1/x^30)) = 1/(s*x^9) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hs)

/-- The comparison of the two ends of the interpolation at the scales `υ = x^12`, `R = x^17`, `ξ = x^-39` and
`ξ' = x^-34`, where `x = n^(1/40)`, with a weight which depends on the coins. -/
lemma noisy_compare_scales_weight {d x t μ C L ρ G δ : ℝ} {n : ℕ} {W W' : ℝ → (Fin n × Fin n → Bool) → ℝ}
    (hd : 1 < d) (hn : d < n) (hx : 1 ≤ x) (h40 : (n:ℝ) = x^40)
    (ht : 0 < t) (tx : t ≤ x^5) (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (up : ∀ l : Σ r, J r, η l.1 l.2 ≤ x) (big : 32*(1/d*(1+∑ l : Σ r, J r, (1+2/η l.1 l.2))) ≤ x)
    (z : Γ → ℂ) (Z : Γ → Noise)
    (typical : ∀ s ∈ Set.Ioo 0 t, noisy d (1/x^30) z Z n s
      ((Low η (ρ+3) \ Regular η (x^12) (1/x^39) (1/x^34) (x^17)).indicator fun _ => 1) ≤ 1/x^6+C/x^39)
    (corr : ∀ s ∈ Set.Ioo 0 t, noisy d (1/x^30) z Z n s (skew η Z) ≤ μ)
    (weight : Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) t G δ W W') :
    |noisyW d (1/x^30) z Z n 0 (W 0) (fun Q => F (coords η Q))-noisyW d (1/x^30) z Z n t (W t)
      (fun Q => F (coords η Q))| ≤ G*(rate η L ρ*(t*μ)+rate η L ρ*(6+2*d+d^2+C)*x⁻¹)
        +t*(L*δ+√δ*((16*L^2*mass η ρ+1)/2)) := by
  have d0 : 0 < d := by linarith
  have x0 : 0 < x := by linarith
  have n1 : 1 ≤ (n:ℝ) := h40 ▸ one_le_pow₀ hx
  have h20 : √(n:ℝ) = x^20 := by
    rw [h40, show x^40 = (x^20)^2 by ring, Real.sqrt_sq (by positivity)]
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  have w := widths_le hx (Real.one_le_sqrt.2 hd.le)
  have key := noisy_compare_weight d0 hn (by positivity) n1 (by rw [h20, h40]; field_simp) ht he hF hρ
    (by rw [Real.sqrt_mul d0.le, h20]; exact w.1) w.2 (by positivity) (by positivity)
    (fun r j => (up ⟨r, j⟩).trans (le_self_pow₀ hx (by decide)))
    (by rw [h40]; exact off_le hx d0 (fun l : Σ r, J r => he l.1 l.2) big) z Z typical corr weight
  rw [h20, h40] at key
  have G0 : 0 ≤ G := (abs_nonneg _).trans (weight.bound 0 fun _ => false)
  refine key.trans ?_
  linarith [mul_le_mul_of_nonneg_left (errors_le (μ := μ) hx ht tx d0 hC K0) G0]

/-- **The replacement.** The sparse mean of a test agrees in the limit with the mean of the tilted law, where the
counts are averaged over a Gaussian matrix of variance `T`. The two inputs are the tail of the count at the
auxiliary width and the weighted correlation of the lower rows. The test may carry a weight which depends on the
time and on the coins, if its errors `δ` are small (`Weight`). -/
theorem replacement_of_trace_weight {d α : ℝ} (hd : 1 < d) (hα : 0 < α) (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ))
    (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3)
    (z v : Γ → ℕ → ℂ) (hv : ∀ r n, ‖v r n‖ = 1) (near : ∀ᶠ n in atTop, ∀ r, ‖z r n-v r n‖ ≤ 1/(n:ℝ)^α)
    (he : ∀ r j, 0 < η r j) {F : ∀ r, (J r → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) (Z : Γ → Noise) {g : ℝ → ℝ} (hg : Flat g) (wide : WideTrace d T a z Z)
    {μ : ℕ → ℝ} (hμ : Tendsto (fun n => T n*μ n) atTop (𝓝 0))
    (corr : ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n), noisy d (a n) (fun r => z r n) Z n s (skew η Z) ≤ μ n)
    {G : ℝ} {δ : ℕ → ℝ} {W W' : ∀ n, ℝ → (Fin n × Fin n → Bool) → ℝ}
    (weight : ∀ᶠ n in atTop, Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (T n)
      G (δ n) (W n) (W' n))
    (hδ : Tendsto (fun n => T n*δ n) atTop (𝓝 0)) (hδ' : Tendsto (fun n => T n*√(δ n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∫ w, W n 0 (fun k => w k.1 k.2)*(g (score d (d/n) w)*∏ r, F r (fun j =>
        reg (η r j) (((a n : ℂ)⁻¹) • shifted d (z r n) w))) ∂bernoulliMatrix n (edgeProb d.toNNReal n)) -
      ∫ w, W n (T n) (fun k => w k.1 k.2)*(g (S d T n w)*∏ r, smoothMean (Z r) (η r) (F r) (tiltedQ d (T n) (z r n) w)
        (a n) (T n)) ∂tiltedLaw d T n) atTop (𝓝 0) := by
  obtain ⟨L, ρ, hρ, tame⟩ := tame_product hg hF hs
  have d0 : 0 < d := by linarith
  have sl : ∀ᶠ n in atTop, T n ≤ root40 n^5 := by
    filter_upwards [slow, eventually_gt_atTop 0] with n h hn using h.trans_eq (root_scale hn).2.2
  -- the event which is not regular
  let N := (Fintype.card (Σ r, J r)+(Fintype.card Γ : ℝ))
  let C := N*(2+2*momC 6)
  have C0 : 0 ≤ C := by have := momC_nonneg 6; unfold C N; positivity
  obtain ⟨c, hc, h⟩ := typical_of_trace hd hα he
  let O : ℝ := 1/d*(1+∑ l : Σ r, J r, (1+2/η l.1 l.2))
  let M := (16*L^2*mass η ρ+1)/2
  have lim : Tendsto (fun n => G*(rate η L ρ*(T n*μ n)+rate η L ρ*(6+2*d+d^2+C)*(root40 n)⁻¹)
      +(L*(T n*δ n)+T n*√(δ n)*M)) atTop (𝓝 0) := by
    simpa using (((hμ.const_mul (rate η L ρ)).add (root_large.inv_tendsto_atTop.const_mul
      (rate η L ρ*(6+2*d+d^2+C)))).const_mul G).add ((hδ.const_mul L).add (hδ'.mul_const M))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [h, sl, scale, near, wide, corr, weight, subpower_le (hc.mul (Micro.sp_const 3)),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop d, root_large.eventually_ge_atTop (32*O),
    eventually_all.2 fun l : Σ r, J r => fixed_cap hc (h.mono fun _ a => a.1) (ρ+3) (he l.1 l.2),
    eventually_all.2 fun l : Σ r, J r => root_large.eventually_ge_atTop (η l.1 l.2)]
    with n h sn sc zn wn cor wt c3 hdn big fn up
  have hn : 0 < n := by exact_mod_cast d0.trans hdn
  have p := root_pos n
  obtain ⟨h40, h30, -⟩ := root_scale hn
  rw [h30] at sc
  rw [sc] at wn cor
  have key := noisy_compare_scales_weight hd hdn (root_one n) h40 (ht n) sn he tame hρ C0 up big (fun r => z r n) Z
    (fun s hs => ?_) cor wt
  · rw [noisyW_zero d _ _ Z n _ g F d0 hdn, noisyW_end d _ _ Z n (T n) _ g F] at key
    rw [Real.norm_eq_abs]
    rw [sc]
    exact key.trans_eq (by simp only [M]; ring)
  · exact (h.2 _ _ (by positivity) hs.1.le _ (fun r => v r n) (fun r => hv r n) zn Z 5 _ (ρ+3) _ _ _
      (by positivity) (fun r j => fn ⟨r, j⟩) (wide_cap hn h.1 c3)).trans (add_le_add (wn s hs)
        (mul_le_mul_of_nonneg_left (risk_cap hn (by linarith [h.1]) hs.1.le (hs.2.le.trans sn)) (by positivity))
        |>.trans_eq (by simp only [C]; ring))

end SparseEdge.MicroLaw.Replace
