module

public import SparseEdge.Prediction.SplitsDecayNear
public import SparseEdge.Prediction.SplitsTree

@[expose] public section


/-! # The copies of the retained graph and the canonical pencils, for several split times

At the time T = n^θ the size ⌈T²/c⌉ and the correlations 1 - h_ij/T give the distances h_ij/√c (`linear_dist`). For
distances up to √(T/√c)/16 the mean of a test over the Gaussian copies of the graph retained at T is close in L¹ to the
canonical mean with the same rows at the points `recenter c v P_n w` (`retained_rows`). -/
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly
open SingularValues hiding scale

/-! ### Distances -/

/-- The size ⌈T²/c⌉ has the root T/√c up to an error of order 1/T. -/
lemma fit_bounds {c T : ℝ} (hc : 0 < c) (h2 : 2 ≤ T/√c) :
    1/√c ≤ √(fitSize c T:ℝ)/T ∧ √(fitSize c T:ℝ)/T ≤ 1/√c+√c/T^2 := by
  have s0 := Real.sqrt_pos.2 hc
  have low : T/√c ≤ √(fitSize c T:ℝ) := (size_fits h2).1
  have e : T = T/√c*√c := by field_simp
  have T0 : 0 < T := by rw [e]; exact mul_pos (by linarith) s0
  rw [le_div_iff₀ T0, div_le_iff₀ T0, one_div_mul_eq_div]
  refine ⟨low, ?_⟩
  have y0 : 0 < T/√c := by linarith
  have r : √(fitSize c T:ℝ) ≤ T/√c+1/(T/√c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ((Nat.ceil_lt_add_one (sq_nonneg _)).le).trans ?_⟩
    have : (T/√c+1/(T/√c))^2 = (T/√c)^2+2+(1/(T/√c))^2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1/(T/√c))]
  exact r.trans_eq (by field_simp)

lemma fit_ratio {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => √(fitSize c (T n):ℝ)/T n) atTop (𝓝 (1/√c)) := by
  have up : Tendsto (fun n => 1/√c+√c/T n^2) atTop (𝓝 (1/√c)) := by
    simpa using ((tendsto_const_nhds (x := √c)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp hT)).const_add (1/√c)
  have big := ((hT.atTop_div_const (Real.sqrt_pos.2 hc)).eventually_ge_atTop 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (big.mono fun n h => (fit_bounds hc h).1)
    (big.mono fun n h => (fit_bounds hc h).2)

lemma linear_gap {T : ℝ} (hT : 0 < T) {s : ℝ≥0∞} (hs : s ≤ ENNReal.ofReal T) (x : ℝ) :
    x*(1-linearCorr T s) = x/T*s.toReal := by rw [linearCorr_eq hT hs]; ring

/-- The distances of the correlations 1 - t/T at the size ⌈T²/c⌉. -/
lemma linear_dist {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {t : ℕ → ℝ≥0∞} {s : ℝ≥0∞} (hs : s ≠ ⊤)
    (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => √(fitSize c (T n):ℝ)*(1-linearCorr (T n) (t n))) atTop (𝓝 (1/√c*s.toReal)) := by
  have r := (ENNReal.tendsto_toReal hs).comp ht
  refine ((fit_ratio hc hT).mul r).congr' ?_
  filter_upwards [hT.eventually_ge_atTop (s.toReal+1), r.eventually_le_const (lt_add_one _), ht.eventually_ne hs,
    hT.eventually_gt_atTop 0] with n a b ne h0
  exact (linear_gap h0 ((ENNReal.le_ofReal_iff_toReal_le ne h0.le).2 (b.trans a)) _).symm

lemma fit_large {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => fitSize c (T n)) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp (hT.atTop_div_const (Real.sqrt_pos.2 hc)))

/-- The Ginibre pencils of the size ⌈T²/c⌉, with the correlations 1 - t/T. -/
def fitFamily (N : Noise) {I : Type} (κ : I → ℝ) (c : ℝ) {T : ℝ} (hT : 0 < T) (w : I → ℂ) : CopyFamily N I where
  size := fitSize c T
  κ := κ
  T := √(fitSize c T:ℝ)
  C := linearCorr T
  anti := linearCorr_anti hT.le
  top := linearCorr_top _
  Δ := Ginibre.slopeLevels 1 √(fitSize c T:ℝ) 0 (fitSize c T) w

lemma fitFamily_ginibre {N : Noise} {I : Type} (κ : I → ℝ) (c : ℝ) {T : ℝ} (hT : 0 < T) (w : I → ℂ) :
    IsGinibre (fitFamily N κ c hT w) κ w := ⟨rfl, rfl, rfl, linearCorr_zero T⟩

/-- At times T_n → ∞ and convergent points these are sequences of Ginibre pencils with the distances t/√c. -/
lemma fitFamily_canonical {N : Noise} {I : Type} (κ : I → ℝ) {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (pos : ∀ n, 0 < T n)
    (hT : Tendsto T atTop atTop) {W : ℕ → I → ℂ} {w : I → ℂ} (hW : Tendsto W atTop (𝓝 w)) :
    Canonical (fun n => fitFamily N κ c (pos n) (W n)) κ w (1/√c) :=
  ⟨fit_large hc hT, ⟨W, hW, .of_forall fun n => fitFamily_ginibre κ c (pos n) (W n)⟩, fun _ _ hs ht => linear_dist hc hT hs ht⟩

/-! ### Copies of the retained graph -/

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {κ : I → ℝ}

omit [Fintype I] in
/-- The mean of a product over the directions is the product of the means. -/
theorem gaussSplitMean_prod (θ d : ℝ) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (F : Γ → (ι × I → ℝ) → ℝ)
    (h : ι → ι → ℝ≥0∞) (n : ℕ) (A : Sample n) :
    gaussSplitMean θ d v z w κ (fun x => ∏ r, F r fun q => x ((r, q.1), q.2)) h n A = ∏ r, mixedMean (symmetry (v r)) κ (F r)
      (power θ n) (splitCoef (linearCorr (power θ n)) h) fun q => nearbyAt θ d (z n r) (w q) n A :=
  integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun r => partsLaw (symmetry (v r)) (Finset ι) n) fun r g =>
    F r fun q => Resolvent.reg (κ q.2) (nearbyAt θ d (z n r) (w q.2) n A+
      √(power θ n) • (symmetry (v r)).mat (mixed (splitCoef (linearCorr (power θ n)) h) q.1 g))

variable {θ : ℝ} (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} {z : ℕ → Γ → ℂ} (dir : Directions v z)
include θ0 θ16 hd dir

/-- **The copies of the retained graph** have nearly the canonical means, in L¹. -/
theorem retained_rows (w : I → ℂ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F ∧ HasCompactSupport F)
    {t : ℕ → ι → ι → ℝ≥0∞} (H : ∀ᶠ n in atTop, SplitTimes (t n)) (r : Γ) {c : ℝ} (hc : c = (d:ℝ)/(d-1))
    (near : ∀ᶠ n in atTop, ∀ i j, power θ n/√c*(1-linearCorr (power θ n) (t n i j)) ≤ √(power θ n/√c)/16) :
    Tendsto (fun n => ∫ A, |mixedMean (symmetry (v r)) κ F (power θ n) (splitCoef (linearCorr (power θ n)) (t n))
        (fun q => nearbyAt θ d (z n r) (w q) n A)-
      (fitFamily (symmetry (v r)) (fun q => κ q/√√c) c (power_pos θ n)
        fun q => recenter c (v r) (commonAt θ d 1 n A) (w q)).mean (t n) F| ∂tiltedLaw d (power θ) n) atTop (𝓝 0) := by
  classical
  have c0 : 0 < c := by rw [hc]; exact div_pos (by linarith) (by linarith)
  obtain ⟨B, hB⟩ := hF.2.exists_bound_of_continuous hF.1.continuous
  refine retained_small θ0 θ16 hd dir w (B := B+B) (fun n A => (abs_sub _ _).trans
    (add_le_add (mixedMean_bound _ _ hB _ _ _) (CopyFamily.mean_bound _ hB))) fun M M0 ε hε => ?_
  have hR (q) : ‖w q‖ ≤ ∑ i, ‖w i‖ :=
    Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  have R0 : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨S, η, η0, main⟩ := data_near (Limit.symmetry_cases (v r)) hκ hF c0 (by norm_num : (0:ℝ) < 1/4)
    (add_nonneg M0 R0) hε
  refine ⟨η, η0, ?_⟩
  filter_upwards [H, near, (power_large θ0).eventually_ge_atTop S,
    (fit_large c0 (power_large θ0)).eventually_gt_atTop 0] with n H near hS pos A hA data
  have D := data r
  rw [← hc] at D
  have corr (i j) := rowCorr_linear H (power_pos θ n).le i j
  rw [(fitFamily_ginibre _ c (power_pos θ n) _).mean_eq _ _ pos]
  refine main _ n (points w) (fun w => nearbyAt θ d (z n r) w n A) w (v r) (power θ n) _ _
    ⟨hS, dir.unit r, hA.trans (by linarith), fun q => (hR q).trans (by linarith), fun q => ⟨q, .inl rfl⟩, fun e => ?_, D⟩
    (fun i => by rw [corr, H.self, linearCorr_zero]) fun i j => by rw [corr]; exact near i j
  have im := symmetry_real e
  exact ⟨Complex.conj_eq_iff_im.2 im, fun q => ⟨⟨q, .inr rfl⟩,
    nearbyAt_conj (Complex.conj_eq_iff_im.2 (dir.real r im n)) θ d (w q) n A⟩⟩

end SparseEdge.Prediction
