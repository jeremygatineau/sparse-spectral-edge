module

public import SparseEdge.Prediction.SplitsDecayRetained

@[expose] public section


/-! # Two groups of completions which separate at the time n^(1/64)

Let the completions of a graph form two groups with the same fixed split times t, which separate at the time h = n^(1/64).
Given the graph retained at T = n^(1/16) they are Gaussian copies, and the mean of f ⊗ f is close to a canonical mean at the
point given by P_T. Given the graph retained at h itself the groups are independent, and the mean of f on each of them is
close to a canonical mean at the point given by P_h. As P_h and P_T are close to one random variable of the original graph,
the canonical gap at the random point given by P_T has a mean which tends to zero (`slow_gap_mean`). -/
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly
open SingularValues hiding scale

variable {ι I : Type} [Fintype ι] [Fintype I] {κ : I → ℝ}

lemma twice_smooth {f : (ι × I → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f) :
    ContDiff ℝ ∞ (twice f) ∧ HasCompactSupport (twice f) := by
  refine ⟨(hf.1.comp (by fun_prop)).mul (hf.1.comp (by fun_prop)), ?_⟩
  obtain ⟨r, hr⟩ := hf.2.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : (ι ⊕ ι) × I → ℝ) |r|) fun x hx =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg r)).2 fun q => ?_)
  have a := hr _ (subset_tsupport _ (left_ne_zero_of_mul hx))
  have b := hr _ (subset_tsupport _ (right_ne_zero_of_mul hx))
  rcases q with ⟨i | i, q⟩
  · exact (norm_le_pi_norm (fun q : ι × I => x (.inl q.1, q.2)) (i, q)).trans (a.trans (le_abs_self r))
  · exact (norm_le_pi_norm (fun q : ι × I => x (.inr q.1, q.2)) (i, q)).trans (b.trans (le_abs_self r))

/-- The canonical correlation at the size of n^(1/16) for the time n^(1/64). -/
def slowCorr (c : ℝ) (n : ℕ) : ℝ := 1-power (1/64) n/√c/√(fitSize c (power (1/16) n):ℝ)

/-- The conditions on the sizes and on the correlation hold for large n. -/
lemma slow_fits {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, power (1/64) n ≤ power (1/16) n ∧
    2 ≤ power (1/64) n/√c ∧ power (1/64) n/√c ≤ √(power (1/16) n/√c)/16 ∧
    power (1/16) n/√c ≤ √(fitSize c (power (1/16) n):ℝ) ∧ 0 ≤ slowCorr c n ∧ slowCorr c n ≤ 1 ∧
    √(fitSize c (power (1/16) n):ℝ)*(1-slowCorr c n) = power (1/64) n/√c := by
  have s0 := Real.sqrt_pos.2 hc
  have big := power_large (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [(big.atTop_div_const s0).eventually_ge_atTop 2, eventually_gt_atTop 0,
    big.eventually_ge_atTop (16/√√c)] with n h2 hn h3
  have H1 := power_one (1/64) n
  have e : power (1/16) n = power (1/64) n^4 := by
    rw [power_eq (by norm_num) hn, power_eq (by norm_num) hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have le : power (1/64) n ≤ power (1/16) n := by rw [e]; exact le_self_pow₀ H1 (by norm_num)
  have low := (size_fits (h2.trans (div_le_div_of_nonneg_right le s0.le))).1
  have m0 : 0 < √(fitSize c (power (1/16) n):ℝ) := lt_of_lt_of_le (div_pos (power_pos _ _) s0) low
  refine ⟨le, h2, ?_, low, ?_, ?_, ?_⟩
  · have q0 := Real.sqrt_pos.2 s0
    have r : √(power (1/16) n/√c) = power (1/64) n^2/√√c := by
      rw [e, Real.sqrt_div (by positivity), show power (1/64) n^4 = (power (1/64) n^2)^2 by ring,
        Real.sqrt_sq (by positivity)]
    have sq := Real.mul_self_sqrt s0.le
    rw [r, div_div, div_le_div_iff₀ s0 (by positivity)]
    rw [div_le_iff₀ q0] at h3
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (power_pos (1/64) n).le q0.le)
    have := congrArg (power (1/64) n^2*·) sq
    linarith
  · rw [slowCorr, sub_nonneg, div_le_one m0]
    exact (div_le_div_of_nonneg_right le s0.le).trans low
  · have : 0 ≤ power (1/64) n/√c/√(fitSize c (power (1/16) n):ℝ) := by positivity
    rw [slowCorr]; linarith
  · rw [slowCorr]; field_simp; ring

lemma sq_near {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x^2-y^2| ≤ 2*B*|x-y| := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

/-- Functions which are close in L¹ and bounded have close mean squares. -/
private lemma group_squares {P : ∀ n, Measure (Sample n)} [∀ n, IsProbabilityMeasure (P n)] {φ ψ : ∀ n, Sample n → ℝ} {B : ℝ}
    (hφ : ∀ n A, |φ n A| ≤ B) (hψ : ∀ n A, |ψ n A| ≤ B)
    (h : Tendsto (fun n => ∫ A, |φ n A-ψ n A| ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ A, φ n A^2 ∂P n-∫ A, ψ n A^2 ∂P n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (by simpa using h.const_mul (2*B))
  rw [← integral_sub .of_finite .of_finite, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun A => sq_near (hφ n A) (hψ n A))

private lemma group_means {P : ∀ n, Measure (Sample n)} [∀ n, IsProbabilityMeasure (P n)] {φ ψ : ∀ n, Sample n → ℝ}
    (h : Tendsto (fun n => ∫ A, |φ n A-ψ n A| ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ A, φ n A ∂P n-∫ A, ψ n A ∂P n) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => by
    rw [← integral_sub .of_finite .of_finite]; exact abs_integral_le_integral_abs) h

/-- The times at which one group splits are below n^θ and at a small distance, for large n. -/
private lemma times_fit {t : ι → ι → ℝ≥0∞} (fin : ∀ i j, t i j ≠ ⊤) {c : ℝ} (hc : 0 < c) {θ : ℝ} (θ0 : 0 < θ) :
    ∀ᶠ n in atTop, ∀ i j, t i j ≤ ENNReal.ofReal (power θ n) ∧
      power θ n/√c*(1-linearCorr (power θ n) (t i j)) ≤ √(power θ n/√c)/16 := by
  have s0 := Real.sqrt_pos.2 hc
  have x := (power_large θ0).atTop_div_const s0
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  filter_upwards [(power_large θ0).eventually_ge_atTop (t i j).toReal,
    ((Real.tendsto_sqrt_atTop.comp x).atTop_div_const (by norm_num : (0:ℝ) < 16)).eventually_ge_atTop ((t i j).toReal/√c)]
    with n a b
  have T0 := power_pos θ n
  have le := (ENNReal.le_ofReal_iff_toReal_le (fin i j) T0.le).2 a
  refine ⟨le, ?_⟩
  rw [linear_gap T0 le]
  exact (le_of_eq (by field_simp)).trans b

/-- The squares of the canonical means of one group for the times n^θ and n^(1/16) at close values of p. -/
private lemma mean_squares_near {N : Noise} (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {f : (ι × I → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f) {t : ι → ι → ℝ≥0∞} (H : SplitTimes t) (fin : ∀ i j, t i j ≠ ⊤) {c : ℝ}
    (hc : 0 < c) {θ : ℝ} (θ0 : 0 < θ) {u : ℂ} (hu : ‖u‖ = 1) (w : I → ℂ) (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ a > 0, ∀ᶠ n in atTop, ∀ p p' : ℝ, |p| ≤ M → |p'| ≤ M → |p-p'| ≤ a →
      |(fitFamily N κ c (power_pos θ n) fun q => recenter c u p (w q)).mean t f^2-
        (fitFamily N κ c (power_pos (1/16) n) fun q => recenter c u p' (w q)).mean t f^2| ≤ ε := by
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR (q) : ‖w q‖ ≤ ∑ i, ‖w i‖ :=
    Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  have R0 : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨b, b0, S, -, main⟩ := ginibre_near hN hκ hf (by positivity : 0 ≤ 2*(M+∑ i, ‖w i‖)/√c)
    (by positivity : 0 < ε/(2*B+1))
  have h16 : (0:ℝ) < 1/16 := by norm_num
  have can {θ : ℝ} (θ0 : 0 < θ) := fitFamily_canonical (N := N) κ hc (power_pos θ) (power_large θ0) (W := fun _ => w) tendsto_const_nhds
  have cl : ∀ᶠ n in atTop, ∀ i j, Close (fitFamily N κ c (power_pos θ n) w) (fitFamily N κ c (power_pos (1/16) n) w) b
      (t i j) (t i j) := eventually_all.2 fun i => eventually_all.2 fun j =>
    (can θ0).close (can h16) (fin i j) tendsto_const_nhds tendsto_const_nhds b0
  have s0 := Real.sqrt_pos.2 hc
  refine ⟨b*(2*√c), by positivity, ?_⟩
  filter_upwards [cl, (fit_large hc (power_large θ0)).eventually_ge_atTop S,
    (fit_large hc (power_large h16)).eventually_ge_atTop S] with n cl s s' p p' hp hp' near
  have pts (p : ℝ) (hp : |p| ≤ M) (q) : ‖recenter c u p (w q)‖ ≤ 2*(M+∑ i, ‖w i‖)/√c :=
    recenter_norm hc hu (hp.trans (by linarith)) ((hR q).trans (by linarith))
  have key := main _ _ _ _ _ _ (fitFamily_ginibre κ c (power_pos θ n) _) (fitFamily_ginibre κ c (power_pos (1/16) n) _) s s' H H
    (pts p hp) (pts p' hp') (fun q => by rw [recenter_sub hc, div_le_iff₀ (by positivity)]; exact near)
    fun i j => ⟨(cl i j).left, (cl i j).right, (cl i j).near⟩
  refine (sq_near (CopyFamily.mean_bound _ hB) (CopyFamily.mean_bound _ hB)).trans
    ((mul_le_mul_of_nonneg_left key (by positivity)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Unit → ℂ} {z : ℕ → Unit → ℂ} (dir : Directions v z)
include hd dir

omit [Fintype I] hd dir in
private lemma unit_mean (θ : ℝ) (w : I → ℂ) (F : (ι × I → ℝ) → ℝ) (h : ι → ι → ℝ≥0∞) (n : ℕ) (A : Sample n) :
    gaussSplitMean θ d v z w κ (fun x => F fun q => x (((), q.1), q.2)) h n A = mixedMean (symmetry (v ())) κ F
      (power θ n) (splitCoef (linearCorr (power θ n)) h) fun q => nearbyAt θ d (z n ()) (w q) n A := by
  simpa using gaussSplitMean_prod θ d v z w κ (fun _ : Unit => F) h n A

/-- The conditional means of one group and the Gaussian copies, for one direction. -/
private lemma unit_replace {θ : ℝ} (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) (w : I → ℂ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F ∧ HasCompactSupport F) {t : ℕ → ι → ι → ℝ≥0∞}
    (H : ∀ᶠ n in atTop, SplitTimes (t n) ∧ ∀ i j, t n i j ≤ ENNReal.ofReal (power θ n)) :
    Tendsto (fun n => ∫ A, |splitMean θ d z w κ (fun x => F fun q => x (((), q.1), q.2)) (t n) n A-
      mixedMean (symmetry (v ())) κ F (power θ n) (splitCoef (linearCorr (power θ n)) (t n))
        (fun q => nearbyAt θ d (z n ()) (w q) n A)| ∂tiltedLaw d (power θ) n) atTop (𝓝 0) := by
  let e : ι × I ≃ Labels Unit ι I := ⟨fun q => (((), q.1), q.2), fun l => (l.1.2, l.2), fun _ => rfl, fun _ => rfl⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [H, replace_splits hd dir θ0 θ16 w hκ (F := fun x => F fun q => x (e q))
    (hF.1.continuous.comp (by fun_prop)) (support_reindex e hF.2) (half_pos hε)] with n h r
  have := r (t n) h.1 h.2
  simp only [e, Equiv.coe_fn_mk, unit_mean] at this
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact this.trans_lt (half_lt_self hε)

/-- **The mean gap at the random point given by P_n** tends to zero. -/
theorem slow_gap_mean (w : I → ℂ) (hκ : ∀ q, 0 < κ q) {f : (ι × I → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f)
    {t : ι → ι → ℝ≥0∞} (H : SplitTimes t) (fin : ∀ i j, t i j ≠ ⊤) {c : ℝ} (hc : c = (d:ℝ)/(d-1)) :
    Tendsto (fun n => ∫ A, (fitFamily (symmetry (v ())) (fun q => κ q/√√c) c (power_pos (1/16) n)
      fun q => recenter c (v ()) (commonAt (1/16) d 1 n A) (w q)).gap t (ENNReal.ofReal (power (1/64) n)) f
        ∂tiltedLaw d (power (1/16)) n) atTop (𝓝 0) := by
  have c0 : 0 < c := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have s0 := Real.sqrt_pos.2 c0
  have hN := Limit.symmetry_cases (v ())
  have hκ' (q) : 0 < κ q/√√c := div_pos (hκ q) (Real.sqrt_pos.2 s0)
  have h64 : (0:ℝ) < 1/64 := by norm_num
  have h16 : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  let G (n : ℕ) := groupTimes t t (ENNReal.ofReal (power (1/64) n))
  let q (θ : ℝ) (n : ℕ) (p : ℝ) := (fitFamily (symmetry (v ())) (fun q => κ q/√√c) c (power_pos θ n)
    fun q => recenter c (v ()) p (w q)).mean t f
  have bq (θ n p) : |q θ n p| ≤ B := CopyFamily.mean_bound _ hB
  have bs (θ n p) : |q θ n p^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bq θ n p) 2
  have fits := slow_fits c0
  have small := times_fit fin c0 h64
  have GG : ∀ᶠ n in atTop, SplitTimes (G n) ∧ ∀ a b, G n a b ≤ ENNReal.ofReal (power (1/64) n) := by
    filter_upwards [small] with n s
    refine ⟨groupTimes_split H H (fun a b => (s a b).1) fun a b => (s a b).1, ?_⟩
    rintro (a | a) (b | b) <;> simp only [G, groupTimes] <;> first | exact (s a b).1 | exact le_rfl
  have GT : ∀ᶠ n in atTop, SplitTimes (G n) ∧ ∀ a b, G n a b ≤ ENNReal.ofReal (power (1/16) n) := by
    filter_upwards [GG, fits] with n g f
    exact ⟨g.1, fun a b => (g.2 a b).trans (ENNReal.ofReal_le_ofReal f.1)⟩
  -- both groups given the graph retained at n^(1/16)
  have a₁ := group_means (retained_rows h16 le_rfl hd dir w hκ (twice_smooth hf) (GT.mono fun n g => g.1) () hc (by
    filter_upwards [GG, fits] with n g f a b
    have T0 := power_pos (1/16) n
    rw [linear_gap T0 ((g.2 a b).trans (ENNReal.ofReal_le_ofReal f.1))]
    refine le_trans ?_ f.2.2.1
    rw [show power (1/16) n/√c/power (1/16) n = 1/√c by field_simp, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (power_pos _ n).le (g.2 a b)) s0.le))
  have a₂ := group_means (unit_replace hd dir h16 le_rfl w hκ (twice_smooth hf) GT)
  -- one group given the graph retained at n^(1/64)
  have b₁ := unit_replace hd dir h64 (by norm_num) w hκ hf (t := fun _ => t) (small.mono fun n s => ⟨H, fun a b => (s a b).1⟩)
  have b₂ := retained_rows h64 (by norm_num) hd dir w hκ hf (t := fun _ => t) (.of_forall fun _ => H) () hc
    (small.mono fun n s a b => (s a b).2)
  have bm (n) (A : Sample n) : |splitMean (1/64) d z w κ (fun x : Labels Unit ι I → ℝ => f fun q => x (((), q.1), q.2)) t n A| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := splitsFrom d (ENNReal.ofReal (power (1/64) n)) t n)
      (f := fun y => f fun q => cnt d z w κ n (fill A (splitCopy q.1 y)) ((), q.2)) (.of_forall fun _ => hB _)
    rwa [probReal_univ, mul_one] at this
  have b₁' := group_squares bm (fun n A => mixedMean_bound _ _ hB _ _ _) b₁
  have b₂' := group_squares (fun n A => mixedMean_bound _ _ hB _ _ _) (fun n A => bq (1/64) n (commonAt (1/64) d 1 n A)) b₂
  -- the path sum of the original graph
  have t₁ := common_transfer h64 (by norm_num) hd (φ := fun n p => q (1/64) n p^2) (ψ := fun n p => q (1/16) n p^2) (B := B^2)
    (fun n p => bs _ n p) (fun n p => bs _ n p) (mean_squares_near hN hκ' hf H fin c0 h64 (dir.unit ()) w)
  have t₂ := common_transfer h16 (by norm_num) hd (φ := fun n p => q (1/16) n p^2) (ψ := fun n p => q (1/16) n p^2) (B := B^2)
    (fun n p => bs _ n p) (fun n p => bs _ n p) (mean_squares_near hN hκ' hf H fin c0 h16 (dir.unit ()) w)
  have total := ((((a₁.neg.sub a₂).add b₁').add b₂').add t₁).sub t₂
  simp only [neg_zero, add_zero, sub_zero] at total
  refine total.congr' ?_
  filter_upwards [GT, small, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n g s hn
  -- independence given the graph retained at n^(1/64)
  have keepT (θ : ℝ) : bernoulliMatrix n (keep d (ENNReal.ofReal (power θ n)) n) = tiltedLaw d (power θ) n := by
    rw [keep_ofReal _ (power_pos θ n).le]; rfl
  have r := splits_root_mean hn g.1 g.2 fun X => twice f fun q => cnt d z w κ n (X q.1) ((), q.2)
  have i := splits_two hn H H (fun a b => (s a b).1) (fun a b => (s a b).1)
    (fun X => f fun q => cnt d z w κ n (X q.1) ((), q.2)) fun X => f fun q => cnt d z w κ n (X q.1) ((), q.2)
  rw [keepT] at r i
  have join : ∫ A, splitMean (1/16) d z w κ (fun x => twice f fun q => x (((), q.1), q.2)) (G n) n A ∂tiltedLaw d (power (1/16)) n =
      ∫ A, splitMean (1/64) d z w κ (fun x => f fun q => x (((), q.1), q.2)) t n A^2 ∂tiltedLaw d (power (1/64)) n := by
    refine r.symm.trans (i.trans (integral_congr_ae (.of_forall fun A => (pow_two _).symm)))
  simp only [CopyFamily.gap]
  rw [integral_sub .of_finite .of_finite, join]
  ring

end SparseEdge.Prediction
