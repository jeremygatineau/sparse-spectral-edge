module

public import SparseEdge.Prediction.SplitsDecayGap

@[expose] public section


/-! # Decay of the dependence of two groups of copies

The canonical gap of two groups with fixed split times which separate at n^(1/64) tends to zero at every point
(`slow_gap_point`). The gap is not negative and it is equicontinuous in the points and distances (`ginibre_gap_near`), and P_n is
close to zero with positive probability, so this follows from the mean at the random point. For fixed n the comparison of
sizes extends the bound to all larger sizes. So for every sequence of Ginibre pencils the gap is small in the limit if the
distance of the two groups is large (`canonical_decays`). -/
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly
open SingularValues hiding scale

variable {N : Noise} {ι I : Type} [Fintype ι] [Fintype I] {κ : I → ℝ}

/-- **The gap is equicontinuous** in the points and in the distances, uniformly in the size. -/
theorem ginibre_gap_near (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {f : (ι × I → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∃ b > 0, ∃ S : ℕ, 0 < S ∧
      ∀ (P Q : CopyFamily N I) (w w' : I → ℂ) (t t' : ι → ι → ℝ≥0∞) (s s' : ℝ≥0∞), IsGinibre P κ w → IsGinibre Q κ w' →
      S ≤ P.size → S ≤ Q.size → SplitTimes t → SplitTimes t' → (∀ i j, t i j ≤ s) → (∀ i j, t' i j ≤ s') →
      (∀ q, ‖w q‖ ≤ r) → (∀ q, ‖w' q‖ ≤ r) → (∀ q, ‖w q-w' q‖ ≤ b) → (∀ i j, Close P Q b (t i j) (t' i j)) →
      Close P Q b s s' → |P.gap t s f-Q.gap t' s' f| ≤ ε := by
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨b, b0, S, S0, main⟩ := ginibre_near hN hκ hf hr (by positivity : 0 < ε/2/(2*B+1))
  obtain ⟨b', b0', S', S0', main'⟩ := ginibre_near hN hκ (twice_smooth hf) hr (half_pos hε)
  refine ⟨min b b', by positivity, max S S', by positivity, fun P Q w w' t t' s s' gP gQ hP hQ H H' ts ts' hw hw' dw ct cs => ?_⟩
  obtain ⟨hP, hP'⟩ := max_le_iff.1 hP
  obtain ⟨hQ, hQ'⟩ := max_le_iff.1 hQ
  have x := main P Q w w' t t' gP gQ hP hQ H H' hw hw' (fun q => (dw q).trans (min_le_left _ _))
    fun i j => ⟨(ct i j).left, (ct i j).right, (ct i j).near.trans (min_le_left _ _)⟩
  have y := main' P Q w w' (groupTimes t t s) (groupTimes t' t' s') gP gQ hP' hQ' (groupTimes_split H H ts ts)
    (groupTimes_split H' H' ts' ts') hw hw' (fun q => (dw q).trans (min_le_right _ _)) (by
      have c {x y} (h : Close P Q (min b b') x y) : Close P Q b' x y := ⟨h.left, h.right, h.near.trans (min_le_right _ _)⟩
      rintro (i | i) (j | j)
      exacts [c (ct i j), c cs, c cs, c (ct i j)])
  have u := (sq_near (P.mean_bound (h := t) hB) (Q.mean_bound (h := t') hB)).trans
    (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 2*B))
  have v : 2*B*(ε/2/(2*B+1)) ≤ ε/2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [CopyFamily.gap, CopyFamily.gap, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add y (u.trans v)).trans (add_halves ε).le)

/-- Times up to n^(1/64) give small distances at the size of the time n^(1/16). -/
private lemma slow_dist {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, ∀ x ≤ ENNReal.ofReal (power (1/64) n),
    √(fitSize c (power (1/16) n):ℝ)*(1-linearCorr (power (1/16) n) x) ≤ √√(fitSize c (power (1/16) n):ℝ)/8-1 := by
  have s0 := Real.sqrt_pos.2 hc
  have T16 := power_large (by norm_num : (0:ℝ) < 1/16)
  have i0 : 0 < 1/√c := by positivity
  filter_upwards [slow_fits hc, root_large (fit_large hc T16) 4,
    (fit_ratio hc T16).eventually_le_const (by linarith : 1/√c < 3/2*(1/√c))] with n f g r x hx
  have T0 := power_pos (1/16) n
  have low : power (1/16) n/√c ≤ √(fitSize c (power (1/16) n):ℝ) := f.2.2.2.1
  rw [linear_gap T0 (hx.trans (ENNReal.ofReal_le_ofReal f.1))]
  have a := mul_le_mul r (ENNReal.toReal_le_of_le_ofReal (power_pos _ n).le hx) ENNReal.toReal_nonneg (by positivity)
  have e : 3/2*(1/√c)*power (1/64) n = 3/2*(power (1/64) n/√c) := by ring
  linarith [f.2.2.1, Real.sqrt_le_sqrt low]

section point
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Unit → ℂ} {z : ℕ → Unit → ℂ} (dir : Directions v z)
include hd dir

/-- **The gap tends to zero at every point**, for one sequence of sizes and correlations. -/
theorem slow_gap_point (w : I → ℂ) (hκ : ∀ q, 0 < κ q) {f : (ι × I → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f)
    {t : ι → ι → ℝ≥0∞} (H : SplitTimes t) (fin : ∀ i j, t i j ≠ ⊤) {c : ℝ} (hc : c = (d:ℝ)/(d-1)) :
    Tendsto (fun n => (fitFamily (symmetry (v ())) κ c (power_pos (1/16) n) w).gap t (ENNReal.ofReal (power (1/64) n)) f)
      atTop (𝓝 0) := by
  have c0 : 0 < c := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have s0 := Real.sqrt_pos.2 c0
  have q0 := Real.sqrt_pos.2 s0
  have h16 : (0:ℝ) < 1/16 := by norm_num
  -- the points of the graph
  let w' (q : I) : ℂ := v ()*(√c:ℂ)*w q
  have back : (fun q => recenter c (v ()) 0 (w' q)) = w := by
    funext q
    have : (starRingEnd ℂ) (v ())*v () = 1 := by rw [Complex.conj_mul', dir.unit]; norm_num
    have s1 : (√c:ℂ) ≠ 0 := by exact_mod_cast s0.ne'
    simp only [recenter, w', zero_div, Complex.ofReal_zero, sub_zero]
    rw [div_eq_iff s1]; linear_combination (√c:ℂ)*w q*this
  have mean := slow_gap_mean hd dir w' (κ := fun q => κ q*√√c) (fun q => mul_pos (hκ q) q0) hf H fin hc
  simp only [mul_div_cancel_right₀ _ q0.ne'] at mean
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  let V (n : ℕ) (p : ℝ) := (fitFamily (symmetry (v ())) κ c (power_pos (1/16) n) fun q => recenter c (v ()) p (w' q)).gap t
    (ENNReal.ofReal (power (1/64) n)) f
  have small : ∀ᶠ n in atTop, ∀ i j, t i j ≤ ENNReal.ofReal (power (1/64) n) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      ((power_large (by norm_num : (0:ℝ) < 1/64)).eventually_ge_atTop (t i j).toReal).mono fun n h =>
        (ENNReal.le_ofReal_iff_toReal_le (fin i j) (power_pos _ n).le).2 h
  have hR (q) : ‖w' q‖ ≤ ∑ i, ‖w' i‖ :=
    Finset.single_le_sum (f := fun i => ‖w' i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  have R0 : 0 ≤ ∑ i, ‖w' i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨b, b0, S, -, equi⟩ := ginibre_gap_near (Limit.symmetry_cases (v ())) hκ hf (by positivity : 0 ≤ 2*(1+∑ i, ‖w' i‖)/√c)
    (by positivity : 0 < ε/4)
  let a := min 1 (b*(2*√c))
  have a0 : 0 < a := by positivity
  obtain ⟨e, e0, charge⟩ := common_charges h16 (by norm_num) hd a0
  filter_upwards [small, slow_dist c0, (fit_large c0 (power_large h16)).eventually_ge_atTop S, charge,
    mean.eventually_lt_const (by positivity : 0 < e*(ε/4))] with n s dist hS charge mean
  have pos (p) : 0 ≤ V n p := CopyFamily.gap_nonneg _ H s hf.1.continuous.measurable hB
  have near (p : ℝ) (hp : |p| < a) : |V n 0-V n p| ≤ ε/4 := by
    have x (p : ℝ) (hp : |p| ≤ 1) (q) : ‖recenter c (v ()) p (w' q)‖ ≤ 2*(1+∑ i, ‖w' i‖)/√c :=
      recenter_norm c0 (dir.unit ()) (hp.trans (by linarith)) ((hR q).trans (by linarith))
    have cl (y) (hy : y ≤ ENNReal.ofReal (power (1/64) n)) : Close (fitFamily (symmetry (v ())) κ c (power_pos (1/16) n)
        fun q => recenter c (v ()) 0 (w' q)) (fitFamily (symmetry (v ())) κ c (power_pos (1/16) n)
        fun q => recenter c (v ()) p (w' q)) b y y :=
      ⟨dist y hy, dist y hy, (by simp [fitFamily, b0.le])⟩
    exact equi _ _ _ _ t t _ _ (fitFamily_ginibre _ c _ _) (fitFamily_ginibre _ c _ _) hS hS H H s s (x 0 (by simp))
      (x p (hp.le.trans (min_le_left _ _))) (fun q => by
        rw [recenter_sub c0, zero_sub, abs_neg, div_le_iff₀ (by positivity)]; exact hp.le.trans (min_le_right _ _))
      (fun i j => cl _ (s i j)) (cl _ le_rfl)
  have V0 : V n 0 = (fitFamily (symmetry (v ())) κ c (power_pos (1/16) n) w).gap t (ENNReal.ofReal (power (1/64) n)) f := by
    simp only [V, back]
  rw [← V0, dist_zero_right, Real.norm_of_nonneg (pos 0)]
  set A := {X : Sample n | |commonAt (1/16) d 1 n X| < a}
  have low : (tiltedLaw d (power (1/16)) n).real A*(V n 0-ε/4) ≤
      ∫ X, V n (commonAt (1/16) d 1 n X) ∂tiltedLaw d (power (1/16)) n := by
    rw [← smul_eq_mul, ← integral_indicator_const _ A.toFinite.measurableSet]
    refine integral_mono .of_finite .of_finite fun X => ?_
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX]
      have := (abs_le.1 (near (commonAt (1/16) d 1 n X) hX)).2
      linarith
    · rw [Set.indicator_of_notMem hX]; exact pos _
  by_contra! large
  have := mul_le_mul charge (by linarith : ε/4 ≤ V n 0-ε/4) (by positivity) measureReal_nonneg
  exact absurd (this.trans low) (not_le.2 mean)
end point

/-- A limit of split times. -/
lemma split_limit {ι : Type} {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (H : ∀ᶠ n in atTop, SplitTimes (h n))
    (t : Tendsto h atTop (𝓝 τ)) : SplitTimes τ := by
  have e (i j) : Tendsto (fun n => h n i j) atTop (𝓝 (τ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
  exact ⟨fun i => tendsto_nhds_unique (e i i) (tendsto_const_nhds.congr' (H.mono fun n H => (H.self i).symm)),
    fun i j => tendsto_nhds_unique (e i j) ((e j i).congr' (H.mono fun n H => H.symm j i)),
    fun i j k => le_of_tendsto_of_tendsto (e i j) ((e i k).max (e k j)) (H.mono fun n H => H.ultra i j k)⟩

/-- The gap of two groups is small in the limit if they separate at a late time. -/
def Decays (Q : ℕ → CopyFamily N I) : Prop :=
  ∀ (ι : Type) [Fintype ι] (h : ℕ → ι → ι → ℝ≥0∞) (τ : ι → ι → ℝ≥0∞), (∀ᶠ n in atTop, SplitTimes (h n)) →
    Tendsto h atTop (𝓝 τ) → (∀ i j, τ i j ≠ ⊤) → ∀ f : (ι × I → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      ∀ R : ℝ, ∀ ε > 0, ∃ s : ℝ, R ≤ s ∧ ∀ᶠ n in atTop, (Q n).gap (h n) (ENNReal.ofReal s) f ≤ ε

/-- One size and one time m at which the gap is small, for all times up to m at small distances. -/
private lemma small_gap (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) (w : I → ℂ) {f : (ι × I → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f) {t : ι → ι → ℝ≥0∞} (H : SplitTimes t) (fin : ∀ i j, t i j ≠ ⊤) {ε b : ℝ}
    (hε : 0 < ε) (b0 : 0 < b) (S : ℕ) (R : ℝ) : ∃ (T m : ℝ) (T0 : 0 < T), 0 < m ∧ R ≤ m ∧ S ≤ fitSize 2 T ∧
      (fitFamily N κ 2 T0 w).gap t (ENNReal.ofReal m) f ≤ ε ∧ (∀ i j, (t i j).toReal < m) ∧ ∀ x ≤ ENNReal.ofReal m,
        √(fitSize 2 T:ℝ)*(1-linearCorr T x) ≤ √√(fitSize 2 T:ℝ)/8-1 ∧
          |√(fitSize 2 T:ℝ)*(1-linearCorr T x)-1/√2*x.toReal| ≤ b := by
  -- a graph with this noise
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ symmetry u = N := by
    rcases hN with rfl | rfl
    exacts [⟨Complex.I, by simp, by simp [symmetry]⟩, ⟨1, by simp, by simp [symmetry]⟩]
  have dir : Directions (fun _ : Unit => u) fun _ _ => u := ⟨fun _ => hu, fun _ _ ne => (ne rfl).elim, fun _ _ => hu,
    fun _ => tendsto_const_nhds, fun _ h _ => h⟩
  have c0 : (0:ℝ) < 2 := two_pos
  have s0 := Real.sqrt_pos.2 c0
  have point := slow_gap_point (d := 2) (by norm_num) dir w hκ hf H fin (c := 2) (by norm_num)
  have T16 := power_large (by norm_num : (0:ℝ) < 1/16)
  have T64 := power_large (by norm_num : (0:ℝ) < 1/64)
  have small : ∀ᶠ n in atTop, ∀ i j, (t i j).toReal < power (1/64) n :=
    eventually_all.2 fun i => eventually_all.2 fun j => T64.eventually_gt_atTop _
  obtain ⟨n, gap, st, dist, hS, f1, hR, hT⟩ := ((point.eventually_le_const hε).and (small.and ((slow_dist c0).and
    (((fit_large c0 T16).eventually_ge_atTop S).and ((slow_fits c0).and ((T64.eventually_ge_atTop R).and
      (T16.eventually_ge_atTop (√2/b)))))))).exists
  have T0 := power_pos (1/16) n
  refine ⟨_, _, T0, power_pos (1/64) n, hR, hS, gap, st, fun x hx => ⟨dist x hx, ?_⟩⟩
  have fits := fit_bounds c0 (f1.2.1.trans (div_le_div_of_nonneg_right f1.1 s0.le))
  have xT := hx.trans (ENNReal.ofReal_le_ofReal f1.1)
  rw [linear_gap T0 xT, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 fits.1) ENNReal.toReal_nonneg)]
  refine (mul_le_mul (sub_le_iff_le_add'.2 fits.2) (ENNReal.toReal_le_of_le_ofReal T0.le xT) ENNReal.toReal_nonneg
    (by positivity)).trans ?_
  rw [div_le_iff₀ b0] at hT
  rw [show √2/power (1/16) n^2*power (1/16) n = √2/power (1/16) n by field_simp, div_le_iff₀ T0]; linarith

/-- **Decay for Gaussian copies.** -/
theorem canonical_decays (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {Q : ℕ → CopyFamily N I} {w : I → ℂ}
    {lam : ℝ} (lam0 : 0 < lam) (L : Canonical Q κ w lam) : Decays Q := by
  intro ι _ h τ H lim fin f hf R ε hε
  have Hτ := split_limit H lim
  -- the times of the graph with the same distances
  let k : ℝ := √2*lam
  have k0 : 0 < k := by positivity
  let t (i j : ι) : ℝ≥0∞ := ENNReal.ofReal k*τ i j
  have Ht : SplitTimes t := ⟨fun i => by simp [t, Hτ.self], fun i j => by simp only [t, Hτ.symm i j], fun i j l => by
    simp only [t, ← mul_max]; exact mul_le_mul_right (Hτ.ultra i j l) _⟩
  have ft (i j) : t i j ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin i j)
  have rt (i j) : (t i j).toReal = k*(τ i j).toReal := by simp [t, ENNReal.toReal_mul, k0.le]
  obtain ⟨W, hW, gQ⟩ := L.points
  obtain ⟨b, b0, S, -, near⟩ := ginibre_gap_near hN hκ hf (by positivity : 0 ≤ ‖w‖+1) (half_pos hε)
  obtain ⟨T, m, T0, h0, hR, hS, gap, st, dist⟩ := small_gap hN hκ w hf Ht ft (half_pos hε) (half_pos b0) S (k*R)
  have le (i j) : t i j ≤ ENNReal.ofReal m := (ENNReal.le_ofReal_iff_toReal_le (ft i j) h0.le).2 (st i j).le
  have slow {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal m) {y : ℝ} (e : x.toReal = k*y) :
      |√(fitSize 2 T:ℝ)*(1-linearCorr T x)-lam*y| ≤ b/2 := by
    have e' : lam*y = 1/√2*x.toReal := by rw [e]; simp only [k]; field_simp
    rw [e']; exact (dist x hx).2
  refine ⟨m/k, by rw [le_div_iff₀ k0, mul_comm]; exact hR, ?_⟩
  have dQ {x : ℕ → ℝ≥0∞} {s : ℝ≥0∞} (hs : s ≠ ⊤) (hx : Tendsto x atTop (𝓝 s)) : ∀ᶠ j in atTop,
      |√((Q j).size:ℝ)*(1-(Q j).C (x j))-lam*s.toReal| < b/2 ∧ √((Q j).size:ℝ)*(1-(Q j).C (x j)) ≤ √√((Q j).size:ℝ)/8-1 := by
    have d := L.dist _ _ hs hx
    filter_upwards [Metric.tendsto_nhds.1 d _ (half_pos b0), d.eventually_le_const (lt_add_one _),
      root_large L.size (lam*s.toReal+1+1)] with j a a' g
    exact ⟨a, by linarith⟩
  have ent (i j) : Tendsto (fun n => h n i j) atTop (𝓝 (τ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim i) j
  have hτ (i j) : τ i j < ENNReal.ofReal (m/k) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (fin i j), lt_div_iff₀ k0, mul_comm, ← rt]; exact st i j
  have es : (ENNReal.ofReal (m/k)).toReal = m/k := ENNReal.toReal_ofReal (by positivity)
  have bound : ∀ᶠ j in atTop, ‖W j-w‖ ≤ b ∧ ‖W j‖ ≤ ‖w‖+1 :=
    ((Metric.tendsto_nhds.1 hW b b0).mono fun n hn => by rw [dist_eq_norm] at hn; exact hn.le).and
      (hW.norm.eventually_le_const (lt_add_one _))
  filter_upwards [H, gQ, L.size.eventually_ge_atTop S, bound, dQ ENNReal.ofReal_ne_top (x := fun _ => ENNReal.ofReal (m/k))
    tendsto_const_nhds, eventually_all.2 fun i => eventually_all.2 fun j => dQ (fin i j) (ent i j),
    eventually_all.2 fun i => eventually_all.2 fun j => (ent i j).eventually_lt_const (hτ i j)] with j H gQ hj bw ds dt lt
  have pair {x y a : ℝ} (hx : |x-a| ≤ b/2) (hy : |y-a| < b/2) : |x-y| ≤ b := by
    have := abs_sub_le x a y
    rw [abs_sub_comm a y] at this; linarith
  have key := near (fitFamily N κ 2 T0 w) (Q j) w (W j) t (h j) (ENNReal.ofReal m) (ENNReal.ofReal (m/k))
    (fitFamily_ginibre κ 2 T0 w) gQ hS hj Ht H le (fun a b => (lt a b).le) (fun q => (norm_le_pi_norm w q).trans (by linarith))
    (fun q => (norm_le_pi_norm (W j) q).trans bw.2) (fun q => by
      rw [norm_sub_rev]; exact (norm_le_pi_norm (W j-w) q).trans bw.1)
    (fun a b => ⟨(dist _ (le a b)).1, (dt a b).2, pair (slow (le a b) (rt a b)) (dt a b).1⟩)
    ⟨(dist _ le_rfl).1, ds.2, pair (slow le_rfl (by rw [ENNReal.toReal_ofReal h0.le]; field_simp)) (es ▸ ds.1)⟩
  linarith [(abs_le.1 key).1]

end SparseEdge.Prediction
