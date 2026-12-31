module

public import SparseEdge.Nearby.NoiseApart
public import SparseEdge.Nearby.NoiseTrace
public import SparseEdge.Pencil.Flow
public import SparseEdge.Process.Endpoint

@[expose] public section


/-! # Replacement of removed edges by noise at nearby shifts

Let the
shifts z_{ri}, i ∈ I, lie in a window of size O(1/√n) around the direction v_r, for finitely many directions. In a test of
all counts and of the score the sparse matrix can be replaced by the thinned matrix plus Gaussian noise of variance
T = n^(1/16), with ONE Gaussian matrix N_r for all shifts near v_r and independent matrices for different directions
(`nearby_replacement`). The test may be any smooth compactly supported function of all counts. The directions are nonreal,
and pairwise neither equal nor conjugate. For products over the directions the mean over the noises is the product of the
means `pencilMean` of the folder `Pencil`, given the thinned matrix (`nearby_replacement_prod`).

`nearby_replacement_noise` also allows a real direction with one real noise. There the second-order terms of all nearby
shifts match exactly, also at nonreal shifts.

`nearby_replacement_weight` is the general form, where the test also has a weight which depends on the time and on
the coins. The folder `Assembly` uses it for the numbers of walks and of edges.

The proof is the interpolation of the folder `Noise`. Its two inputs are the bound of the count at an auxiliary width
(`Closing.wide`, one shift at a time) and the correlation of the lower rows (`Shared.corr_bound`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby
open Green Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Shared
open SingularValues hiding scale

variable {Γ I : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I]

/-- **Replacement at nearby shifts with a weight**, with one noise of the symmetry `Z r` for all shifts near v r.
The noise is real, or circular at a nonreal direction. The errors δ of the weight are small (`Replace.Weight`). -/
theorem nearby_replacement_weight {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) {Z : Γ → Noise}
    (kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ v r ≠ conj (v r))
    (c : ℕ → Γ → ℂ) (hc : ∀ n r, ‖c n r‖ = 1) (lim : ∀ r, Tendsto (fun n => c n r) atTop (𝓝 (v r)))
    {z : Γ → I → ℕ → ℂ} {C : ℝ} (near : ∀ᶠ n : ℕ in atTop, ∀ r i, ‖z r i n-c n r‖ ≤ C/√n)
    {κ : Γ → I → ℝ} (hκ : ∀ r i, 0 < κ r i) {F : (Γ × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    {g : ℝ → ℝ} (hg : Flat g)
    {G : ℝ} {δ : ℕ → ℝ} {W W' : ∀ n, ℝ → (Fin n × Fin n → Bool) → ℝ}
    (weight : ∀ᶠ n in atTop, Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (time n)
      G (δ n) (W n) (W' n))
    (hδ : Tendsto (fun n => time n*δ n) atTop (𝓝 0)) (hδ' : Tendsto (fun n => time n*√(δ n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∫ w, W n 0 (fun k => w k.1 k.2)*(g (score d (d/n) w)*
          F (fun l => reg (κ l.1 l.2) ((scale n:ℂ)⁻¹ • shifted d (z l.1 l.2 n) w)))
        ∂bernoulliMatrix n (edgeProb d n))
      -∫ w, W n (time n) (fun k => w k.1 k.2)*(g (S d time n w)*∫ N, F (fun l => reg (κ l.1 l.2)
          ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z l.1 l.2 n) w+√(time n) • (Z l.1).mat (N l.1)))
          ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (Z r).c))) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  let y (l : Γ × I) := z l.1 l.2
  have near' : ∀ᶠ n : ℕ in atTop, ∀ l : Γ × I, ‖y l n-c n l.1‖ ≤ C/√n := near.mono fun n h l => h _ _
  have root : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have conv (l : Γ × I) : Tendsto (y l) atTop (𝓝 (v l.1)) := by
    have diff : Tendsto (fun n => y l n-c n l.1) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (near'.mono fun n h => h l) (root.const_div_atTop C))
    simpa using diff.add (lim l.1)
  have quarter : ∀ᶠ n : ℕ in atTop, ∀ l : Γ × I, ‖y l n-c n l.1‖ ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    filter_upwards [near', (Micro.sp_const C (1/4) (by norm_num)).eventually_le_const zero_lt_one,
      eventually_gt_atTop 0] with n h c hn l
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    refine (h l).trans ?_
    have e : √(n:ℝ) = (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/4:ℝ) := by rw [← Real.rpow_add n0, Real.sqrt_eq_rpow]; norm_num
    rw [e, ← div_div]
    gcongr
  -- the radial offsets are bounded
  let O := |C| * (|C|+2)
  have O0 : 0 ≤ O := by positivity
  let q (l : Γ × I) (n : ℕ) := max (-O) (min O (√n*(‖y l n‖^2-1)))
  have hq l n : |q l n| ≤ O := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have rad : ∀ᶠ n : ℕ in atTop, ∀ l, ‖y l n‖^2 = 1+q l n/√n := by
    filter_upwards [near', eventually_gt_atTop 0] with n h hn l
    have n1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    have n0 : 0 < √(n:ℝ) := by linarith
    have b : |‖y l n‖-1| ≤ |C|/√n := by
      rw [← hc n l.1]
      exact (abs_norm_sub_norm_le _ _).trans ((h l).trans (by gcongr; exact le_abs_self C))
    have b1 : |C|/√n ≤ |C| := div_le_self (abs_nonneg _) n1
    have u : ‖y l n‖+1 ≤ |C|+2 := by linarith [le_abs_self (‖y l n‖-1)]
    have w : |√n*(‖y l n‖^2-1)| ≤ O := by
      rw [show √(n:ℝ)*(‖y l n‖^2-1) = √n*((‖y l n‖-1)*(‖y l n‖+1)) by ring, abs_mul, abs_mul, abs_of_pos n0,
        abs_of_nonneg (by positivity : 0 ≤ ‖y l n‖+1)]
      calc _ ≤ √n*(|C|/√n * (|C|+2)) := by gcongr
        _ = _ := by simp only [O]; field_simp
    have := abs_le.1 w
    simp only [q]
    rw [min_eq_right this.2, max_eq_right this.1]; field_simp; ring
  have hd' : 1 < (d:ℝ) := hd
  obtain ⟨g₀, A⟩ := apart_of_limits (Prod.fst : Γ × I → Γ) (by norm_num : (0:ℝ) < 1/4) hv conv
    (quarter.mono fun n h l => ⟨_, hc n l.1, h l⟩) distinct kind
  obtain ⟨L, ρ, hρ, tame⟩ := tame_test (Λ := Γ × I) hg hF hs
  obtain ⟨m, hm, m0, corr⟩ := corr_bound (J := fun _ => Unit) (η := fun l _ => κ l.1 l.2) Prod.fst hd'
    (fun l _ => hκ _ _) A
  have key := replacement_of_trace_weight (T := time) (a := scale) Prod.fst hd' (by norm_num : (0:ℝ) < 1/4)
    time_pos slow scaling y (fun l n => c n l.1) (fun l n => hc n _) quarter (fun l _ => hκ l.1 l.2) hρ tame Z
    (fun l => wide hd (o := fun _ => q l) (fun _ => hq l) (rad.mono fun n h _ => h l) Z)
    (μ := fun n => m n*(n:ℝ)^(-(1/4):ℝ)) (Decor.rate_zero hm m0 time_pos (by norm_num : (0:ℝ) < 1/8)
      (by filter_upwards [slow] with n h; rwa [show (1/4-1/8 : ℝ) = 1/8 by norm_num])) ?_ weight hδ hδ'
  · simpa only [Sum.elim_inl, Sum.elim_inr, integral_const_mul, Real.toNNReal_coe] using key
  · filter_upwards [corr, slow, scaling, eventually_gt_atTop 0] with n h t sc hn s hs
    rw [sc]
    exact h s hs.1.le (hs.2.le.trans (t.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by norm_num))))

/-- **Replacement at nearby shifts**, with one noise of the symmetry `Z r` for all shifts near v r. The noise is
real, or circular at a nonreal direction. -/
theorem nearby_replacement_noise {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) {Z : Γ → Noise}
    (kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ v r ≠ conj (v r))
    {z : Γ → I → ℕ → ℂ} {C : ℝ} (near : ∀ᶠ n : ℕ in atTop, ∀ r i, ‖z r i n-v r‖ ≤ C/√n)
    {κ : Γ → I → ℝ} (hκ : ∀ r i, 0 < κ r i) {F : (Γ × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    {g : ℝ → ℝ} (hg : Flat g) :
    Tendsto (fun n =>
      (∫ w, g (score d (d/n) w)*F (fun l => reg (κ l.1 l.2) ((scale n:ℂ)⁻¹ • shifted d (z l.1 l.2 n) w))
        ∂bernoulliMatrix n (edgeProb d n))
      -∫ w, g (S d time n w)*∫ N, F (fun l => reg (κ l.1 l.2)
          ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z l.1 l.2 n) w+√(time n) • (Z l.1).mat (N l.1)))
          ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (Z r).c)) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  simpa only [one_mul] using nearby_replacement_weight hd hv distinct kind (fun _ => v)
    (fun _ => hv) (fun _ => tendsto_const_nhds) near hκ hF hs hg (δ := fun _ => 0)
    (.of_forall fun n => .one _ _ (time n)) (by simp) (by simp)

/-- **Replacement at nearby shifts.** Let v r be finitely many nonreal unit numbers, pairwise neither equal nor conjugate,
and let z r i be shifts at distance O(1/√n) from v r. In a smooth compactly supported test F of all counts, times a flat
test g of the score, the sparse matrix can be replaced by the tilted one with Gaussian noise. All shifts near v r have
the same circular matrix N r, and these are independent for different r. -/
theorem nearby_replacement {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1) (nonreal : ∀ r, (v r).im ≠ 0)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    {z : Γ → I → ℕ → ℂ} {C : ℝ} (near : ∀ᶠ n : ℕ in atTop, ∀ r i, ‖z r i n-v r‖ ≤ C/√n)
    {κ : Γ → I → ℝ} (hκ : ∀ r i, 0 < κ r i) {F : (Γ × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    {g : ℝ → ℝ} (hg : Flat g) :
    Tendsto (fun n =>
      (∫ w, g (score d (d/n) w)*F (fun l => reg (κ l.1 l.2) ((scale n:ℂ)⁻¹ • shifted d (z l.1 l.2 n) w))
        ∂bernoulliMatrix n (edgeProb d n))
      -∫ w, g (S d time n w)*∫ N, F (fun l => reg (κ l.1 l.2)
          ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z l.1 l.2 n) w+√(time n) • complexNoise.mat (N l.1)))
          ∂(Measure.pi fun _ : Γ => std (Fin n × Fin n × Fin complexNoise.c)) ∂tiltedLaw d time n) atTop (𝓝 0) :=
  nearby_replacement_noise hd hv distinct (fun r => .inr ⟨rfl, fun e => nonreal r (Complex.conj_eq_iff_im.1 e.symm)⟩)
    near hκ hF hs hg

/-- **Replacement at nearby shifts for products over the directions.** Given the tilted matrix, the mean over the noises is
the product of the Gaussian means of the pencils at the directions. -/
theorem nearby_replacement_prod {I : Type} [Fintype I] [DecidableEq I] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ}
    (hv : ∀ r, ‖v r‖ = 1)
    (nonreal : ∀ r, (v r).im ≠ 0) (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    {z : Γ → I → ℕ → ℂ} {C : ℝ} (near : ∀ᶠ n : ℕ in atTop, ∀ r i, ‖z r i n-v r‖ ≤ C/√n)
    {κ : Γ → I → ℝ} (hκ : ∀ r i, 0 < κ r i) {F : Γ → (I → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) {g : ℝ → ℝ} (hg : Flat g) :
    Tendsto (fun n =>
      (∫ w, g (score d (d/n) w)*∏ r, F r (fun i => reg (κ r i) ((scale n:ℂ)⁻¹ • shifted d (z r i n) w))
        ∂bernoulliMatrix n (edgeProb d n))
      -∫ w, g (S d time n w)*∏ r, Pencil.pencilMean complexNoise (κ r) (F r) (time n)
          (fun i => (scale n:ℂ)⁻¹ • tiltedQ d (time n) (z r i n) w) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  have smooth : ContDiff ℝ ∞ fun x : Γ × I → ℝ => ∏ r, F r fun i => x (r, i) :=
    contDiff_prod fun r _ => (hF r).comp (contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Γ × I => ℝ) (r, i))
  have supp : HasCompactSupport fun x : Γ × I → ℝ => ∏ r, F r fun i => x (r, i) := by
    choose ρ hρ using fun r => (hs r).isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Γ × I → ℝ) (∑ r, |ρ r|))
      fun x hx => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_)
    exact (norm_le_pi_norm (fun i => x (l.1, i)) l.2).trans ((hρ _ _ (subset_tsupport _
      (prod_ne_zero_iff.1 hx l.1 (mem_univ _)))).trans ((le_abs_self _).trans
        (single_le_sum (f := fun r => |ρ r|) (fun r _ => abs_nonneg _) (mem_univ l.1))))
  refine (nearby_replacement hd hv nonreal distinct near hκ smooth supp hg).congr fun n => ?_
  congr 2; funext w
  exact congrArg (g _*·) (integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun _ : Γ => std (Fin n × Fin n × Fin complexNoise.c)) fun r N => F r fun i => reg (κ r i)
      ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z r i n) w+√(time n) • complexNoise.mat N))

end SparseEdge.Nearby
