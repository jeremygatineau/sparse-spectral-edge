module

public import SparseEdge.Prediction.SplitsAgreeData

@[expose] public section


/-! # The retained graph and the model with several split times

The scaled matrix of the graph A retained at T = n^(1/16) and the Ginibre matrix of the model with p = P_n(A) have the data of
the same pencil. So after adding √T times Gaussian copies with the correlations 1 - h_ij/T they have nearly the same means of
products of tests (`split_products`), in L¹ over A and for all arrays of split times h_ij ≤ T. If this failed, it would fail
for a sequence of graphs along which P_n and all h_ij converge. This contradicts `data_agree`. -/
open MeasureTheory Filter Topology Metric Finset
open scoped NNReal ENNReal ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Nearby
open SingularValues hiding scale

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ} {κ : I → ℝ}

/-- The counts of all copies of the model for the correlations of the rows b, given the retained graph A. -/
def splitCounts (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (w : I → ℂ) (κ : I → ℝ) (b : ι → Finset ι → ℝ) (n : ℕ) (A : Sample n)
    (g : ∀ r, Finset ι → space (symmetry (v r)) (m n)) (l : Labels Γ ι I) : ℝ :=
  Resolvent.reg (κ l.2) (Eigen.pencil (modelPencil d 1 (spread' v) (level m) n l.1 (splitSample v b (A, g)))
    (levelSlope (spread' v) m n l.1) (w l.2))

omit [Fintype Γ] [Fintype I] in
lemma measurable_splitCounts (d : ℝ) (w : I → ℂ) (κ : I → ℝ) (b : ι → Finset ι → ℝ) {n : ℕ} (A : Sample n) :
    Measurable (splitCounts d v m w κ b n A) := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [splitCounts, model_pencil]
  refine measurable_reg fun i j => ?_
  have h : Measurable fun g : ∀ r, Finset ι → space (symmetry (v r)) (m n) =>
      (symmetry (v l.1.1)).mat (mixed b l.1.2 (g l.1.1)) i j :=
    ((measurable_mat (symmetry (v l.1.1))).comp ((mixed_measurable b l.1.2).comp (measurable_pi_apply l.1.1))).eval_matrix
  exact (h.const_smul (√(time n))).const_add (Eigen.pencil (level m n l.1 (radial d 1 n A)) (levelSlope (spread' v) m n l.1)
    (w l.2) i j)

omit [Fintype I] in
/-- The mean of a product over the directions is the product of the means. -/
lemma splitCounts_prod (d : ℝ) (w : I → ℂ) (κ : I → ℝ) (F : Γ → (ι × I → ℝ) → ℝ) (h : ι → ι → ℝ≥0∞) {n : ℕ} (A : Sample n)
    (hp : 0 < time n+radial d 1 n A) :
    ∫ g, ∏ r, F r (fun q => splitCounts d v m w κ (splitCoef (linearCorr (time n)) h) n A g ((r, q.1), q.2)) ∂branchNoise v ι (m n) =
      ∏ r, (dataFamily (symmetry (v r)) κ (time_pos n)
        fun q => Ginibre.slopeLevels (v r) (time n) (radial d 1 n A) (m n) w q).mean h (F r) := by
  have e (g : ∀ r, Finset ι → space (symmetry (v r)) (m n)) (l : Labels Γ ι I) :
      splitCounts d v m w κ (splitCoef (linearCorr (time n)) h) n A g l =
        Resolvent.reg (κ l.2) (Ginibre.slopeLevels (v l.1.1) (time n) (radial d 1 n A) (m n) w l.2+
          √(time n) • (symmetry (v l.1.1)).mat (mixed (splitCoef (linearCorr (time n)) h) l.1.2 (g l.1.1))) := by
    rw [splitCounts, model_pencil]
    exact congrArg (fun X => Resolvent.reg (κ l.2) (X+√(time n) • (symmetry (v l.1.1)).mat
      (mixed (splitCoef (linearCorr (time n)) h) l.1.2 (g l.1.1)))) (level_pencil (v := spread' v) hp l.1 w l.2)
  simp only [e]
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun r => partsLaw (symmetry (v r)) (Finset ι) (m n)) fun r g =>
    F r fun q => Resolvent.reg (κ q.2) (Ginibre.slopeLevels (v r) (time n) (radial d 1 n A) (m n) w q.2+
      √(time n) • (symmetry (v r)).mat (mixed (splitCoef (linearCorr (time n)) h) q.1 g))

variable (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) (w : I → ℂ)
include hd dir

omit [Fintype Γ] hd in
/-- A sequence of retained graphs with the data has the data in the limit. -/
private lemma graph_fits {M : ℝ} (M0 : 0 ≤ M) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {A : ∀ k, Sample (n k)}
    (hA : ∀ k, |commonAt (1/16) d 1 (n k) (A k)| ≤ M) (r : Γ) (data : ∀ η > 0, ∀ᶠ k in atTop, PencilData (points w)
      (time (n k)) (1/4) ((d:ℝ)/(d-1)) (commonAt (1/16) d 1 (n k) (A k)) η (v r) fun w => nearbyAt (1/16) d (z (n k) r) w (n k) (A k)) :
    FitsLimit (symmetry (v r)) ((d:ℝ)/(d-1)) (M+∑ i, ‖w i‖) (fun k w => nearbyAt (1/16) d (z (n k) r) w (n k) (A k)) w (v r)
      (fun k => time (n k)) fun k => commonAt (1/16) d 1 (n k) (A k) := by
  have R0 : 0 ≤ ∑ i, ‖w i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hR (q) : ‖w q‖ ≤ ∑ i, ‖w i‖ := single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (mem_univ q)
  refine ⟨points w, fun S η η0 => ?_⟩
  filter_upwards [(time_large.comp hn).eventually_ge_atTop S, data η η0] with k hS data
  refine ⟨hS, dir.unit r, (hA k).trans (by linarith), fun q => (hR q).trans (by linarith), fun q => ⟨q, .inl rfl⟩, fun h => ?_, data⟩
  have im := symmetry_real h
  exact ⟨Complex.conj_eq_iff_im.2 im, fun q => ⟨⟨q, .inr rfl⟩,
    nearbyAt_conj (Complex.conj_eq_iff_im.2 (dir.real r im _)) _ d (w q) _ _⟩⟩

include size in
omit [Fintype Γ] in
/-- The matrices of the model have the same data. -/
private lemma model_fits {M : ℝ} (M0 : 0 ≤ M) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {p : ℕ → ℝ} (hp : ∀ k, |p k| ≤ M) (r : Γ) :
    FitsLimit (symmetry (v r)) ((d:ℝ)/(d-1)) (M+∑ i, ‖w i‖)
      (fun k => Ginibre.slopeLevels (v r) (time (n k)) (p k) (m (n k)) fun w => w) w (v r) (fun k => time (n k)) p := by
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have R0 : 0 ≤ ∑ i, ‖w i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hR (q) : ‖w q‖ ≤ ∑ i, ‖w i‖ := single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (mem_univ q)
  obtain ⟨L, L', -, L1, model⟩ := model_points c0 (add_nonneg M0 R0)
  have large := time_large.comp hn
  refine ⟨closedBall 0 (M+∑ i, ‖w i‖), fun S η η0 => ?_⟩
  filter_upwards [large.eventually_ge_atTop S, large.eventually_ge_atTop L', (large.const_div_atTop L).eventually_le_const η0]
    with k hS hL rate
  have mem (q) : ‖w q‖ ≤ M+∑ i, ‖w i‖ := (hR q).trans (by linarith)
  refine ⟨hS, dir.unit r, (hp k).trans (by linarith), mem, fun q => mem_closedBall_zero_iff.2 (mem q), fun h => ?_,
    (model _ _ (p k) (v r) hL (size (n k)) (dir.unit r) ((hp k).trans (by linarith))).weaken (L1.trans hL) (by norm_num) rate⟩
  have re := Complex.conj_eq_iff_im.2 (symmetry_real h)
  exact ⟨re, fun q => ⟨by rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem q,
    Ginibre.slope_conj re _ _ _ (w := fun x : Bool => if x then w q else conj (w q)) (q := true) (q' := false) rfl⟩⟩

include size in
/-- **The scaled matrix of the retained graph and the model** have nearly the same means of products of tests over the
directions and the copies. -/
theorem split_products (hκ : ∀ q, 0 < κ q) {G : Γ × ι → (I → ℝ) → ℝ} (hG : ∀ r, ContDiff ℝ ∞ (G r) ∧ HasCompactSupport (G r))
    {h : ℕ → ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n)) :
    Tendsto (fun n => ∫ A, |gaussSplitMean (1/16) d v z w κ (fun x => ∏ r, G r fun q => x (r, q)) (h n) n A-
      ∫ g, ∏ r, G r (fun q => splitCounts d v m w κ (splitCoef (linearCorr (time n)) (h n)) n A g (r, q)) ∂branchNoise v ι (m n)|
        ∂tiltedLaw d (power (1/16)) n) atTop (𝓝 0) := by
  classical
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  let F (r : Γ) : (ι × I → ℝ) → ℝ := prodTest fun i => G (r, i)
  have sF (r) := prodTest_smooth (I := I) fun i => hG (r, i)
  choose B hB using fun r => (sF r).2.exists_bound_of_continuous (sF r).1.continuous
  have e (x : Labels Γ ι I → ℝ) : ∏ r, G r (fun q => x (r, q)) = ∏ r, F r fun q => x ((r, q.1), q.2) := by
    simp only [F, prodTest, Fintype.prod_prod_type]
  have bT (x : Labels Γ ι I → ℝ) : |∏ r, F r fun q => x ((r, q.1), q.2)| ≤ ∏ r, B r := by
    rw [abs_prod]; exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hB r _
  simp only [e]
  have b₁ (n : ℕ) (A : Sample n) : |gaussSplitMean (1/16) d v z w κ (fun x => ∏ r, F r fun q => x ((r, q.1), q.2)) (h n) n A| ≤
      ∏ r, B r := by
    rw [gaussSplitMean_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => mixedMean_bound _ _ (hB r) _ _ _
  have b₂ (n : ℕ) (A : Sample n) : |∫ g, ∏ r, F r (fun q => splitCounts d v m w κ (splitCoef (linearCorr (time n)) (h n)) n A g
      ((r, q.1), q.2)) ∂branchNoise v ι (m n)| ≤ ∏ r, B r := by
    simpa using norm_integral_le_of_norm_le_const (μ := branchNoise v ι (m n)) (f := fun g => ∏ r, F r fun q =>
      splitCounts d v m w κ (splitCoef (linearCorr (time n)) (h n)) n A g ((r, q.1), q.2)) (.of_forall fun g => bT _)
  refine retained_small (by norm_num) le_rfl hd dir w (fun n A => (abs_sub _ _).trans (add_le_add (b₁ n A) (b₂ n A)))
    fun M M0 ε hε => ?_
  by_contra bad
  push Not at bad
  have pick (k : ℕ) := frequently_atTop.1 (bad (1/((k:ℝ)+1)) (by positivity)) k
  choose n hn A hA data big using pick
  -- a subsequence with convergent parameters
  obtain ⟨⟨p₀, τ⟩, -, s, hs, lim⟩ := (isCompact_Icc.prod isCompact_univ).tendsto_subseq
    (x := fun k => (commonAt (1/16) d 1 (n k) (A k), h (n k))) (s := Set.Icc (-M) M ×ˢ Set.univ)
    fun k => ⟨abs_le.1 (hA k), trivial⟩
  have ns : Tendsto (fun k => n (s k)) atTop atTop := (tendsto_atTop_mono hn tendsto_id).comp hs.tendsto_atTop
  have hp : Tendsto (fun k => commonAt (1/16) d 1 (n (s k)) (A (s k))) atTop (𝓝 p₀) := (continuous_fst.tendsto _).comp lim
  have ht : Tendsto (fun k => h (n (s k))) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lim
  have rate (η : ℝ) (η0 : 0 < η) : ∀ᶠ k in atTop, 1/((s k:ℝ)+1) ≤ η :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop).eventually_le_const η0
  have R0 : 0 ≤ ∑ i, ‖w i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have each (r : Γ) := data_agree (Limit.symmetry_cases (v r)) hκ c0 (add_nonneg M0 R0) (fun k => time_pos (n (s k)))
    (time_large.comp ns) hp
    (graph_fits dir w M0 ns (fun k => hA (s k)) r fun η η0 => (rate η η0).mono fun k hk =>
      (data (s k) r).weaken (power_one (1/16) _) le_rfl hk)
    (model_fits hd dir size w M0 ns (fun k => hA (s k)) r) (fun k => H (n (s k))) ht fun i => hG (r, i)
  have prods := prod_sub_small univ (fun r k => CopyFamily.mean_bound _ (hB r)) (fun r k => CopyFamily.mean_bound _ (hB r)) each
  have cut := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (cutoff_large hd (norm_one (α := ℂ)))).comp ns
  have small := prods.norm.eventually_lt_const (by rwa [norm_zero])
  obtain ⟨k, small, cut, h16⟩ := (small.and ((cut.eventually_ge_atTop M).and ((time_large.comp ns).eventually_ge_atTop 16))).exists
  refine (big (s k)).not_ge (le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (gaussSplitMean_prod _ _ _ _ _ _ _ _ _ _) ?_)) small.le)
  -- the parameter of the model is P_n
  have p : radial d 1 (n (s k)) (A (s k)) = commonAt (1/16) d 1 (n (s k)) (A (s k)) := by
    have : common d 1 (n (s k)) (A (s k)) = commonAt (1/16) d 1 (n (s k)) (A (s k)) := (common_inverse _ _ _ _ _).symm
    rw [radial, this]; exact ite_eq_left ((hA _).trans cut)
  rw [splitCounts_prod d w κ F _ _ (root_time h16 (radial_le d 1 _ _)).2.2, p]
  rfl

end SparseEdge.Prediction
