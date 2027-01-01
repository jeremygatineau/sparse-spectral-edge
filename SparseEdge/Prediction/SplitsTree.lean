module

public import SparseEdge.Prediction.SplitsTreeReplace

@[expose] public section


/-! # Given the graph retained at n^θ, the completions of a tree are Gaussian copies

For 0 < θ ≤ 1/16 and T = n^θ let the completions separate at times h_ij ≤ T. `replace_splits` says that the conditional mean
given the graph A retained at T of a continuous compactly supported test of all counts is close in L¹ to its mean for the
scaled matrix of A with √T times Gaussian copies of the correlations 1 - h_ij/T. The bound is uniform in the split times.
For products over the completions this is `trees_close`. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Assembly
open SingularValues hiding scale

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ}

/-- The split times of a tree with the root at n^θ. -/
def Rooted (θ : ℝ) (n : ℕ) (h : ι → ι → ℝ≥0∞) : Prop := SplitTimes h ∧ ∀ i j, h i j ≤ ENNReal.ofReal (power θ n)

/-- The sizes and the split times of trees with the root at n^θ, for n → ∞. -/
def rootedTimes (θ : ℝ) (ι : Type) : Filter (ℕ × (ι → ι → ℝ≥0∞)) := comap Prod.fst atTop ⊓ 𝓟 {p | Rooted θ p.1 p.2}

omit [Fintype ι] in
lemma rootedTimes_iff {θ : ℝ} {Q : ℕ × (ι → ι → ℝ≥0∞) → Prop} :
    (∀ᶠ p in rootedTimes θ ι, Q p) ↔ ∀ᶠ n in atTop, ∀ h, Rooted θ n h → Q (n, h) := by
  rw [rootedTimes, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun n => ⟨fun h x hx => h (n, x) rfl hx, by rintro h ⟨_, x⟩ rfl hx; exact h x hx⟩)

/-- **Completions of a tree are Gaussian copies.** The conditional mean of a test of all counts given the graph retained at
n^θ is close in L¹ to the Gaussian mean, uniformly in the split times h_ij ≤ n^θ. -/
theorem replace_splits (hd : 1 < (d:ℝ)) (D : Directions v z) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1/16) (w : I → ℂ)
    {κ : I → ℝ} (hκ : ∀ q, 0 < κ q) {F : (Labels Γ ι I → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ι → ι → ℝ≥0∞, SplitTimes h → (∀ i j, h i j ≤ ENNReal.ofReal (power θ n)) →
      ∫ A, |splitMean θ d z w κ F h n A-gaussSplitMean θ d v z w κ F h n A| ∂tiltedLaw d (power θ) n ≤ ε := by
  classical
  suffices H : ∀ᶠ p in rootedTimes θ ι, ∫ A, |splitMean θ d z w κ F p.2 p.1 A-gaussSplitMean θ d v z w κ F p.2 p.1 A|
      ∂tiltedLaw d (power θ) p.1 ≤ ε from (rootedTimes_iff.1 H).mono fun n a h hh hT => a h ⟨hh, hT⟩
  rcases isEmpty_or_nonempty I with _ | _
  · refine .of_forall fun p => ?_
    have (x : Labels Γ ι I → ℝ) : F x = F 0 := congrArg F (Subsingleton.elim _ _)
    simp only [splitMean, gaussSplitMean, this (fun _ => _), integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      smul_zero]
    exact hε.le
  let Z r := symmetry (v r)
  let e : Labels Γ ι I ≃ ι × (Γ × I) := ⟨fun l => (l.1.2, l.1.1, l.2), fun q => ((q.2.1, q.1), q.2.2), fun _ => rfl, fun _ => rfl⟩
  let swap (x : Labels Γ ι I → ℝ) (q : ι × (Γ × I)) : ℝ := x (e.symm q)
  have me : Measurable swap := by fun_prop
  let X (p : ℕ × (ι → ι → ℝ≥0∞)) (A : Sample p.1) (ω : Finset ι → Sample p.1) (l : Labels Γ ι I) : ℝ :=
    cnt d z w κ p.1 (fill A (splitCopy l.1.2 ω)) (l.1.1, l.2)
  let Y (p : ℕ × (ι → ι → ℝ≥0∞)) (A : Sample p.1) (g : ∀ r, Finset ι → Bulk.EdgeMixed.space (Z r) p.1) : Labels Γ ι I → ℝ :=
    rowsCounts Z κ (fun r q => nearbyAt θ d (z p.1 r) (w q) p.1 A) (rowsFamily Z (rootCoef (power θ p.1) p.2) g)
  have mX p A : Measurable (swap ∘ X p A) := .of_discrete
  have mY p A : Measurable (swap ∘ Y p A) := me.comp (measurable_rows Z κ _ _)
  let μ (p : ℕ × (ι → ι → ℝ≥0∞)) (A : Sample p.1) := (splitsFrom d (ENNReal.ofReal (power θ p.1)) p.2 p.1).map (swap ∘ X p A)
  let ν (p : ℕ × (ι → ι → ℝ≥0∞)) (A : Sample p.1) := (Measure.pi fun r => partsLaw (Z r) (Finset ι) p.1).map (swap ∘ Y p A)
  have : ∀ p A, IsProbabilityMeasure (μ p A) := fun p A => (Measure.isProbabilityMeasure_map_iff (mX p A).aemeasurable).2 inferInstance
  have : ∀ p A, IsProbabilityMeasure (ν p A) := fun p A => (Measure.isProbabilityMeasure_map_iff (mY p A).aemeasurable).2 inferInstance
  have cF : Continuous fun y : ι × (Γ × I) → ℝ => F fun l => y (e l) := hF.comp (by fun_prop)
  have key := dense_means (L := rootedTimes θ ι) (fun p => tiltedLaw d (power θ) p.1) μ ν (fun G hG => ?_)
    cF (support_reindex e hs)
  · refine (key.eventually_le_const hε).mono fun p hp => ?_
    refine (integral_congr_ae (.of_forall fun A => ?_)).trans_le hp
    simp only [μ, ν]
    rw [integral_map (mX p A).aemeasurable cF.aestronglyMeasurable,
      integral_map (mY p A).aemeasurable cF.aestronglyMeasurable, gaussSplitMean_rows]
    rfl
  · refine Metric.tendsto_nhds.2 fun ε hε => rootedTimes_iff.2 ?_
    have cG : Continuous fun y : ι × (Γ × I) → ℝ => ∏ i, G i fun q => y (i, q) :=
      continuous_finsetProd _ fun i _ => (hG i).1.continuous.comp (by fun_prop)
    filter_upwards [trees_close hd D hκ (w := w) (fun i => (hG i).1) (fun i => (hG i).2) _ (half_pos hε),
      eventually_gt_atTop 0] with n H hn h ⟨hh, hT⟩
    have T1 : power θ n ≤ (n:ℝ)^(1/8:ℝ) := (power_eq θ0.le hn).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (θ1.trans (by norm_num)))
    have b := H (power θ n) (power_pos θ n).le T1 h hh hT
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _), tiltedLaw, matrix_avg]
    refine lt_of_le_of_lt (le_trans (le_of_eq (congrArg _ (funext fun A => ?_))) b) (half_lt_self hε)
    simp only [μ, ν]
    rw [integral_map (mX (n, h) _).aemeasurable cG.aestronglyMeasurable,
      integral_map (mY (n, h) _).aemeasurable cG.aestronglyMeasurable]
    rfl

/-- The same along any sequence of trees with the root at n^θ. -/
theorem replace_splits_tendsto (hd : 1 < (d:ℝ)) (D : Directions v z) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1/16) (w : I → ℂ)
    {κ : I → ℝ} (hκ : ∀ q, 0 < κ q) {F : (Labels Γ ι I → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F)
    {h : ℕ → ι → ι → ℝ≥0∞} (hh : ∀ n, SplitTimes (h n)) (hT : ∀ n i j, h n i j ≤ ENNReal.ofReal (power θ n)) :
    Tendsto (fun n => ∫ A, |splitMean θ d z w κ F (h n) n A-gaussSplitMean θ d v z w κ F (h n) n A|
      ∂tiltedLaw d (power θ) n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [replace_splits hd D θ0 θ1 w hκ hF hs (half_pos hε)] with n H
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (H _ (hh n) (hT n)).trans_lt (half_lt_self hε)

end SparseEdge.Prediction
