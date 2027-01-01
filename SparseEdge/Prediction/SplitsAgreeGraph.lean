module

public import SparseEdge.Prediction.SplitsAgreeModel
public import SparseEdge.Prediction.SplitsStatGraph

@[expose] public section


/-! # The completions and the model have the same counts, for several split times

This is `SplitGraph` (`split_graph`). Let A be the graph retained at T = n^(1/16). Given A, the mean of a test of the counts of
all completions is the mean for the Gaussian copies of the scaled matrix of A (`replace_splits_tendsto`), and so of the model
(`split_products`). The test may depend on further numbers which are functions of A (`splits_model`), since a test with
compact support is close to one of finitely many tests in which these numbers are fixed (`weighted_means`). The Perron roots,
the numbers of edges and the path sums of all completions are close in probability to those of A (`root_scores`). -/
open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
set_option synthInstance.maxSize 1024
open Bulk.EdgeMixed (space distLaw)
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process Assembly Bulk Limit Nearby Perron Eigen
open Walks hiding power
open SingularValues hiding scale

/-! ### Tests with further numbers -/

/-- **Conditional laws and further numbers.** If two families of conditional laws have asymptotically the same means for
every test, then also for every test which depends on further functions a of the condition. -/
theorem weighted_means {J K : Type*} [Fintype J] [Fintype K] (P : ∀ n, Measure (Sample n)) [∀ n, IsProbabilityMeasure (P n)]
    (μ ν : ∀ n, Sample n → Measure (K → ℝ)) [∀ n A, IsProbabilityMeasure (μ n A)] [∀ n A, IsProbabilityMeasure (ν n A)]
    (same : ∀ F : (K → ℝ) → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∫ A, |∫ y, F y ∂μ n A-∫ y, F y ∂ν n A| ∂P n) atTop (𝓝 0))
    {F : (J ⊕ K → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) (a : ∀ n, Sample n → J → ℝ) :
    Tendsto (fun n => ∫ A, |∫ y, F (Sum.elim (a n A) y) ∂μ n A-∫ y, F (Sum.elim (a n A) y) ∂ν n A| ∂P n) atTop (𝓝 0) := by
  classical
  have elim (b : J → ℝ) : Continuous fun x : K → ℝ => (Sum.elim b x : J ⊕ K → ℝ) :=
    continuous_pi (Sum.rec (fun _ => continuous_const) fun i => continuous_apply i)
  have cs (b : J → ℝ) : HasCompactSupport fun x : K → ℝ => F (Sum.elim b x) :=
    hs.comp_isClosedEmbedding (Function.LeftInverse.isClosedEmbedding (f := fun x q => x (.inr q)) (fun _ => rfl)
      (by fun_prop) (elim b))
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hF
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, δ0, uc⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hF) (ε/4) (by positivity)
  let C : Set (J → ℝ) := (fun x j => x (.inl j)) '' tsupport F
  have cC : IsCompact C := hs.isCompact.image (by fun_prop)
  obtain ⟨t, -, ft, cover⟩ := cC.finite_cover_balls δ0
  have lim := tendsto_finsetSum ft.toFinset fun b _ => same _ (hF.comp (elim b)) (cs b)
  rw [Finset.sum_const_zero] at lim
  filter_upwards [lim.eventually_lt_const (half_pos hε)] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  let D (b : J → ℝ) (A : Sample n) := |∫ y, F (Sum.elim b y) ∂μ n A-∫ y, F (Sum.elim b y) ∂ν n A|
  have near {ρ : Measure (K → ℝ)} [IsProbabilityMeasure ρ] {b b' : J → ℝ} (h : dist b b' < δ) :
      |∫ y, F (Sum.elim b y) ∂ρ-∫ y, F (Sum.elim b' y) ∂ρ| ≤ ε/4 := by
    have int (b : J → ℝ) : Integrable (fun y => F (Sum.elim b y)) ρ :=
      .of_bound (hF.comp (elim b)).aestronglyMeasurable B (.of_forall fun _ => hB _)
    rw [← integral_sub (int b) (int b')]
    suffices c : ∀ y : K → ℝ, |F (Sum.elim b y)-F (Sum.elim b' y)| ≤ ε/4 by
      simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := fun y => F (Sum.elim b y)-F (Sum.elim b' y)) (.of_forall c)
    refine fun y => (uc ((dist_pi_lt_iff δ0).2 fun i => ?_)).le
    rcases i with i | i
    · exact (dist_le_pi_dist b b' i).trans_lt h
    · simpa using δ0
  have point (A : Sample n) : D (a n A) A ≤ ∑ b ∈ ft.toFinset, D b A+ε/2 := by
    have S0 : 0 ≤ ∑ b ∈ ft.toFinset, D b A := sum_nonneg fun _ _ => abs_nonneg _
    by_cases ha : a n A ∈ C
    · obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.1 (cover ha)
      have e₁ := near (ρ := μ n A) h
      have e₂ := near (ρ := ν n A) h
      have s : D b A ≤ ∑ b ∈ ft.toFinset, D b A :=
        single_le_sum (f := fun b => D b A) (fun _ _ => abs_nonneg _) (ft.mem_toFinset.2 hb)
      refine le_trans ?_ (add_le_add_left s _)
      rw [abs_le] at e₁ e₂
      have q := abs_le.1 (le_refl (D b A))
      exact abs_le.2 ⟨by linarith [q.1, e₁.1, e₂.2], by linarith [q.2, e₁.2, e₂.1]⟩
    · have z0 (x : K → ℝ) : F (Sum.elim (a n A) x) = 0 := by
        by_contra ne
        exact ha ⟨_, subset_tsupport F ne, rfl⟩
      have : D (a n A) A = 0 := by simp [D, z0]
      rw [this]; positivity
  refine (integral_mono .of_finite .of_finite point).trans_lt ?_
  rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  exact (add_lt_add_left hn _).trans_eq (add_halves ε)

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ} {κ : I → ℝ}

/-- The counts of all completions, given the retained graph A. -/
def filledCounts (d : ℝ≥0) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (n : ℕ) (A : Sample n) (ω : Finset ι → Sample n)
    (l : Labels Γ ι I) : ℝ := cnt d z w κ n (fill A (splitCopy l.1.2 ω)) (l.1.1, l.2)

/-- **The completions and the model given the retained graph**, jointly with further numbers a(A). -/
theorem splits_model (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) (w : I → ℂ) (hκ : ∀ q, 0 < κ q)
    {h : ℕ → ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))
    {J : Type} [Fintype J] {F : (J ⊕ Labels Γ ι I → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F)
    (a : ∀ n, Sample n → J → ℝ) :
    Tendsto (fun n => ∫ A, |∫ ω, F (Sum.elim (a n A) (filledCounts d z w κ n A ω)) ∂splitsFrom d (ENNReal.ofReal (time n)) (h n) n-
      ∫ g, F (Sum.elim (a n A) (splitCounts d v m w κ (modelRows h n) n A g)) ∂branchNoise v ι (m n)| ∂tiltedLaw d time n)
      atTop (𝓝 0) := by
  classical
  have mf (n) (A : Sample n) : Measurable (filledCounts (ι := ι) d z w κ n A) := .of_discrete
  have mm (n) (A : Sample n) := measurable_splitCounts (v := v) (m := m) d w κ (modelRows h n) A
  let μ (n) (A : Sample n) := (splitsFrom d (ENNReal.ofReal (time n)) (h n) n).map (filledCounts d z w κ n A)
  let ν (n) (A : Sample n) := (branchNoise v ι (m n)).map (splitCounts d v m w κ (modelRows h n) n A)
  have : ∀ n A, IsProbabilityMeasure (μ n A) := fun n A =>
    (Measure.isProbabilityMeasure_map_iff (mf n A).aemeasurable).2 inferInstance
  have : ∀ n A, IsProbabilityMeasure (ν n A) := fun n A =>
    (Measure.isProbabilityMeasure_map_iff (mm n A).aemeasurable).2 inferInstance
  have eμ (n) (A : Sample n) {f : (Labels Γ ι I → ℝ) → ℝ} (hf : Continuous f) :=
    integral_map (μ := splitsFrom d (ENNReal.ofReal (time n)) (h n) n) (mf n A).aemeasurable hf.aestronglyMeasurable
  have eν (n) (A : Sample n) {f : (Labels Γ ι I → ℝ) → ℝ} (hf : Continuous f) :=
    integral_map (μ := branchNoise v ι (m n)) (mm n A).aemeasurable hf.aestronglyMeasurable
  have elim (b : J → ℝ) : Continuous fun x : Labels Γ ι I → ℝ => (Sum.elim b x : J ⊕ Labels Γ ι I → ℝ) :=
    continuous_pi (Sum.rec (fun _ => continuous_const) fun i => continuous_apply i)
  refine (weighted_means (tiltedLaw d time) μ ν (fun F hF hs => dense_means _ μ ν (fun G hG => ?_) hF hs) hF hs a).congr
    fun n => integral_congr_ae (.of_forall fun A => ?_)
  · -- products of tests
    let Φ (x : Labels Γ ι I → ℝ) : ℝ := ∏ r, G r fun q => x (r, q)
    have cG : Continuous Φ := continuous_finsetProd _ fun r _ => (hG r).1.continuous.comp (by fun_prop)
    have sG := prodTest_smooth hG
    have one := replace_splits_tendsto hd dir (by norm_num : (0:ℝ) < 1/16) le_rfl w hκ (F := Φ) sG.1.continuous sG.2 H le
    have total := one.add (split_products hd dir size w hκ hG H)
    rw [add_zero] at total
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) total
    rw [← integral_add .of_finite .of_finite]
    refine integral_mono .of_finite .of_finite fun A => ?_
    have a := eμ n A cG
    have b := eν n A cG
    exact (congrArg abs (congrArg₂ (· - ·) a b)).trans_le (abs_sub_le _ _ _)
  · exact congrArg abs (congrArg₂ (· - ·) (eμ n A (hF.comp (elim (a n A)))) (eν n A (hF.comp (elim (a n A)))))

/-! ### The numbers of the completions -/

/-- Tightness of a function of a marginal. -/
lemma bounded_marginal {Ω O : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (O n)] {P : ∀ n, Measure (Ω n)}
    {R : ∀ n, Measure (O n)} {a : ∀ n, Ω n → O n} (ha : ∀ᶠ n in atTop, MeasurePreserving (a n) (P n) (R n)) {X : ∀ n, O n → ℝ}
    (mX : ∀ n, Measurable (X n)) : BoundedInLaw P (fun n ω => X n (a n ω)) ↔ BoundedInLaw R X := by
  refine forall₂_congr fun ε _ => exists_congr fun C => eventually_congr (ha.mono fun n hn => ?_)
  have ms : MeasurableSet {x | C < |X n x|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp (mX n))
  exact Iff.of_eq (congrArg (· ≤ ε) (hn.measureReal_preimage ms.nullMeasurableSet))

/-- The numbers of the graph itself are tight. -/
lemma graph_numbers_tight (hd : 1 < (d:ℝ)) (l : ℕ) (j : Fin 2 ⊕ Fin l) : BoundedInLaw (graphLaw d) fun n A =>
    Sum.elim (scores d n A) (fun i : Fin l => pathCoord d n A i) j := by
  let P n := Walks.PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)
  have root : BoundedInLaw P fun n x => rootScores d l n x.2 j :=
    (bounded_marginal (P := P) (R := tiltedLaw d time) (a := fun _ => Prod.snd) (X := fun n A => rootScores d l n A j)
      (.of_forall fun n => ⟨measurable_snd, PathCoupling.snd_map _ _⟩) (fun _ => .of_discrete)).2
      (bounded_of_law (root_limit hd l) j)
  refine (bounded_marginal (P := P) (a := fun _ => Prod.fst) (.of_forall fun n => ⟨measurable_fst, PathCoupling.fst_map _ _⟩)
    fun _ => .of_discrete).1 fun ε hε => ?_
  obtain ⟨C, hC⟩ := root (ε/2) (half_pos hε)
  have near := eventually_inProbability.1 (Metric.tendsto_nhds.1 (root_scores hd l j) 1 one_pos)
  refine ⟨C+1, ?_⟩
  filter_upwards [hC, near.eventually_le_const (half_pos hε)] with n a b
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans ((add_le_add a b).trans_eq (add_halves ε)))
  by_contra out
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, dist_zero_right, Real.norm_eq_abs] at out hx
  have := abs_sub_abs_le_abs_sub (Sum.elim (scores d n x.1) (fun i : Fin l => pathCoord d n x.1 i) j) (rootScores d l n x.2 j)
  linarith [out.1, out.2]

/-- The means of a smooth test of the numbers and the counts agree. -/
private lemma graph_tests (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) {h : ℕ → ι → ι → ℝ≥0∞}
    (H : ∀ n, SplitTimes (h n)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n)) (l : ℕ) {A : Type} [Fintype A] (w : A → ℂ)
    (κ : A → ℝ) (hκ : ∀ q, 0 < κ q) (F : ((ι × (Fin 2 ⊕ Fin l)) ⊕ Labels Γ ι A → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : HasCompactSupport F) : Tendsto (fun n =>
      ∫ ω, F (Sum.elim (splitScores d l n ω) (counts w κ (splitGraphs d z) graphSlope n ω)) ∂splitsLaw d (h n) n-
      ∫ ω, F (Sum.elim (repeated d ι l n ω.1) (counts w κ (splitModels d v m (modelRows h)) (splitSlope v m) n ω))
        ∂modelSplits d v ι (m n) n) atTop (𝓝 0) := by
  classical
  have large := tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)
  have inM := splitModels_input hd dir size (modelRows_unit H)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hF.continuous
  let R (n : ℕ) := (tiltedLaw d time n).prod (splitsFrom d (ENNReal.ofReal (time n)) (h n) n)
  -- the numbers are replaced by those of the retained graph
  let X (n : ℕ) (ω : Sample n × (Finset ι → Sample n)) (j : ι × (Fin 2 ⊕ Fin l)) : ℝ :=
    Sum.elim (scores d n (fill ω.1 (splitCopy j.1 ω.2))) (fun i : Fin l => pathCoord d n (fill ω.1 (splitCopy j.1 ω.2)) i) j.2
  obtain ⟨L, hL⟩ := hF.lipschitzWith_of_hasCompactSupport hs (by simp)
  let F' : (ℝ × ℝ) × (((ι × (Fin 2 ⊕ Fin l)) ⊕ Labels Γ ι A) → ℝ) →ᵇ ℝ :=
    .ofNormedAddCommGroup (fun x => F x.2) (hF.continuous.comp continuous_snd) B fun x => hB x.2
  have aux := EdgeCompare.perturb_mean (P := R) (X := fun n ω => Sum.elim (X n ω) (filledCounts d z w κ n ω.1 ω.2))
    (Y := fun n ω => Sum.elim (repeated d ι l n ω.1) (filledCounts d z w κ n ω.1 ω.2)) (Z := fun _ _ => 0) (fun _ => .of_discrete)
    (fun _ => .of_discrete) (fun _ => .of_discrete) (fun j => by
      rcases j with j | q
      · refine Metric.tendsto_nhds.2 fun ε hε => eventually_inProbability.2 ?_
        refine (eventually_inProbability.1 (Metric.tendsto_nhds.1 (root_scores hd l j.2) ε hε)).congr' ?_
        filter_upwards [large] with n hn
        have J := splits_root_joint hn (H n) (le n) j.1
        rw [keep_ofReal _ (time_pos n).le] at J
        exact (J.measureReal_preimage (s := {x | ¬dist (Sum.elim (scores d n x.1) (fun i : Fin l => pathCoord d n x.1 i) j.2-
          rootScores d l n x.2 j.2) 0 < ε}) MeasurableSet.of_discrete.nullMeasurableSet).symm
      · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm) F' (L := L)
    (by simpa using! hL.comp LipschitzWith.prod_snd)
  have main := splits_model hd dir size w hκ H le hF.continuous hs (repeated d ι l)
  have key := aux.add (squeeze_zero_norm (f := fun n =>
    ∫ A, ∫ ω, F (Sum.elim (repeated d ι l n A) (filledCounts d z w κ n A ω)) ∂splitsFrom d (ENNReal.ofReal (time n)) (h n) n
        ∂tiltedLaw d time n-
      ∫ A, ∫ g, F (Sum.elim (repeated d ι l n A) (splitCounts d v m w κ (modelRows h n) n A g)) ∂branchNoise v ι (m n)
        ∂tiltedLaw d time n)
    (fun n => ?_) main)
  · rw [add_zero] at key
    refine key.congr' ?_
    filter_upwards [large] with n hn
    -- the completions
    have left : ∫ ω, F (Sum.elim (splitScores d l n ω) (counts w κ (splitGraphs d z) graphSlope n ω)) ∂splitsLaw d (h n) n =
        ∫ ω, F' (0, Sum.elim (X n ω) (filledCounts d z w κ n ω.1 ω.2)) ∂R n := by
      have e (ω : Finset ι → Sample n) (q : Labels Γ ι A) : counts w κ (splitGraphs d z) graphSlope n ω q =
          cnt d z w κ n (splitCopy q.1.2 ω) (q.1.1, q.2) :=
        congrArg (Resolvent.reg (κ q.2)) (graph_pencil d (fun _ : Unit => z n q.1.1) n () (splitCopy q.1.2 ω) (w q.2))
      have r := splits_root_mean hn (H n) (le n) fun Y : ι → Sample n =>
        F (Sum.elim (fun j => Sum.elim (scores d n (Y j.1)) (fun i : Fin l => pathCoord d n (Y j.1) i) j.2)
          fun q => cnt d z w κ n (Y q.1.2) (q.1.1, q.2))
      rw [keep_ofReal _ (time_pos n).le] at r
      simp only [funext (e _)]
      refine r.trans (Eq.trans ?_ (integral_prod _ .of_finite).symm)
      rfl
    have tree : ∫ ω, F' (0, Sum.elim (repeated d ι l n ω.1) (filledCounts d z w κ n ω.1 ω.2)) ∂R n =
        ∫ A, ∫ ω, F (Sum.elim (repeated d ι l n A) (filledCounts d z w κ n A ω)) ∂splitsFrom d (ENNReal.ofReal (time n)) (h n) n
          ∂tiltedLaw d time n := integral_prod _ .of_finite
    -- the model
    have right : ∫ ω, F (Sum.elim (repeated d ι l n ω.1) (counts w κ (splitModels d v m (modelRows h)) (splitSlope v m) n ω))
          ∂modelSplits d v ι (m n) n =
        ∫ A, ∫ g, F (Sum.elim (repeated d ι l n A) (splitCounts d v m w κ (modelRows h n) n A g)) ∂branchNoise v ι (m n)
          ∂tiltedLaw d time n := by
      have meas : Measurable fun ω : Sample n × ∀ r, Finset ι → space (symmetry (v r)) (m n) =>
          (Sum.elim (repeated d ι l n ω.1) (counts w κ (splitModels d v m (modelRows h)) (splitSlope v m) n ω) :
            (ι × (Fin 2 ⊕ Fin l)) ⊕ Labels Γ ι A → ℝ) :=
        .of_eval (Sum.rec (fun j => (Measurable.of_discrete (f := fun A : Sample n => repeated d ι l n A j)).comp measurable_fst)
          fun q => (measurable_pi_apply q).comp (inM.measurable_counts w κ n))
      exact integral_prod _ (.of_bound (hF.continuous.measurable.comp meas).aestronglyMeasurable B (.of_forall fun _ => hB _))
    refine Eq.trans ?_ (congrArg₂ (· - ·) left right).symm
    rw [tree, sub_add_sub_cancel]
  · rw [← integral_sub .of_finite .of_finite]
    exact norm_integral_le_integral_norm _

/-- **The completions and the model have the same counts**, jointly with the Perron roots, the numbers of edges and the first
path sums, for all split times h_ij ≤ n^(1/16). -/
theorem split_graph (hd : 1 < (d:ℝ)) (dir : Directions v z) (size : Sized d m) (ι : Type) [Fintype ι] :
    SplitGraph d v z ι m := by
  classical
  intro l h H le
  have large := tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)
  obtain ⟨W, inG⟩ := splitGraphs_input hd dir H
  have inM := splitModels_input hd dir size (modelRows_unit H)
  have tX (j : ι × (Fin 2 ⊕ Fin l)) : BoundedInLaw (fun n => splitsLaw d (h n) n) fun n ω => splitScores d l n ω j := by
    exact (bounded_marginal (large.mono fun n hn => splitCopy_law hn (H n) j.1)
      (X := fun n B => Sum.elim (scores d n B) (fun i : Fin l => pathCoord d n B i) j.2) fun _ => .of_discrete).2
      (graph_numbers_tight hd l j.2)
  have tQ (i : Γ × ι) (w : ℂ) (κ : ℝ) (hκ : 0 < κ) : BoundedInLaw (fun n => splitsLaw d (h n) n) fun n ω =>
      Resolvent.reg κ (pencil (splitGraphs d z n i ω) (graphSlope n i) w) := fun ε hε => by
    obtain ⟨C, hC⟩ := inG.tight_count i w hκ ε hε
    exact ⟨C, (hC.and (completionsLaw_eq (d := d) h)).mono fun n hn => by simpa only [hn.2] using hn.1⟩
  have key : EdgeFamily.Agreement (fun n => splitsLaw d (h n) n) (fun n => modelSplits d v ι (m n) n) (splitGraphs d z)
      (splitModels d v m (modelRows h)) graphSlope (splitSlope v m) (splitScores d l) fun n ω => repeated d ι l n ω.1 :=
    fun {_} _ => agreement_of_smooth (fun _ => .of_discrete)
      (fun n => (Measurable.of_discrete (f := repeated d ι l n)).comp measurable_fst) inG.measurable_pencil
      inM.measurable_pencil tX (bounded_of_law (repeated_model hd v m l)) tQ (fun i w κ hκ => inM.tight_count i w hκ)
      fun w κ hκ F hF hs => graph_tests hd dir size H le l w κ hκ F hF hs
  exact fun {_} _ => key

end SparseEdge.Prediction
