module

public import SparseEdgeSolution.NoiseSensitivity.Counts

@[expose] public section


/-! # The limit of the smoothed counts

The limiting law is the mean over `P` of the limiting law of the statistics in the library (`countLaw`). For the Ginibre
matrices, the copies with one common part and the copies of the library have the same correlations, so they have the same
law (`copies_law`). For the graph, the unit circle uses the joint limit with the path sums, and the effective circle the
limit of the windows for all `h`. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Bulk.EdgeMixed (space distLaw)
open SparseEdge.Prediction (copiesLaw scaled correlation sharedLaw Shared copy commonSplits commonSplits_tree
  commonSplits_tendsto splitCoef mixed rowCorr partsLaw branchNoise splitLimit splitRead Splits coupled experimentCopies)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {C : Circle}

/-! ### Copies of Ginibre matrices -/

lemma mat_measurable {N : Noise} {m : ℕ} : Measurable fun x : space N m => N.mat x :=
  .of_eval_matrix _ fun i j => by simp only [Noise.mat, Matrix.of_apply]; fun_prop

open Classical in
/-- The coefficients of the copies with one common part. -/
def oneCoef {k : ℕ} (ρ : ℝ) (i : Fin k) (o : Option (Fin k)) : ℝ := o.elim √ρ fun j => if i = j then √(1 - ρ) else 0

lemma copy_mixed {k m : ℕ} {N : Noise} (ρ : ℝ) (i : Fin k) (g : Option (Fin k) → space N m) :
    copy ρ i g = mixed (oneCoef ρ) i g := by
  simp [copy, mixed, oneCoef, Fintype.sum_option, ite_smul]

lemma one_corr {k m : ℕ} (hm : 0 < m) {t : ℝ≥0∞} {ρ : unitInterval} (hρ : correlation m t = ρ) :
    rowCorr (oneCoef (k := k) ρ) = rowCorr (splitCoef (correlation m) (commonSplits t)) := by
  classical
  funext i j
  rw [Prediction.rowCorr_correlation (commonSplits_tree t)]
  have a := Real.mul_self_sqrt ρ.2.1
  have b := Real.mul_self_sqrt (sub_nonneg.2 ρ.2.2)
  have m0 : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'
  by_cases e : i = j
  · subst e
    simp [rowCorr, oneCoef, Fintype.sum_option, commonSplits, a, b, correlation, m0]
  · have e' : ∀ x, ¬ (i = x ∧ j = x) := fun x h => e (h.1.trans h.2.symm)
    rw [Prediction.commonSplits_ne t e, hρ, rowCorr, Fintype.sum_option]
    simp only [oneCoef, Option.elim]
    rw [a, Finset.sum_eq_zero, add_zero]
    intro x _
    by_cases h1 : i = x
    · rw [ite_eq_right fun h2 => e' x ⟨h1, h2⟩, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The copies of the statement and those of the library have the same law. -/
lemma copies_law (K : Field) {k m : ℕ} (hm : 0 < m) {t : ℝ≥0∞} {ρ : unitInterval} (hρ : correlation m t = ρ) :
    (gaussians (Fin k) m).map (fun g i => ginibre K ρ g i) = (partsLaw K.noise (Finset (Fin k)) m).map
      fun g i => K.noise.mat (-mixed (splitCoef (correlation m) (commonSplits t)) i g) := by
  let M (x : Fin k → space K.noise m) (i : Fin k) : Matrix (Fin m) (Fin m) ℂ := K.noise.mat (-x i)
  have mM : Measurable M := .of_eval fun i => mat_measurable.comp (measurable_pi_apply i).neg
  have mx {I : Type} [Fintype I] (a : Fin k → I → ℝ) : Measurable fun (g : I → space K.noise m) i => mixed a i g :=
    .of_eval (Prediction.mixed_measurable a)
  have e := congrArg (Measure.map M) (Prediction.mixed_law (N := K.noise) (m := m) (one_corr (k := k) hm hρ))
  rw [Measure.map_map mM (mx _), Measure.map_map mM (mx _)] at e
  refine Eq.trans ?_ e
  have tp : (gaussians (Fin k) m).map (turn K (Fin k)) = partsLaw K.noise (Option (Fin k)) m :=
    (turn_preserving K (Fin k) m).map_eq
  rw [← tp, Measure.map_map (mM.comp (mx _)) (turn_preserving K (Fin k) m).measurable]
  congr 1
  funext g i
  simp only [Function.comp_apply, M]
  rw [← copy_mixed, ginibre_turn]

lemma ginibre_measurable (K : Field) {k m : ℕ} (ρ : unitInterval) :
    Measurable fun (g : Gaussians (Fin k) m) i => ginibre K ρ g i := by
  have : (fun (g : Gaussians (Fin k) m) i => ginibre K ρ g i) =
      fun g i => K.noise.mat (-copy (ρ : ℝ) i (turn K (Fin k) g)) := by
    funext g i; rw [ginibre_turn]
  rw [this]
  exact .of_eval fun i => mat_measurable.comp
    ((Prediction.measurable_copy _ i).comp (turn_preserving K (Fin k) m).measurable).neg

/-- The same for all directions. -/
lemma directions_law (v : Γ → ℂ) {k m : ℕ} (hm : 0 < m) {t : ℝ≥0∞} {ρ : unitInterval} (hρ : correlation m t = ρ) :
    (Measure.pi fun _ : Γ => gaussians (Fin k) m).map (fun g s i => ginibre (fieldAt (v s)) ρ (g s) i) =
      (branchNoise v (Fin k) m).map
        fun g s i => (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits t)) i (g s)) := by
  have mx (N : Noise) : Measurable fun (g : Finset (Fin k) → space N m) i =>
      N.mat (-mixed (splitCoef (correlation m) (commonSplits t)) i g) :=
    .of_eval fun i => mat_measurable.comp (Prediction.mixed_measurable _ i).neg
  have one (s : Γ) : (gaussians (Fin k) m).map (fun g i => ginibre (fieldAt (v s)) ρ g i) =
      (partsLaw (Closing.symmetry (v s)) (Finset (Fin k)) m).map
        fun g i => (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits t)) i g) := by
    rw [symmetry_eq]; exact copies_law _ hm hρ
  have p1 (s : Γ) : IsProbabilityMeasure ((gaussians (Fin k) m).map fun g i => ginibre (fieldAt (v s)) ρ g i) :=
    (Measure.isProbabilityMeasure_map_iff (ginibre_measurable _ ρ).aemeasurable).2 inferInstance
  have p2 (s : Γ) : IsProbabilityMeasure ((partsLaw (Closing.symmetry (v s)) (Finset (Fin k)) m).map
      fun g i => (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits t)) i g)) := one s ▸ p1 s
  rw [Measure.pi_map_pi (f := fun s g i => ginibre (fieldAt (v s)) ρ g i) fun s => (ginibre_measurable _ ρ).aemeasurable,
    Measure.pi_map_pi (f := fun s g i => (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits t)) i g))
      fun s => (mx _).aemeasurable]
  exact congrArg Measure.pi (funext one)

/-! ### The limiting law -/

section law
variable {k : ℕ} {J : Type} [Fintype J]
  (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v (fun n s => z s n) disks_exist.some)
  (hd : 1 < (d : ℝ)) (C) (s : J → Γ) (w : J → ℂ) (κ : J → ℝ) (hκ : ∀ j, 0 < κ j)

/-- The statistics for all copies. -/
abbrev allCounts (d : ℝ≥0) (C : Circle) (w : J → ℂ) (κ : J → ℝ) (hκ : ∀ j, 0 < κ j) (hd : 1 < (d : ℝ)) (q : Fin k × J) :
    Prediction.Statistic := countStatistic d C (w q.2) (κ q.2) (hκ q.2) hd

omit [Fintype Γ] [Fintype J] in
lemma count_fits (q : Fin k × J) : (allCounts d C w κ hκ hd q).Fits (v (s q.2)) := by
  cases C <;> trivial

/-- The arrangement by copies. -/
def byCopies (y : Fin k × J → ℝ) (i : Fin k) (j : J) : ℝ := y (i, j)

omit [Fintype J] in
lemma byCopies_continuous : Continuous (byCopies (k := k) (J := J)) := by unfold byCopies; fun_prop

/-- The limiting law of the counts of the copies. -/
def countLaw (h : ℝ≥0∞) : ProbabilityMeasure (Fin k → J → ℝ) :=
  ⟨(Prediction.commonExperiment S (Prod.fst : Fin k × J → Fin k) (count_fits (v := v) C hd s w κ hκ) (scaled d h)).map
    fun x => byCopies x.2, (Measure.isProbabilityMeasure_map_iff
      (byCopies_continuous.measurable.comp measurable_snd).aemeasurable).2 inferInstance⟩

lemma countLaw_integral (h : ℝ≥0∞) (F : (Fin k → J → ℝ) →ᵇ ℝ) :
    ∫ y, F y ∂(countLaw (k := k) C S hd s w κ hκ h : Measure (Fin k → J → ℝ)) =
      ∫ x, ∫ y, F (byCopies y) ∂(splitLimit d v (fun q => s q.2) (allCounts d C w κ hκ hd) (Prod.fst : Fin k × J → Fin k)
        (commonSplits (scaled d h)) x.1 : Measure (Fin k × J → ℝ)) ∂Limit.pairLaw d := by
  have m : Measurable fun x : Score × (Fin k × J → ℝ) => byCopies x.2 := byCopies_continuous.measurable.comp measurable_snd
  rw [countLaw]
  refine (integral_map m.aemeasurable F.continuous.measurable.aestronglyMeasurable).trans ?_
  exact Measure.integral_compProd (.of_bound (F.continuous.measurable.comp m).aestronglyMeasurable ‖F‖
    (.of_forall fun x => F.norm_coe_le_norm _))

/-! ### The Ginibre matrices -/

/-- The counts of given matrices, as a function of them and of the value `p` of `P`. -/
def countsOf (d : ℝ≥0) (v : Γ → ℂ) (C : Circle) (s : J → Γ) (w : J → ℂ) (κ : J → ℝ) (m : ℕ)
    (x : ℝ × (Γ → Fin k → Matrix (Fin m) (Fin m) ℂ)) (i : Fin k) (j : J) : ℝ :=
  smoothedCount ((√m : ℂ)⁻¹ • x.2 (s j) i) (modelRadius d C x.1 m + conj (v (s j)) * w j / √m) (m ^ (3 / 4 : ℝ)) (κ j)

omit [Fintype Γ] [Fintype J] in
include hκ in
lemma countsOf_measurable (m : ℕ) : Measurable (countsOf (k := k) d v C s w κ m) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  simp only [countsOf, smoothedCount_reg _ _ _ (hκ j)]
  refine measurable_reg fun a b => ?_
  have e : Measurable fun x : ℝ × (Γ → Fin k → Matrix (Fin m) (Fin m) ℂ) => x.2 (s j) i a b :=
    ((measurable_pi_apply i).comp ((measurable_pi_apply (s j)).comp measurable_snd)).eval_matrix
  have r : Measurable fun x : ℝ × (Γ → Fin k → Matrix (Fin m) (Fin m) ℂ) => modelRadius d C x.1 m := by
    unfold modelRadius
    cases C <;> fun_prop
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  fun_prop

variable {s w κ}

omit [Fintype Γ] [Fintype J] in
/-- The counts of the library matrices are the statistics of the library. -/
lemma countsOf_read (hw : C = .effective → w = 0) {m : ℕ} (hm : 0 < m) (τ : ℝ≥0∞) (p : ℝ)
    (g : ∀ s, Finset (Fin k) → space (Closing.symmetry (v s)) m) :
    countsOf d v C s w κ m (p, fun s i =>
        (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits τ)) i (g s))) =
      byCopies (splitRead d v (fun q => s q.2) (allCounts d C w κ hκ hd) (Prod.fst : Fin k × J → Fin k) (commonSplits τ) p m g) :=
  funext fun _ => funext fun j => count_model hd hm C (fun e => congrFun (hw e) j) (hκ j) (v (s j)) p _

include S in
lemma count_ginibre (hw : C = .effective → w = 0) {ρ : ℕ → unitInterval} (hρ : Critical ρ (scaled d h))
    (F : (Fin k → J → ℝ) →ᵇ ℝ) : Tendsto (fun m : ℕ => ∫ p, ∫ g, F (countsOf d v C s w κ m
        (p, fun s i => ginibre (fieldAt (v s)) (ρ m) (g s) i)) ∂(Measure.pi fun _ : Γ => gaussians (Fin k) m)
          ∂gaussianReal 0 (1 / (d - 1))) atTop
      (𝓝 (∫ y, F y ∂(countLaw (k := k) C S hd s w κ hκ h : Measure (Fin k → J → ℝ)))) := by
  obtain ⟨t, ht, ct⟩ := exists_time hρ
  have left : gaussianReal 0 (1 / (d - 1)) = (Limit.pairLaw (d : ℝ)).map Prod.fst := by
    rw [Limit.pairLaw, MicroLaw.Closing.gaussPair_fst hd]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by have := sub_pos.2 hd; positivity)]
    push_cast [NNReal.coe_sub (show 1 ≤ d by exact_mod_cast hd.le)]
    rfl
  have mG (m : ℕ) : Measurable fun x : ℝ × (Γ → Gaussians (Fin k) m) =>
      F (countsOf d v C s w κ m (x.1, fun s i => ginibre (fieldAt (v s)) (ρ m) (x.2 s) i)) :=
    F.continuous.measurable.comp ((countsOf_measurable C s w κ hκ m).comp (measurable_fst.prodMk
      (.of_eval fun s => (ginibre_measurable _ (ρ m)).comp ((measurable_pi_apply s).comp measurable_snd))))
  have mI (m : ℕ) : StronglyMeasurable fun p : ℝ => ∫ g, F (countsOf d v C s w κ m
      (p, fun s i => ginibre (fieldAt (v s)) (ρ m) (g s) i)) ∂(Measure.pi fun _ : Γ => gaussians (Fin k) m) :=
    (mG m).stronglyMeasurable.integral_prod_right'
  rw [countLaw_integral, left]
  simp only [fun m => integral_map (μ := Limit.pairLaw (d : ℝ)) measurable_fst.aemeasurable (mI m).aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun m => ((mI m).comp_measurable measurable_fst).aestronglyMeasurable) (integrable_const _)
    (fun m => .of_forall fun x => (norm_integral_le_of_norm_le_const (.of_forall fun g => F.norm_coe_le_norm _)).trans_eq
      (by simp)) (.of_forall fun x => ?_)
  have T := ((S (Fin k)).ginibre (fun q : Fin k × J => s q.2) (allCounts d C w κ hκ hd) Prod.fst
    (count_fits (v := v) C hd s w κ hκ) id (fun m => commonSplits (t m)) (commonSplits (scaled d h)) (fun _ => x.1) x.1
    tendsto_id (fun m => commonSplits_tree _) (commonSplits_tendsto ht) tendsto_const_nhds).1
  have c : Continuous fun y : Fin k × J → ℝ => F (byCopies y) := F.continuous.comp byCopies_continuous
  refine (Prediction.law_mean T c.measurable (fun y => F.norm_coe_le_norm _) (.of_forall fun y => c.continuousAt)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mF : Measurable fun M : Γ → Fin k → Matrix (Fin m) (Fin m) ℂ => F (countsOf d v C s w κ m (x.1, M)) :=
    F.continuous.measurable.comp ((countsOf_measurable C s w κ hκ m).comp measurable_prodMk_left)
  have m1 : Measurable fun (g : Γ → Gaussians (Fin k) m) s i => ginibre (fieldAt (v s)) (ρ m) (g s) i :=
    .of_eval fun s => (ginibre_measurable _ (ρ m)).comp (measurable_pi_apply s)
  have m2 : Measurable fun (g : ∀ s, Finset (Fin k) → space (Closing.symmetry (v s)) m) s i =>
      (Closing.symmetry (v s)).mat (-mixed (splitCoef (correlation m) (commonSplits (t m))) i (g s)) :=
    .of_eval fun s => .of_eval fun i => mat_measurable.comp
      ((Prediction.mixed_measurable _ i).comp (measurable_pi_apply s)).neg
  have e := congrArg (fun μ => ∫ M, F (countsOf d v C s w κ m (x.1, M)) ∂μ) (directions_law v (k := k) hm (ct m hm))
  beta_reduce at e
  rw [integral_map m1.aemeasurable mF.aestronglyMeasurable, integral_map m2.aemeasurable mF.aestronglyMeasurable] at e
  refine Eq.trans ?_ e.symm
  exact integral_congr_ae (.of_forall fun g => congrArg F (countsOf_read C hd hκ hw hm (t m) x.1 g).symm)

/-! ### The graph -/

/-- The counts of all completions. -/
def graphCounts (d : ℝ≥0) (z : Γ → ℕ → ℂ) (C : Circle) (s : J → Γ) (w : J → ℂ) (κ : J → ℝ) {n : ℕ} (G : Fin k → Graph n)
    (i : Fin k) (j : J) : ℝ :=
  smoothedCount ((√d : ℂ)⁻¹ • (adjacency (G i)).map ((↑) : ℝ → ℂ))
    (radius d C (G i) * z (s j) n + √((d : ℝ) / (d - 1) / n) * w j)
    (((d : ℝ) / (d - 1)) ^ (-(1 / 4) : ℝ) * n ^ (3 / 4 : ℝ)) (κ j)

omit [Fintype Γ] [Fintype J] in
lemma graphCounts_read (hw : C = .effective → w = 0) {n : ℕ} (hn : 0 < n) (G : Fin k → Graph n) :
    graphCounts d z C s w κ G = byCopies fun q : Fin k × J =>
      (allCounts d C w κ hκ hd q).graph d (fun n s => z s n) (s q.2) n (G q.1) :=
  funext fun i => funext fun j => count_graph hd hn C (fun e => congrFun (hw e) j) (hκ j) (s j) (G i)

include S in
lemma count_unit (hr : Critical r h) {θ : ℝ} (hθ : θ < 1 / 16)
    (early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ) (F : (Fin k → J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, F (graphCounts d z .unit s w κ fun i => union ω.1 (ω.2 i)) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ y, F y ∂(countLaw (k := k) .unit S hd s w κ hκ h : Measure (Fin k → J → ℝ)))) := by
  have hd' : 1 < d := by exact_mod_cast hd
  obtain ⟨H, hH, tH, eH⟩ := exists_early hr hθ early d
  have T := Prediction.common_limit S (Prod.fst : Fin k × J → Fin k) (count_fits (v := v) .unit hd s w κ hκ) hd hH tH
  have c : Continuous fun y : (Fin k → ℝ) × (Fin k × J → ℝ) => F (byCopies y.2) :=
    F.continuous.comp (byCopies_continuous.comp continuous_snd)
  have res := Prediction.law_mean T c.measurable (fun y => F.norm_coe_le_norm _) (.of_forall fun y => c.continuousAt)
  have right : ∫ y, F y ∂(countLaw (k := k) .unit S hd s w κ hκ h : Measure (Fin k → J → ℝ)) = _ :=
    integral_map (byCopies_continuous.measurable.comp measurable_snd).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  rw [right]
  refine res.congr' ?_
  filter_upwards [eH, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d : ℝ), eventually_gt_atTop 0] with n a b n0
  rw [a, copies_eq hd' (r n) k b]
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg F (graphCounts_read .unit hd hκ nofun n0 fun i => union ω.1 (ω.2 i)).symm)

include S in
lemma count_effective (hz : Directions v z) (hw : w = 0) (hr : Critical r h) (F : (Fin k → J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, F (graphCounts d z .effective s w κ fun i => union ω.1 (ω.2 i)) ∂completionLaw d (r n) k n)
      atTop (𝓝 (∫ y, F y ∂(countLaw (k := k) .effective S hd s w κ hκ h : Measure (Fin k → J → ℝ)))) := by
  have hd' : 1 < d := by exact_mod_cast hd
  have N : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hH := when_tendsto (p := fun n : ℕ => (d : ℝ) / n) hr (.of_forall fun n => by positivity)
    (tendsto_const_nhds.div_atTop N)
  let q (j : Fin k × J) : View := .trace (κ j.2) (hκ j.2)
  have ok (j : Fin k × J) : ViewFits (v (s j.2)) (q j) := trivial
  have own (j : Fin k × J) : Prediction.OwnView (q j) := trivial
  have T := (Prediction.critical_completions hd (dirs hz) disks_exist.some (Fin k)).completions
    (fun j : Fin k × J => s j.2) q Prod.fst ok own _ h hH
  have c : Continuous fun y : Fin k × J → ℝ => F (byCopies y) := F.continuous.comp byCopies_continuous
  have res := Prediction.law_mean T c.measurable (fun y => F.norm_coe_le_norm _) (.of_forall fun y => c.continuousAt)
  have right : ∫ y, F y ∂(countLaw (k := k) .effective S hd s w κ hκ h : Measure (Fin k → J → ℝ)) =
      ∫ x, F (byCopies fun j => (q j).read d 0 (x.2 (s j.2) j.1))
        ∂experimentCopies (ι := Fin k) (d : ℝ) v disks_exist.some (scaled d h) := by
    have tr := commonSplits_tree (ι := Fin k) (scaled d h)
    have e (p : ℝ) : splitLimit d v (fun j : Fin k × J => s j.2) (allCounts d .effective w κ hκ hd) Prod.fst
        (commonSplits (scaled d h)) p = splitLimit d v (fun j => s j.2) (fun j => .view (q j)) Prod.fst
          (commonSplits (scaled d h)) 0 :=
      Prediction.splitLimit_own (S (Fin k)) (fun j : Fin k × J => s j.2) q Prod.fst ok own tr p 0
    have co := (S (Fin k)).common (commonSplits (scaled d h)) (scaled d h) tr.self (fun _ _ => Prediction.commonSplits_ne _)
      (fun j : Fin k × J => s j.2) q Prod.fst ok 0
    have m : Measurable fun (x : Γ → Fin k → Stored) (j : Fin k × J) => (q j).read d 0 (x (s j.2) j.1) :=
      .of_eval fun j => ((q j).continuous d 0).measurable.comp
        ((measurable_pi_apply j.1).comp (measurable_pi_apply (s j.2)))
    rw [countLaw_integral]
    simp only [e]
    rw [integral_const, probReal_univ, one_smul, co, integral_map m.aemeasurable c.measurable.aestronglyMeasurable,
      integral_fun_snd (f := fun y : Γ → Fin k → Stored => F (byCopies fun j => (q j).read d 0 (y (s j.2) j.1))),
      probReal_univ, one_smul]
  rw [right]
  refine res.congr' ?_
  filter_upwards [N.eventually_gt_atTop (d : ℝ), eventually_gt_atTop 0] with n b n0
  rw [copies_eq hd' (r n) k b]
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg F (graphCounts_read .effective hd hκ (fun _ => hw) n0 fun i => union ω.1 (ω.2 i)).symm)

end law

theorem singular_values_limit (C : Circle) (hd : 1 < d) (hz : Directions v z) (hr : Critical r h)
    (early : C = .unit → ∃ θ < (1 / 16 : ℝ), ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ)
    (k : ℕ) {J : Type} [Fintype J] (s : J → Γ) (w : J → ℂ) (hw : C = .effective → w = 0)
    (κ : J → ℝ) (hκ : ∀ j, 0 < κ j) :
    let c : ℝ := d / (d - 1)
    ∃ μ : ProbabilityMeasure (Fin k → J → ℝ),
      (∀ ρ : ℕ → unitInterval, Critical ρ (h / ENNReal.ofReal √c) → ∀ F : (Fin k → J → ℝ) →ᵇ ℝ,
        Tendsto (fun m : ℕ => ∫ p, ∫ g, F (fun i j => smoothedCount
            ((√m : ℂ)⁻¹ • ginibre (fieldAt (v (s j))) (ρ m) (g (s j)) i)
            ((match C with | .effective => 1 | .unit => 1 - p / (2 * √c * √m)) + conj (v (s j)) * w j / √m)
            (m ^ (3 / 4 : ℝ)) (κ j))
          ∂(Measure.pi fun _ : Γ => gaussians (Fin k) m) ∂gaussianReal 0 (1 / (d - 1))) atTop
          (𝓝 (∫ y, F y ∂(μ : Measure (Fin k → J → ℝ))))) ∧
      ∀ F : (Fin k → J → ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, F (fun i j =>
          let A := union ω.1 (ω.2 i)
          let R : ℝ := match C with | .effective => √(perronRoot A / d) | .unit => 1
          smoothedCount ((√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ)) (R * z (s j) n + √(c / n) * w j)
            (c ^ (-(1 / 4) : ℝ) * n ^ (3 / 4 : ℝ)) (κ j)) ∂completionLaw d (r n) k n) atTop
        (𝓝 (∫ y, F y ∂(μ : Measure (Fin k → J → ℝ)))) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have S (ι : Type) [Fintype ι] := Prediction.successive_splits hd' (dirs hz) disks_exist.some ι
  cases C
  · refine ⟨countLaw .effective S hd' s w κ hκ h, fun ρ hρ F => ?_, fun F => ?_⟩
    · exact count_ginibre .effective S hd' hκ hw hρ F
    · exact count_effective S hd' hκ hz (hw rfl) hr F
  · refine ⟨countLaw .unit S hd' s w κ hκ h, fun ρ hρ F => ?_, fun F => ?_⟩
    · exact count_ginibre .unit S hd' hκ hw hρ F
    · obtain ⟨θ, hθ, e⟩ := early rfl
      exact count_unit S hd' hκ hr hθ e F

end SparseEdge.NoiseSensitivity
