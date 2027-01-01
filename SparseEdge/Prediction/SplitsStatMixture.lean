module

public import SparseEdge.Prediction.SplitsStatGraph
public import SparseEdge.Prediction.WindowsTime
public import SparseEdge.Assembly.LawMerge

@[expose] public section


/-! # The statistics of the model at a random score

The model reads the statistics of independent Ginibre matrices at the numbers of the retained graph. If Y_n → Y in law and
φ_n(y_n) → ψ(y) for all y_n → y, also along subsequences, then E φ_n(Y_n) → E ψ(Y) (`mean_mixture`). Here φ_n(y) is the mean of
a test given the numbers y. At the size m ~ T²/c the correlations 1 - h_ij/T are those at split times t_ij → H_ij/√c
(`splitTime_spec`), so that the means converge for y_n → y (`model_fixed`). This gives the limit of the model as a mixture of
the laws `splitLimit` over the limit of the numbers (`model_mixture`). -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Limit Eigen Nearby

/-! ### Means with varying functions -/

section mean
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {φ : ℕ → E → ℝ} {ψ : E → ℝ}
  (lim : ∀ (u : ℕ → ℕ) (y : ℕ → E) (x : E), Tendsto u atTop atTop → Tendsto y atTop (𝓝 x) →
    Tendsto (fun n => φ (u n) (y n)) atTop (𝓝 (ψ x)))
include lim

omit [ProperSpace E] in
lemma mixture_continuous : Continuous ψ := by
  refine continuous_iff_seqContinuous.2 fun y x hy => ?_
  exact diagonal_tendsto (f := fun k n => φ k (y n)) (fun n => lim id _ _ tendsto_id tendsto_const_nhds) fun u hu => lim u y x hu hy

/-- **Means of varying functions of a sequence which converges in law.** -/
theorem mean_mixture [MeasurableSpace E] [BorelSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Y : ∀ n, Ω n → E} {Y' : Ω' → E} (hY : TendstoInDistribution Y atTop Y' P Q)
    (mY : ∀ n, Measurable (Y n)) (mφ : ∀ n, Measurable fun x => φ n (Y n x)) {B : ℝ} (hφ : ∀ n y, |φ n y| ≤ B) :
    Tendsto (fun n => ∫ x, φ n (Y n x) ∂P n) atTop (𝓝 (∫ x, ψ (Y' x) ∂Q)) := by
  have cψ := mixture_continuous lim
  have hψ (y) : |ψ y| ≤ B := le_of_tendsto (lim id (fun _ => y) y tendsto_id tendsto_const_nhds).abs (.of_forall fun n => hφ n y)
  have pQ : IsProbabilityMeasure (Q.map Y') := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable_limit).2 inferInstance
  have hY' : TendstoInDistribution Y atTop id P (Q.map Y') :=
    ⟨hY.forall_aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using hY.tendsto⟩
  have merge := law_merge (φ := φ) (ψ := fun _ => ψ) hY' mφ (fun _ => cψ.measurable) mY hφ (fun _ => hψ) (fun R η hη => ?_)
    (fun R η hη => ?_)
  · have t := merge.add_const (∫ y, ψ y ∂Q.map Y')
    rw [zero_add, integral_map hY.aemeasurable_limit cψ.aestronglyMeasurable] at t
    exact t.congr fun n => sub_add_cancel _ _
  · by_contra bad
    simp only [not_eventually, not_forall, not_le] at bad
    choose s hs y hy far using fun j : ℕ => (bad.and_eventually (eventually_ge_atTop j)).exists.imp fun n h => And.intro h.2 h.1
    obtain ⟨x, _, t, ht, l⟩ := (isCompact_closedBall (0:E) R).tendsto_subseq hy
    have a := lim (s ∘ t) (y ∘ t) x ((tendsto_atTop_mono hs tendsto_id).comp ht.tendsto_atTop) l
    have b := (a.sub ((cψ.tendsto x).comp l)).abs
    rw [sub_self, abs_zero] at b
    exact hη.not_ge (ge_of_tendsto b (.of_forall fun n => (far (t n)).le))
  · obtain ⟨δ, δ0, h⟩ := Metric.uniformContinuousOn_iff_le.1
      ((isCompact_closedBall (0:E) R).uniformContinuousOn_of_continuous cψ.continuousOn) η hη
    exact ⟨δ, δ0, .of_forall fun _ y hy y' hy' c => h y hy y' hy' c⟩

end mean

/-! ### The split times of the model -/

variable {Γ ι I : Type} [Fintype Γ] [Fintype ι] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

/-- The split times of the Gaussian copies of size m. -/
def splitTime (m : ℕ → ℕ) (h : ℕ → ι → ι → ℝ≥0∞) (n : ℕ) (i j : ι) : ℝ≥0∞ := modelTime m (fun n => h n i j) n

omit [Fintype ι] in
lemma splitTime_split {h : ℕ → ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n)) (n : ℕ) : SplitTimes (splitTime m h n) := by
  refine ⟨fun i => by simp [splitTime, modelTime, (H n).self], fun i j => by simp only [splitTime, modelTime, (H n).symm i j],
    fun i j k => ?_⟩
  have mono {x y : ℝ≥0∞} (hxy : x ≤ y) : x*(ENNReal.ofReal √(m n:ℝ)/(ENNReal.ofReal (time n)-x)) ≤
      y*(ENNReal.ofReal √(m n:ℝ)/(ENNReal.ofReal (time n)-y)) :=
    mul_le_mul' hxy (ENNReal.div_le_div_left (tsub_le_tsub_left hxy _) _)
  exact (le_max_iff.1 ((H n).ultra i j k)).elim (fun c => le_max_of_le_left (mono c)) fun c => le_max_of_le_right (mono c)

/-- **The correlations 1 - h_ij/T are those at the split times t_ij → H_ij/√c.** -/
lemma splitTime_spec (hd : 1 < (d:ℝ)) (size : Sized d m) {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n))
    (hh : Tendsto h atTop (𝓝 τ)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n)) :
    Tendsto (splitTime m h) atTop (𝓝 fun i j => scaled d (τ i j)) ∧
      ∀ᶠ n in atTop, rowCorr (modelRows h n) = rowCorr (splitCoef (correlation (m n)) (splitTime m h n)) := by
  have one (i j) := model_time hd size (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hh i) j) fun n => le n i j
  refine ⟨tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (one i j).1, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (one i j).2] with n hn
  funext i j
  have T0 := time_pos n
  rw [rowCorr_linear (H n) T0.le, rowCorr_correlation (splitTime_split H n), splitTime, ← hn i j, linearCorr,
    ite_eq_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le n i j)), max_eq_right]
  exact sub_nonneg.2 (div_le_one_of_le₀ (ENNReal.toReal_le_of_le_ofReal T0.le (le n i j)) T0.le)

omit [Fintype I] in
/-- The law of the copies in all directions depends only on the correlations. -/
lemma branches_law {m : ℕ} {b b' : ι → Finset ι → ℝ} (h : rowCorr b = rowCorr b') :
    (branchNoise v ι m).map (fun g r i => mixed b i (g r)) = (branchNoise v ι m).map fun g r i => mixed b' i (g r) := by
  have mm (b : ι → Finset ι → ℝ) (r : Γ) : Measurable fun (g : Finset ι → space (symmetry (v r)) m) i => mixed b i g :=
    Measurable.of_eval fun i => mixed_measurable b i
  have p (b : ι → Finset ι → ℝ) (r : Γ) : IsProbabilityMeasure ((partsLaw (symmetry (v r)) (Finset ι) m).map fun g i => mixed b i g) :=
    (Measure.isProbabilityMeasure_map_iff (mm b r).aemeasurable).2 inferInstance
  have e (b : ι → Finset ι → ℝ) := Measure.pi_map_pi (μ := fun r => partsLaw (symmetry (v r)) (Finset ι) m)
    (f := fun r g i => mixed b i g) fun r => (mm b r).aemeasurable
  exact (e b).trans ((congrArg Measure.pi (funext fun r => mixed_law h)).trans (e b').symm)

/-! ### The mixture -/

variable {l : ℕ}

/-- The mean of a test of the model given the numbers y of the retained graph. -/
def givenMean (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (a : I → Γ) (s : I → Statistic) (k : I → ι) (h : ℕ → ι → ι → ℝ≥0∞)
    (F : ((ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) →ᵇ ℝ) (n : ℕ) (y : Fin 2 ⊕ Fin l → ℝ) : ℝ :=
  ∫ g, F (Sum.elim (fun j => y j.2) fun i => modelRead d (v (a i)) m n (y (.inl 0)) (mixed (modelRows h n) (k i) (g (a i))) (s i))
    ∂branchNoise v ι (m n)

/-- The limit of the mean given the numbers y. -/
def statisticMean (d : ℝ) (v : Γ → ℂ) (a : I → Γ) (s : I → Statistic) (k : I → ι) (τ : ι → ι → ℝ≥0∞)
    (F : ((ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) →ᵇ ℝ) (y : Fin 2 ⊕ Fin l → ℝ) : ℝ :=
  ∫ w, F (Sum.elim (fun j => y j.2) w) ∂(splitLimit d v a s k τ (y (.inl 0)) : Measure (I → ℝ))

section fixed
variable (hd : 1 < (d:ℝ)) (unit : ∀ r, ‖v r‖ = 1) (D : Disks) (size : Sized d m) (can : ∀ r, SplitCanonical (symmetry (v r)) ι)
  {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (h n)) (hh : Tendsto h atTop (𝓝 τ))
  (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n)) {a : I → Γ} {s : I → Statistic} {k : I → ι} (ok : ∀ i, (s i).Fits (v (a i)))
  (F : ((ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)
include hd unit D size can H hh le ok hF

/-- **The model at numbers y_n → y.** Hypothesis: `SplitCanonical` for each direction. -/
theorem model_fixed {u : ℕ → ℕ} {y : ℕ → Fin 2 ⊕ Fin l → ℝ} {x : Fin 2 ⊕ Fin l → ℝ} (hu : Tendsto u atTop atTop)
    (hy : Tendsto y atTop (𝓝 x)) : Tendsto (fun n => givenMean d v m a s k h F (u n) (y n)) atTop
      (𝓝 (statisticMean d v a s k (fun i j => scaled d (τ i j)) F x)) := by
  obtain ⟨lt, eq⟩ := splitTime_spec hd size H hh le
  have hm := (sized_large hd size).comp hu
  have hy' (j) : Tendsto (fun n => y n j) atTop (𝓝 (x j)) := tendsto_pi_nhds.1 hy j
  let b (n : ℕ) := modelRows h (u n)
  let R (n : ℕ) (g : ∀ r, Finset ι → space (symmetry (v r)) (m (u n))) (i : I) : ℝ :=
    modelRead d (v (a i)) m (u n) (y n (.inl 0)) (mixed (b n) (k i) (g (a i))) (s i)
  let G (n : ℕ) (g : ∀ r, Finset ι → space (symmetry (v r)) (m (u n))) (i : I) : ℝ :=
    (s i).ginibre d (v (a i)) (x (.inl 0)) (m (u n)) (mixed (b n) (k i) (g (a i)))
  have copy (n) (i : I) : MeasurePreserving (fun g : ∀ r, Finset ι → space (symmetry (v r)) (m (u n)) => mixed (b n) (k i) (g (a i)))
      (branchNoise v ι (m (u n))) (distLaw (symmetry (v (a i))) (m (u n))) :=
    (mixed_copy (.inr (modelRows_unit H (u n) (k i)))).comp (measurePreserving_eval _ (a i))
  have mR (n) : Measurable (R n) := Measurable.of_eval fun i => (measurable_modelRead d _ m (u n) _ (s i)).comp (copy n i).measurable
  have mG (n) : Measurable (G n) := Measurable.of_eval fun i => (measurable_statistic d _ _ _ (s i)).comp (copy n i).measurable
  -- the numbers and the statistics are replaced by their values at x
  have near (i : I) : Tendsto (fun z : Σ n, ∀ r, Finset ι → space (symmetry (v r)) (m (u n)) => R z.1 z.2 i-G z.1 z.2 i)
      (inProbability (fun n => branchNoise v ι (m (u n))) atTop) (𝓝 0) := by
    have t := probability_pull (fun n => copy n i) (model_move hd (unit (a i)) size (s i) hu (hy' (.inl 0)))
    exact t
  have join {n} {f : (∀ r, Finset ι → space (symmetry (v r)) (m (u n))) → I → ℝ} (mf : Measurable f) (c : Fin 2 ⊕ Fin l → ℝ) :
      Measurable fun g => (Sum.elim (fun j => c j.2) (f g) : (ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) := by
    refine Measurable.of_eval fun j => ?_
    rcases j with j | i
    · exact measurable_const (a := c j.2)
    · exact (measurable_pi_apply i).comp mf
  have A := mean_move (P := fun n => branchNoise v ι (m (u n))) (X := fun n g => Sum.elim (fun j : ι × (Fin 2 ⊕ Fin l) => y n j.2) (R n g))
    (Y := fun n g => Sum.elim (fun j => x j.2) (G n g)) (fun n => join (mR n) (y n)) (fun n => join (mG n) x) (fun j => by
      rcases j with j | i
      · have t := ((hy' j.2).sub_const (x j.2)).comp (tendsto_index (P := fun n => branchNoise v ι (m (u n))))
        rw [sub_self] at t
        exact t
      · exact near i) F hF
  -- the copies have the split times t_n
  let t (n : ℕ) := splitTime m h (u n)
  have reads := split_reads (k := k) (m := m ∘ u) (t := t) (p := fun _ => x (.inl 0)) hd D can ok hm
    (fun n => splitTime_split H (u n)) (lt.comp hu) tendsto_const_nhds
  have cE : Continuous fun w : I → ℝ => (Sum.elim (fun j : ι × (Fin 2 ⊕ Fin l) => x j.2) w : _ ⊕ I → ℝ) := by
    refine continuous_pi fun j => ?_
    rcases j with j | i
    · exact continuous_const (y := x j.2)
    · exact continuous_apply i
  have B := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ reads.forall_aemeasurable aemeasurable_id).1 reads
    (F.compContinuous ⟨_, cE⟩)
  have B' : Tendsto (fun n => ∫ g, F (Sum.elim (fun j => x j.2) (G n g)) ∂branchNoise v ι (m (u n))) atTop
      (𝓝 (statisticMean d v a s k (fun i j => scaled d (τ i j)) F x)) := B.congr' ?_
  · have C := A.add B'
    rw [zero_add] at C
    exact C.congr fun n => sub_add_cancel _ _
  · filter_upwards [hu.eventually eq] with n hn
    let W (z : ∀ r, ι → space (symmetry (v r)) (m (u n))) : ℝ :=
      F (Sum.elim (fun j : ι × (Fin 2 ⊕ Fin l) => x j.2) fun i => (s i).ginibre d (v (a i)) (x (.inl 0)) (m (u n)) (z (a i) (k i)))
    have mW : Measurable W := (F.continuous.comp cE).measurable.comp (Measurable.of_eval fun i => (measurable_statistic d _ _ _ (s i)).comp
      ((measurable_pi_apply (k i)).comp (measurable_pi_apply (a i))))
    have mm (b : ι → Finset ι → ℝ) : Measurable fun (g : ∀ r, Finset ι → space (symmetry (v r)) (m (u n))) r i => mixed b i (g r) :=
      Measurable.of_eval fun r => Measurable.of_eval fun i => (mixed_measurable b i).comp (measurable_pi_apply r)
    have e (b : ι → Finset ι → ℝ) := integral_map (μ := branchNoise v ι (m (u n))) (mm b).aemeasurable mW.aestronglyMeasurable
    exact (e _).symm.trans ((congrArg (fun μ => ∫ z, W z ∂μ) (branches_law hn).symm).trans (e _))

/-- **The model converges to a mixture** over the limit of the numbers. Hypothesis: `SplitCanonical` for each direction. -/
theorem model_mixture : Tendsto (fun n => ∫ ω, F (splitModelState d v m l a s k (modelRows h n) n ω) ∂modelSplits d v ι (m n) n) atTop
    (𝓝 (∫ x, statisticMean d v a s k (fun i j => scaled d (τ i j)) F
      (Sum.elim ![(pathScore d x).1, (pathScore d x).2] fun i : Fin l => x i) ∂pathLaw d)) := by
  have t := mean_mixture (fun u y x hu hy => model_fixed (k := k) hd unit D size can H hh le ok F hF hu hy) (root_limit hd l)
    (fun _ => .of_discrete) (fun _ => .of_discrete) (B := ‖F‖) fun n y => by
      exact (norm_integral_le_of_norm_le_const (.of_forall fun _ => F.norm_coe_le_norm _)).trans (by simp)
  refine t.congr fun n => ?_
  exact (integral_prod _ (.of_bound (F.continuous.measurable.comp (modelState_measurable a s k (modelRows h) n)).aestronglyMeasurable
    ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))).symm

end fixed
end SparseEdge.Prediction
