module

public import SparseEdge.Prediction.SplitsStatRead
public import SparseEdge.Prediction.SplitsStatTools
public import SparseEdge.Prediction.SplitsTreeSum

@[expose] public section


/-! # The limiting law of the statistics of Ginibre matrices with several split times

For split times t_m → τ, sizes m → ∞ and scores p_m → q any countable family of statistics converges in law, and the limit
is `splitLimit` (`split_reads`). The limit is continuous in (τ, q) (`splitLimit_moving`). In one direction a limit
exists along a subsequence since the statistics are tight, and by `SplitCanonical` it is the limit along all sequences
(`direction_limit`). The directions are independent (`split_product`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Eigen Limit Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks

lemma SplitTimes.limit {ι : Type*} {t : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (h : ∀ n, SplitTimes (t n))
    (l : Tendsto t atTop (𝓝 τ)) : SplitTimes τ := by
  have l (i j) : Tendsto (fun n => t n i j) atTop (𝓝 (τ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 l i) j
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_⟩
  · exact tendsto_nhds_unique (l i i) (by simp [(h _).self])
  · exact tendsto_nhds_unique (l i j) (by simpa only [(h _).symm i j] using l j i)
  · exact le_of_tendsto_of_tendsto' (l i j) ((l i k).max (l k j)) fun n => (h n).ultra i j k

section
variable {ι : Type} [Fintype ι]

lemma split_copy {N : Noise} {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) (m : ℕ) (i : ι) :
    MeasurePreserving (mixed (N := N) (splitCoef (correlation m) τ) i) (partsLaw N (Finset ι) m) (distLaw N m) := by
  refine mixed_copy (m.eq_zero_or_pos.imp_right fun hm => ?_)
  have : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [rowCorr_correlation H, H.self]
  simp [correlation, this.ne']

/-! ### One direction -/

variable {J : Type} (d : ℝ) (v : ℂ) (s : J → Statistic) (k : J → ι)

/-- The statistics of the copies in one direction. -/
def oneRead {K : Type*} [Fintype K] (a : ι → K → ℝ) (p : ℝ) (m : ℕ) (g : K → space (symmetry v) m) (j : J) : ℝ :=
  (s j).ginibre d v p m (mixed a (k j) g)

omit [Fintype ι] in
lemma measurable_oneRead {K : Type*} [Fintype K] (a : ι → K → ℝ) (p : ℝ) (m : ℕ) :
    Measurable (oneRead d v s k a p m) :=
  Measurable.of_eval fun j => (measurable_statistic d v p m (s j)).comp (mixed_measurable a (k j))

variable {d}

/-- The statistics are tight. -/
lemma statistic_tight (hd : 1 < d) (D : Disks) (s : Statistic) (ok : s.Fits v) (p : ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    BoundedInLaw (fun n => distLaw (symmetry v) (m n)) fun n g => s.ginibre d v p (m n) g := by
  have kind := Limit.symmetry_cases v
  cases s with
  | count w κ pos => exact pointCount_tight kind (div_pos pos (Real.sqrt_pos.2 (Real.sqrt_pos.2
      (div_pos (by linarith) (by linarith))))) hm _
  | view q =>
    exact fun ε hε => (bounded_of_law (canonical kind D d p (fun _ : Unit => q) fun _ => valid ok) () ε hε).imp
      fun C h => hm.eventually h

variable [Countable J]

/-- The law of the statistics of the copies in one direction. -/
def readLaw (d : ℝ) (v : ℂ) (s : J → Statistic) (k : J → ι) (τ : ι → ι → ℝ≥0∞) (p : ℝ) (m : ℕ) : ProbabilityMeasure (J → ℝ) :=
  ⟨(partsLaw (symmetry v) (Finset ι) m).map (oneRead d v s k (splitCoef (correlation m) τ) p m),
    (Measure.isProbabilityMeasure_map_iff (measurable_oneRead d v s k _ p m).aemeasurable).2 inferInstance⟩

lemma readLaw_tight (hd : 1 < d) (D : Disks) (ok : ∀ j, (s j).Fits v) {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) (q : ℝ) :
    IsTightMeasureSet (Set.range fun m => (readLaw d v s k τ q m : Measure (J → ℝ))) := by
  refine tight_countable fun j ε hε => ?_
  obtain ⟨C, hC⟩ := statistic_tight v hd D (s j) (ok j) q tendsto_id ε hε
  refine ⟨C, hC.mono fun n hn => ?_⟩
  have ms : MeasurableSet {y : J → ℝ | C < |y j|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply j))
  refine (map_measureReal_apply (measurable_oneRead d v s k _ q n) ms).trans_le ?_
  have mt : MeasurableSet {g | C < |(s j).ginibre d v q n g|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_statistic d v q n (s j)))
  exact ((split_copy H n (k j)).measureReal_preimage mt.nullMeasurableSet).trans_le hn

/-- Along all sequences the finite families have the same means as at one sequence of sizes and at the limits. -/
lemma reads_move (hd : 1 < d) (same : SplitCanonical (symmetry v) ι) {I : Type} [Fintype I] (s : I → Statistic) (k : I → ι)
    (ok : ∀ i, (s i).Fits v) {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) {q : ℝ} {m u : ℕ → ℕ} {t : ℕ → ι → ι → ℝ≥0∞} {p : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop atTop) (ht : ∀ n, SplitTimes (t n)) (lt : Tendsto t atTop (𝓝 τ))
    (lp : Tendsto p atTop (𝓝 q)) (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ g, F (oneRead d v s k (splitCoef (correlation (m n)) (t n)) (p n) (m n) g)
        ∂partsLaw (symmetry v) (Finset ι) (m n)-
      ∫ g, F (oneRead d v s k (splitCoef (correlation (u n)) τ) q (u n) g) ∂partsLaw (symmetry v) (Finset ι) (u n))
      atTop (𝓝 0) := by
  have near (i : I) : Tendsto (fun x : Σ n, Finset ι → space (symmetry v) (m n) =>
      oneRead d v s k (splitCoef (correlation (m x.1)) (t x.1)) (p x.1) (m x.1) x.2 i-
        oneRead d v s k (splitCoef (correlation (m x.1)) (t x.1)) q (m x.1) x.2 i)
      (inProbability (fun n => partsLaw (symmetry v) (Finset ι) (m n)) atTop) (𝓝 0) := by
    have g := probability_pull (fun n => split_copy (ht n) (m n) (k i)) (ginibre_move (v := v) hd (s i) hm lp)
    exact g
  have a := mean_move (P := fun n => partsLaw (symmetry v) (Finset ι) (m n))
    (X := fun n => oneRead d v s k (splitCoef (correlation (m n)) (t n)) (p n) (m n))
    (Y := fun n => oneRead d v s k (splitCoef (correlation (m n)) (t n)) q (m n))
    (fun n => measurable_oneRead d v s k (splitCoef _ (t n)) (p n) (m n))
    (fun n => measurable_oneRead d v s k (splitCoef _ (t n)) q (m n)) near F hF
  have b := reads_agree (G := fun n i g => mixed (splitCoef (correlation (m n)) (t n)) i g)
    (G' := fun n i g => mixed (splitCoef (correlation (u n)) τ) i g) hd hm hu (fun n i => split_copy (ht n) (m n) i)
    (fun n i => split_copy H (u n) i)
    (same m u t (fun _ => τ) τ hm hu ht (fun _ => H) lt tendsto_const_nhds) s k ok q F hF
  have total := a.add b
  rw [add_zero] at total
  exact total.congr fun n => sub_add_sub_cancel _ _ _

/-- **The limit in one direction.** Hypothesis: `SplitCanonical` for the symmetry class of the direction. -/
theorem direction_limit (hd : 1 < d) (D : Disks) (same : SplitCanonical (symmetry v) ι) (ok : ∀ j, (s j).Fits v)
    {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) (q : ℝ) : ∃ μ : ProbabilityMeasure (J → ℝ),
      ∀ (m : ℕ → ℕ) (t : ℕ → ι → ι → ℝ≥0∞) (p : ℕ → ℝ), Tendsto m atTop atTop → (∀ n, SplitTimes (t n)) →
        Tendsto t atTop (𝓝 τ) → Tendsto p atTop (𝓝 q) → TendstoInDistribution
          (fun n => oneRead d v s k (splitCoef (correlation (m n)) (t n)) (p n) (m n)) atTop id
          (fun n => partsLaw (symmetry v) (Finset ι) (m n)) (μ : Measure (J → ℝ)) := by
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (J → ℝ)) : Measure (J → ℝ)) |
      μ ∈ Set.range (readLaw d v s k τ q)} := by
    refine (readLaw_tight v s k hd D ok H q).subset ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩
  obtain ⟨μ, _, u, hu, l⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := readLaw d v s k τ q)
    fun m => subset_closure (Set.mem_range_self m)
  refine ⟨μ, fun m t p hm ht lt lp => family_limit (fun _ => measurable_oneRead ..) measurable_id fun I _ w F L hF => ?_⟩
  have a := reads_move v hd same (s ∘ w) (k ∘ w) (fun i => ok _) H hm hu.tendsto_atTop ht lt lp F hF
  have c := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 l (F.compContinuous ⟨fun y i => y (w i), by fun_prop⟩)
  have c' : Tendsto (fun n => ∫ g, F (oneRead d v (s ∘ w) (k ∘ w) (splitCoef (correlation (u n)) τ) q (u n) g)
      ∂partsLaw (symmetry v) (Finset ι) (u n)) atTop (𝓝 (∫ y, F (fun i => y (w i)) ∂(μ : Measure (J → ℝ)))) :=
    c.congr fun n => integral_map (measurable_oneRead d v s k _ q (u n)).aemeasurable (F.compContinuous
      ⟨fun y : J → ℝ => fun i => y (w i), by fun_prop⟩).continuous.aestronglyMeasurable
  have total := a.add c'
  rw [zero_add] at total
  exact total.congr fun n => sub_add_cancel _ _

/-! ### All directions -/

variable {Γ : Type} [Fintype Γ] {d : ℝ} (v : Γ → ℂ) (a : J → Γ)

/-- The statistics of the direction r. Those of the other directions are replaced by one view. -/
def onlyAt (s : J → Statistic) (r : Γ) (j : J) : Statistic :=
  open Classical in if a j = r then s j else .view (.trace 1 one_pos)

omit [Fintype Γ] [Countable J] in
lemma onlyAt_fits {v : Γ → ℂ} {s : J → Statistic} (ok : ∀ j, (s j).Fits (v (a j))) (r : Γ) (j : J) :
    (onlyAt a s r j).Fits (v r) := by
  unfold onlyAt; split
  · next h => exact h ▸ ok j
  · trivial

/-- The limiting law is unique. -/
lemma splitLimit_eq {τ : ι → ι → ℝ≥0∞} {p : ℝ} {μ : ProbabilityMeasure (J → ℝ)}
    (h : TendstoInDistribution (splitRead d v a s k τ p) atTop id (branchNoise v ι) (μ : Measure (J → ℝ))) :
    splitLimit d v a s k τ p = μ := by
  have e : ∃ μ : ProbabilityMeasure (J → ℝ), TendstoInDistribution (splitRead d v a s k τ p) atTop id
    (branchNoise v ι) (μ : Measure (J → ℝ)) := ⟨μ, h⟩
  have c : splitLimit d v a s k τ p = e.choose := dite_eq_left e
  exact c.trans (Subtype.ext (by simpa using tendstoInDistribution_unique _ e.choose_spec h))

/-- The product of the laws of the directions, read at the statistics. -/
def directionsLaw (μ : Γ → ProbabilityMeasure (J → ℝ)) : ProbabilityMeasure (J → ℝ) :=
  ⟨(Measure.pi fun r => (μ r : Measure (J → ℝ))).map fun y j => y (a j) j, (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (a j))).aemeasurable).2 inferInstance⟩

/-- The directions are independent. -/
lemma reads_glued {m : ℕ → ℕ} {t : ℕ → ι → ι → ℝ≥0∞} {p : ℕ → ℝ} {μ : Γ → ProbabilityMeasure (J → ℝ)}
    (h : ∀ r, TendstoInDistribution (fun n => oneRead d (v r) (onlyAt a s r) k (splitCoef (correlation (m n)) (t n)) (p n) (m n))
      atTop id (fun n => partsLaw (symmetry (v r)) (Finset ι) (m n)) (μ r : Measure (J → ℝ))) :
    TendstoInDistribution (fun n => splitRead d v a s k (t n) (p n) (m n)) atTop id (fun n => branchNoise v ι (m n))
      (directionsLaw a μ : Measure (J → ℝ)) := by
  have mg : Measurable fun (y : Γ → J → ℝ) j => y (a j) j :=
    Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (a j))
  have l := (limit_pi (X := fun r n => oneRead d (v r) (onlyAt a s r) k (splitCoef (correlation (m n)) (t n)) (p n) (m n))
    (fun r n => measurable_oneRead d (v r) (onlyAt a s r) k _ (p n) (m n)) h).continuous_comp
    (g := fun (y : Γ → J → ℝ) j => y (a j) j) (by fun_prop)
  have e (n) : (fun (y : Γ → J → ℝ) j => y (a j) j) ∘ (fun (g : ∀ r, Finset ι → space (symmetry (v r)) (m n)) r =>
      oneRead d (v r) (onlyAt a s r) k (splitCoef (correlation (m n)) (t n)) (p n) (m n) (g r)) =
      splitRead d v a s k (t n) (p n) (m n) := by
    funext g j; simp only [Function.comp_apply, oneRead, onlyAt, ite_true]; rfl
  simp_rw [e] at l
  refine ⟨l.forall_aemeasurable, aemeasurable_id, ?_⟩
  have z : (⟨(directionsLaw a μ : Measure (J → ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (J → ℝ)) =
      ⟨(Measure.pi fun r => (μ r : Measure (J → ℝ))).map ((fun y j => y (a j) j) ∘ id),
        (Measure.isProbabilityMeasure_map_iff l.aemeasurable_limit).2 inferInstance⟩ :=
    Subtype.ext Measure.map_id
  exact z ▸ l.tendsto

variable {v a s k} (hd : 1 < d) (D : Disks) (same : ∀ r, SplitCanonical (symmetry (v r)) ι) (ok : ∀ j, (s j).Fits (v (a j)))
include hd D same ok

/-- **The statistics converge along all sizes**, and the law is a product over the directions. -/
theorem split_product {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) (q : ℝ) : ∃ μ : Γ → ProbabilityMeasure (J → ℝ),
    splitLimit d v a s k τ q = directionsLaw a μ ∧
      ∀ r (m : ℕ → ℕ) (t : ℕ → ι → ι → ℝ≥0∞) (p : ℕ → ℝ), Tendsto m atTop atTop → (∀ n, SplitTimes (t n)) →
        Tendsto t atTop (𝓝 τ) → Tendsto p atTop (𝓝 q) → TendstoInDistribution
          (fun n => oneRead d (v r) (onlyAt a s r) k (splitCoef (correlation (m n)) (t n)) (p n) (m n)) atTop id
          (fun n => partsLaw (symmetry (v r)) (Finset ι) (m n)) (μ r : Measure (J → ℝ)) := by
  choose μ hμ using fun r => direction_limit (v r) (onlyAt a s r) k hd D (same r) (onlyAt_fits a ok r) H q
  exact ⟨μ, splitLimit_eq s k v a (reads_glued s k v a fun r => hμ r id (fun _ => τ) (fun _ => q) tendsto_id (fun _ => H)
    tendsto_const_nhds tendsto_const_nhds), hμ⟩

/-- **Convergence of the statistics** for all convergent split times and scores. -/
theorem split_reads {m : ℕ → ℕ} {t : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} {p : ℕ → ℝ} {q : ℝ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, SplitTimes (t n)) (lt : Tendsto t atTop (𝓝 τ)) (lp : Tendsto p atTop (𝓝 q)) :
    TendstoInDistribution (fun n => splitRead d v a s k (t n) (p n) (m n)) atTop id (fun n => branchNoise v ι (m n))
      (splitLimit d v a s k τ q : Measure (J → ℝ)) := by
  obtain ⟨μ, e, h⟩ := split_product (k := k) hd D same ok (.limit ht lt) q
  rw [e]
  exact reads_glued s k v a fun r => h r m t p hm ht lt lp

/-- **The limiting law is continuous** in the split times and the score. -/
theorem splitLimit_moving {t : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} {p : ℕ → ℝ} {q : ℝ} (ht : ∀ n, SplitTimes (t n))
    (lt : Tendsto t atTop (𝓝 τ)) (lp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => splitLimit d v a s k (t n) (p n)) atTop (𝓝 (splitLimit d v a s k τ q)) := by
  have w {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {t τ p q} (ht) (lt) (lp) :=
    (split_reads (k := k) (m := m) (t := t) (τ := τ) (p := p) (q := q) hd D same ok hm ht lt lp).tendsto
  simp only [Measure.map_id] at w
  exact diagonal_tendsto (fun n => w tendsto_id (fun _ => ht n) tendsto_const_nhds tendsto_const_nhds) fun u hu => w hu ht lt lp

end
end SparseEdge.Prediction
