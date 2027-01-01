module

public import SparseEdge.Prediction.SplitsStatCompletions

@[expose] public section


/-! # The completions together with the graph at the root

The Perron score, the number of edges and the path sums of the graph retained at T = n^(1/16) are close in probability to
those of each completion (`root_leaf_close`). The completions are the unions of this graph with the later branches. So the
convergence of the completions includes the numbers and the path sums at the root, with the same limit (`rooted_limit`).
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open SingularValues hiding scale
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Limit
  Eigen Perron
open Walks (PathCoupling.coeff PathCoupling.joint)

variable {Γ ι J : Type} [Fintype Γ] [Fintype ι] [Countable J] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ}
  {h : ℕ → ι → ι → ℝ≥0∞} {H : ι → ι → ℝ≥0∞}

/-- All numbers of the graph at the root. -/
def rootAll (d : ℝ≥0) (n : ℕ) (A : Sample n) : Fin 2 ⊕ ℕ → ℝ :=
  Sum.elim ![(rootPaths d n A).1.1, (rootPaths d n A).1.2] (rootPaths d n A).2

/-- The limit of the numbers. -/
def numbersLimit (d : ℝ≥0) (x : ℕ → ℝ) : Fin 2 ⊕ ℕ → ℝ := Sum.elim ![(pathScore d x).1, (pathScore d x).2] x

lemma numbersLimit_measurable (d : ℝ≥0) : Measurable (numbersLimit d) := by
  refine Measurable.of_eval fun j => ?_
  rcases j with j | j
  · fin_cases j
    · exact pathScore_measurable.fst
    · exact pathScore_measurable.snd
  · exact measurable_pi_apply j

lemma keep_time (d : ℝ≥0) (n : ℕ) : keep d (ENNReal.ofReal (time n)) n = tilt d (time n) n := by
  simp [keep, (time_pos n).le]

/-- All numbers of a completion. -/
def leafAll (d : ℝ≥0) (n : ℕ) (A : Sample n) : Fin 2 ⊕ ℕ → ℝ := Sum.elim (scores d n A) (pathCoord d n A)

/-- The numbers of the retained graph are close to those of the original graph. -/
lemma root_coupled (hd : 1 < (d:ℝ)) (j : Fin 2 ⊕ ℕ) :
    Tendsto (fun x : Σ n, Sample n × Sample n => rootAll d x.1 x.2.2 j-leafAll d x.1 x.2.1 j)
      (inProbability (fun n => Walks.PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)) atTop) (𝓝 0) := by
  rcases j with j | j
  · have r := (root_scores hd 0 (.inl j)).neg
    rw [neg_zero] at r
    refine r.congr fun x => ?_
    rw [neg_sub]; rfl
  · have r := (root_scores hd (j+1) (.inr ⟨j, j.lt_succ_self⟩)).neg
    rw [neg_zero] at r
    refine r.congr fun x => ?_
    rw [neg_sub]
    simp only [leafAll, rootAll, rootPaths, rootScores, Sum.elim_inr, keep_time]

private lemma rooted_set {n : ℕ} (hn : (d:ℝ) < n) {h : ι → ι → ℝ≥0∞} (split : SplitTimes h) (T : ℝ≥0∞) (le : ∀ i j, h i j ≤ T)
    (i : ι) (E : Set (Sample n × Sample n)) :
    (Walks.PathCoupling.joint n (edgeProb d n) (keep d T n)).real E =
      ((bernoulliMatrix n (keep d T n)).prod (splitsFrom d T h n)).real {x | (rootedCopy i x, x.1) ∈ E} := by
  rw [← (splits_root_joint hn split le i).map_eq, map_measureReal_apply .of_discrete (Set.toFinite _).measurableSet]
  rfl

/-- **The numbers at the root and at a completion are close** in probability. -/
theorem root_leaf_close (hd : 1 < (d:ℝ)) (split : ∀ n, SplitTimes (h n)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))
    (i : ι) (j : Fin 2 ⊕ ℕ) : Tendsto (fun x : Σ n, Sample n × (Finset ι → Sample n) =>
      rootAll d x.1 x.2.1 j-leafAll d x.1 (rootedCopy i x.2) j) (inProbability (fun n => rootedLaw d (h n) n) atTop)
      (𝓝 0) := by
  intro S hS
  have t := eventually_inProbability.1 (root_coupled hd j hS)
  refine eventually_inProbability.2 (t.congr' ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  have q := rooted_set hn (split n) _ (le n) i {w | rootAll d n w.2 j-leafAll d n w.1 j ∉ S}
  rw [keep_time] at q
  rw [rootedLaw, keep_time]
  exact q

/-- The root alone. -/
lemma root_all (hd : 1 < (d:ℝ)) : TendstoInDistribution (rootAll d) atTop (numbersLimit d)
    (fun n => bernoulliMatrix n (keep d (ENNReal.ofReal (time n)) n)) (pathLaw d) := by
  refine family_limit (fun _ => .of_discrete) (numbersLimit_measurable d) fun I _ w F L hF => ?_
  let order (i : I) : ℕ := Sum.elim (fun _ => 0) id (w i)
  let l := Finset.univ.sup order+1
  have place (i : I) : ∃ q : Fin 2 ⊕ Fin l, w i = Sum.map id Fin.val q := by
    have o : order i < l := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    rcases e : w i with j | j
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr ⟨j, by simpa [order, e] using o⟩, rfl⟩
  choose σ hσ using place
  have r := root_limit hd l
  have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ r.forall_aemeasurable r.aemeasurable_limit).1 r
    (F.compContinuous ⟨fun y i => y (σ i), by fun_prop⟩)
  have right (x : ℕ → ℝ) (i : I) : numbersLimit d x (w i) =
      (Sum.elim ![(pathScore d x).1, (pathScore d x).2] fun i : Fin l => x i) (σ i) := by
    rw [hσ i]; rcases σ i with j | j <;> rfl
  have left (n : ℕ) (A : Sample n) (i : I) : rootAll d n A (w i) = rootScores d l n A (σ i) := by
    rw [hσ i]
    rcases σ i with j | j
    · rfl
    · simp only [rootAll, rootPaths, rootScores, Sum.map_inr, Sum.elim_inr, keep_time]
  simp only [right, left, keep_time]
  exact t

variable (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) (size : Sized d m)
  (can : ∀ r, SplitCanonical (symmetry (v r)) ι) (same : SplitGraph d v z ι m) (split : ∀ n, SplitTimes (h n))
  (lim : Tendsto h atTop (𝓝 H)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))
include hd dir D size can same split lim le

/-- **The root and the completions** with all numbers and statistics, if there is at least one completion. -/
theorem rooted_limit [Nonempty ι] {a : J → Γ} {s : J → Statistic} {k : J → ι} (ok : ∀ j, (s j).Fits (v (a j)))
    (meas : Measurable fun p => (splitLimit d v a s k (fun i j => scaled d (H i j)) p : Measure (J → ℝ))) :
    TendstoInDistribution
      (fun n x => (Sum.elim (rootAll d n x.1) (familyAll d z a s k n fun i => rootedCopy i x) : (Fin 2 ⊕ ℕ) ⊕ _ → ℝ)) atTop
      (fun y => Sum.elim (numbersLimit d y.1) (limitAll d ι J y)) (fun n => rootedLaw d (h n) n)
      (pathLaw d ⊗ₘ scoreKernel d v a s k (fun i j => scaled d (H i j)) meas) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c (y : (ι × (Fin 2 ⊕ ℕ)) ⊕ J → ℝ) : (Fin 2 ⊕ ℕ) ⊕ ((ι × (Fin 2 ⊕ ℕ)) ⊕ J) → ℝ := Sum.elim (fun j => y (.inl (i₀, j))) y
  have cc : Continuous c := by
    refine continuous_pi fun j => ?_
    rcases j with j | j <;> exact continuous_apply _
  -- the numbers of one completion in place of those at the root
  have t := (splits_limit hd dir D size can same split lim le ok meas).continuous_comp cc
  have leaf : TendstoInDistribution (fun n x => c (familyAll d z a s k n fun i => rootedCopy i x)) atTop
      (c ∘ limitAll d ι J) (fun n => rootedLaw d (h n) n)
      (pathLaw d ⊗ₘ scoreKernel d v a s k (fun i j => scaled d (H i j)) meas) := by
    refine ⟨fun _ => Measurable.of_discrete.aemeasurable, t.aemeasurable_limit, t.tendsto.congr' ?_⟩
    filter_upwards [completionsLaw_eq (d := d) h, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n e hn
    refine Subtype.ext ?_
    have r := congrArg (Measure.map fun X => c (familyAll d z a s k n X)) (splits_root hn (split n) (le n))
    rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete] at r
    change (completionsLaw d (h n) n).map _ = _
    rw [e]; exact r
  have mL : Measurable fun y : (ℕ → ℝ) × (J → ℝ) => (Sum.elim (numbersLimit d y.1) (limitAll d ι J y) : (Fin 2 ⊕ ℕ) ⊕ _ → ℝ) := by
    refine Measurable.of_eval fun j => ?_
    rcases j with j | j
    · exact (measurable_pi_apply j).comp ((numbersLimit_measurable d).comp measurable_fst)
    · exact (measurable_pi_apply j).comp (limitAll_measurable d)
  refine family_limit (fun _ => .of_discrete) mL fun I _ w F L hF => ?_
  have A := mean_move (P := fun n => rootedLaw d (h n) n)
    (X := fun n x i => (Sum.elim (rootAll d n x.1) (familyAll d z a s k n fun i => rootedCopy i x) : (Fin 2 ⊕ ℕ) ⊕ _ → ℝ) (w i))
    (Y := fun n x i => c (familyAll d z a s k n fun i => rootedCopy i x) (w i)) (fun _ => .of_discrete) (fun _ => .of_discrete)
    (fun i => by
      rcases w i with j | j
      · exact root_leaf_close hd split le i₀ j
      · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm) F hF
  have B := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ leaf.forall_aemeasurable leaf.aemeasurable_limit).1
    leaf (F.compContinuous ⟨fun y i => y (w i), by fun_prop⟩)
  have C := A.add B
  rw [zero_add] at C
  have e (y : (ℕ → ℝ) × (J → ℝ)) : (c ∘ limitAll d ι J) y = Sum.elim (numbersLimit d y.1) (limitAll d ι J y) := by
    funext j; rcases j with j | j <;> rfl
  simp only [e] at C
  exact C.congr fun n => sub_add_cancel _ _

end SparseEdge.Prediction
