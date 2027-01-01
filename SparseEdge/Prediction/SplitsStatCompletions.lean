module

public import SparseEdge.Prediction.SplitsStatWindows
public import SparseEdge.Prediction.SplitsStatMixture
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section


/-! # The completions with all path sums and any countable family of statistics

The laws `splitLimit` depend continuously on the score, so that they form a Markov kernel (`scoreKernel`). The Perron roots,
the numbers of edges, all path sums and any countable family of statistics of the completions converge jointly, and the
limit is the mixture of this kernel over the path sums (`splits_limit`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Limit Eigen Perron

variable {Γ ι J : Type} [Fintype Γ] [Fintype ι] [Countable J] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ}

section limit
variable (hd : 1 < (d:ℝ)) (D : Disks) (can : ∀ r, SplitCanonical (symmetry (v r)) ι) {a : J → Γ} {s : J → Statistic}
  {k : J → ι} (ok : ∀ j, (s j).Fits (v (a j))) {τ : ι → ι → ℝ≥0∞} (T : SplitTimes τ)
include hd D can ok T

/-- The limiting law of a part of the statistics is a marginal. -/
lemma splitLimit_part {I : Type} [Countable I] (w : I → J) (p : ℝ) :
    (splitLimit d v (a ∘ w) (s ∘ w) (k ∘ w) τ p : Measure (I → ℝ)) =
      (splitLimit d v a s k τ p : Measure (J → ℝ)).map fun y i => y (w i) := by
  have big := (split_reads (k := k) (m := id) (t := fun _ => τ) (p := fun _ => p) hd D can ok tendsto_id (fun _ => T)
    tendsto_const_nhds tendsto_const_nhds).continuous_comp (g := fun y i => y (w i)) (by fun_prop)
  have small := split_reads (a := a ∘ w) (s := s ∘ w) (k := k ∘ w) (m := id) (t := fun _ => τ) (p := fun _ => p) hd D can
    (fun i => ok (w i)) tendsto_id (fun _ => T) tendsto_const_nhds tendsto_const_nhds
  simpa using tendstoInDistribution_unique _ small big

/-- The laws of the statistics at all scores. -/
lemma splitLimit_measurable : Measurable fun p => (splitLimit d v a s k τ p : Measure (J → ℝ)) :=
  MicroLaw.Process.measurable_of_weak (continuous_iff_seqContinuous.2 fun _ _ hp =>
    splitLimit_moving hd D can ok (fun _ => T) tendsto_const_nhds hp)

end limit

/-- The laws of the statistics given the path sums. -/
def scoreKernel (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (k : J → ι) (τ : ι → ι → ℝ≥0∞)
    (meas : Measurable fun p => (splitLimit d v a s k τ p : Measure (J → ℝ))) : Kernel (ℕ → ℝ) (J → ℝ) :=
  ⟨fun x => splitLimit d v a s k τ (pathScore d x).1, meas.comp pathScore_measurable.fst⟩

instance (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (k : J → ι) (τ : ι → ι → ℝ≥0∞)
    (meas : Measurable fun p => (splitLimit d v a s k τ p : Measure (J → ℝ))) : IsMarkovKernel (scoreKernel d v a s k τ meas) :=
  ⟨fun _ => by unfold scoreKernel; exact inferInstanceAs (IsProbabilityMeasure (splitLimit d v a s k τ _ : Measure (J → ℝ)))⟩

/-- All numbers and statistics of a family X of graphs. -/
def familyAll (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (s : J → Statistic) (k : J → ι) (n : ℕ) (X : ι → Sample n) :
    (ι × (Fin 2 ⊕ ℕ)) ⊕ J → ℝ :=
  Sum.elim (fun j => Sum.elim (scores d n (X j.1)) (pathCoord d n (X j.1)) j.2) fun i => (s i).graph d z (a i) n (X (k i))

/-- The numbers of all copies and the statistics in the limit. -/
def limitAll (d : ℝ≥0) (ι J : Type) (x : (ℕ → ℝ) × (J → ℝ)) : (ι × (Fin 2 ⊕ ℕ)) ⊕ J → ℝ :=
  Sum.elim (fun j => Sum.elim ![(pathScore d x.1).1, (pathScore d x.1).2] x.1 j.2) x.2

omit [Fintype ι] [Countable J] in
lemma limitAll_measurable (d : ℝ≥0) : Measurable (limitAll d ι J) := by
  refine Measurable.of_eval fun j => ?_
  rcases j with ⟨i, j | j⟩ | j
  · fin_cases j
    · exact pathScore_measurable.fst.comp measurable_fst
    · exact pathScore_measurable.snd.comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

variable (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) (size : Sized d m)
  (can : ∀ r, SplitCanonical (symmetry (v r)) ι) (same : SplitGraph d v z ι m) {h : ℕ → ι → ι → ℝ≥0∞} {H : ι → ι → ℝ≥0∞}
  (split : ∀ n, SplitTimes (h n)) (lim : Tendsto h atTop (𝓝 H)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))
include hd dir D size can same split lim le

/-- **The completions with all numbers and statistics.** Hypotheses: `SplitGraph d v z ι m` for one sequence of sizes with
`Sized d m`, and `SplitCanonical` for each direction. -/
theorem splits_limit {a : J → Γ} {s : J → Statistic} {k : J → ι} (ok : ∀ j, (s j).Fits (v (a j)))
    (meas : Measurable fun p => (splitLimit d v a s k (fun i j => scaled d (H i j)) p : Measure (J → ℝ))) :
    TendstoInDistribution (fun n ω => familyAll d z a s k n fun i => splitCopy i ω) atTop (limitAll d ι J) (fun n => completionsLaw d (h n) n)
      (pathLaw d ⊗ₘ scoreKernel d v a s k (fun i j => scaled d (H i j)) meas) := by
  classical
  have T : SplitTimes fun i j => scaled d (H i j) := .limit (splitTime_split split) (splitTime_spec hd size split lim le).1
  refine family_limit (fun _ => .of_discrete) (limitAll_measurable d) fun I₀ _ w F L hF => ?_
  -- the statistics and the first l path sums which occur in w
  let I := {i // (w i).isRight}
  let u (i : I) : J := (w i).getRight i.2
  let order (i : I₀) : ℕ := Sum.elim (fun j => Sum.elim (fun _ => 0) id j.2) (fun _ => 0) (w i)
  let l := Finset.univ.sup order+1
  have lt (i : I₀) : order i < l := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have place (i : I₀) : ∃ q : (ι × (Fin 2 ⊕ Fin l)) ⊕ I, w i = Sum.elim (fun j => .inl (j.1, Sum.map id Fin.val j.2)) (fun t => .inr (u t)) q := by
    have o := lt i
    rcases e : w i with ⟨c, j | j⟩ | j
    · exact ⟨.inl (c, .inl j), rfl⟩
    · exact ⟨.inl (c, .inr ⟨j, by simpa [order, e] using o⟩), rfl⟩
    · exact ⟨.inr ⟨i, by simp [e]⟩, by simp [u, e]⟩
  choose σ hσ using place
  let G : ((ι × (Fin 2 ⊕ Fin l)) ⊕ I → ℝ) →ᵇ ℝ := F.compContinuous ⟨fun y i => y (σ i), by fun_prop⟩
  have lG : LipschitzWith L G := LipschitzWith.of_dist_le_mul fun x y => hF.dist_le_mul_of_le
    ((dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y (σ i))
  have A := splits_compare hd dir size same split le l (a ∘ u) (s ∘ u) (k ∘ u) (fun i => ok _) G lG
  have B := model_mixture hd dir.unit D size can split lim le (a := a ∘ u) (s := s ∘ u) (k := k ∘ u) (fun i => ok _) G lG
  have C := A.add B
  rw [zero_add] at C
  have right : ∫ y, F (fun i => limitAll d ι J y (w i)) ∂(pathLaw d ⊗ₘ scoreKernel d v a s k (fun i j => scaled d (H i j)) meas) =
      ∫ x, statisticMean d v (a ∘ u) (s ∘ u) (k ∘ u) (fun i j => scaled d (H i j)) G
        (Sum.elim ![(pathScore d x).1, (pathScore d x).2] fun i : Fin l => x i) ∂pathLaw d := by
    have mF : Measurable fun y => F (fun i => limitAll d ι J y (w i)) := F.continuous.measurable.comp
      (Measurable.of_eval fun i => (measurable_pi_apply (w i)).comp (limitAll_measurable d))
    rw [Measure.integral_compProd (.of_bound mF.aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have part := splitLimit_part (k := k) hd D can ok T u (pathScore d x).1
    simp only [statisticMean, Sum.elim_inl, Matrix.cons_val_zero]
    have mE : Measurable fun y : I → ℝ => G (Sum.elim (fun j => (Sum.elim ![(pathScore d x).1, (pathScore d x).2] fun i : Fin l => x i) j.2) y) := by
      refine G.continuous.measurable.comp (Measurable.of_eval fun j => ?_)
      rcases j with j | i
      · exact measurable_const
      · exact measurable_pi_apply i
    rw [part, integral_map (Measurable.of_eval fun i => measurable_pi_apply (u i)).aemeasurable mE.aestronglyMeasurable]
    change ∫ y, _ ∂(splitLimit d v a s k _ (pathScore d x).1 : Measure (J → ℝ)) = _
    refine integral_congr_ae (.of_forall fun y => congrArg F (funext fun i => ?_))
    simp only [ContinuousMap.coe_mk, hσ i]
    rcases σ i with ⟨c, j | j⟩ | j
    · fin_cases j
      · rfl
      · rfl
    · rfl
    · rfl
  rw [right]
  refine C.congr fun n => ?_
  rw [sub_add_cancel]
  refine integral_congr_ae (.of_forall fun ω => congrArg F (funext fun i => ?_))
  simp only [ContinuousMap.coe_mk, hσ i]
  rcases σ i with ⟨c, j | j⟩ | j <;> rfl

end SparseEdge.Prediction
