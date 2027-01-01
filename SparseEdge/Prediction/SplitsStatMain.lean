module

public import SparseEdge.Prediction.SplitsStatRoot

@[expose] public section


/-! # Successive splits: from the counts to all statistics

The hypotheses are `SplitCanonical` for the two symmetry classes and `SplitGraph` at one sequence of sizes. They give all
five statements of `Splits` (`splits_of_agreement`). The first four are properties of the limiting law `splitLimit`, and the
last one is the convergence of the completions together with the graph at the root (`rooted_limit`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Limit Eigen Perron

variable {Γ ι : Type} [Fintype Γ] [Fintype ι] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {m : ℕ → ℕ}

/-- The last statement of `Splits`. -/
private lemma rooted_mean (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks) (size : Sized d m)
    (can : ∀ r, SplitCanonical (symmetry (v r)) ι) (same : SplitGraph d v z ι m) {J : Type} [Countable J] {a : J → Γ}
    {s : J → Statistic} {k : J → ι} (ok : ∀ j, (s j).Fits (v (a j))) {h : ℕ → ι → ι → ℝ≥0∞} {H : ι → ι → ℝ≥0∞}
    (split : ∀ n, SplitTimes (h n)) (lim : Tendsto h atTop (𝓝 H)) (le : ∀ n i j, h n i j ≤ ENNReal.ofReal (time n))
    (F : (Score × (ℕ → ℝ)) × (ι → Score × (ℕ → ℝ)) × (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, F (rootPaths d n x.1, fun i => leafPaths d n (rootedCopy i x),
      fun j => (s j).graph d z (a j) n (rootedCopy (k j) x)) ∂rootedLaw d (h n) n) atTop
      (𝓝 (∫ x, ∫ y, F ((pathScore d x, x), fun _ => (pathScore d x, x), y)
        ∂(splitLimit d v a s k (fun i j => scaled d (H i j)) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d)) := by
  let P (y : Fin 2 ⊕ ℕ → ℝ) : Score × (ℕ → ℝ) := ((y (.inl 0), y (.inl 1)), fun j => y (.inr j))
  have cP : Continuous P := by fun_prop
  rcases isEmpty_or_nonempty ι with e | e
  · -- without completions there are no statistics
    have eJ : IsEmpty J := ⟨fun j => e.false (k j)⟩
    let G (y : Fin 2 ⊕ ℕ → ℝ) : (Score × (ℕ → ℝ)) × (ι → Score × (ℕ → ℝ)) × (J → ℝ) := (P y, isEmptyElim, isEmptyElim)
    have cG : Continuous G := cP.prodMk continuous_const
    have r := root_all hd
    have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ r.forall_aemeasurable r.aemeasurable_limit).1 r
      (F.compContinuous ⟨G, cG⟩)
    have right (x : ℕ → ℝ) : ∫ y, F ((pathScore d x, x), fun _ => (pathScore d x, x), y)
        ∂(splitLimit d v a s k (fun i j => scaled d (H i j)) (pathScore d x).1 : Measure (J → ℝ)) =
        F (G (numbersLimit d x)) := by
      have c (y : J → ℝ) : F ((pathScore d x, x), fun _ => (pathScore d x, x), y) = F (G (numbersLimit d x)) :=
        congrArg F (Prod.ext rfl (Subsingleton.elim _ _))
      simp only [c, integral_const, probReal_univ, one_smul]
    simp only [right]
    refine t.congr fun n => ?_
    have f := (measurePreserving_fst (μ := bernoulliMatrix n (keep d (ENNReal.ofReal (time n)) n))
      (ν := splitsFrom d (ENNReal.ofReal (time n)) (h n) n))
    have q := integral_map (μ := rootedLaw d (h n) n) f.aemeasurable
      (f := fun A => F (G (rootAll d n A))) Measurable.of_discrete.aestronglyMeasurable
    rw [rootedLaw, f.map_eq] at q
    refine q.trans (integral_congr_ae (.of_forall fun x => congrArg F (Prod.ext rfl (Subsingleton.elim _ _))))
  have T : SplitTimes fun i j => scaled d (H i j) :=
    .limit (splitTime_split split) (splitTime_spec hd size split lim le).1
  have meas := splitLimit_measurable (k := k) hd D can ok T
  have t := rooted_limit hd dir D size can same split lim le ok meas
  let G (y : (Fin 2 ⊕ ℕ) ⊕ ((ι × (Fin 2 ⊕ ℕ)) ⊕ J) → ℝ) : (Score × (ℕ → ℝ)) × (ι → Score × (ℕ → ℝ)) × (J → ℝ) :=
    (P fun j => y (.inl j), fun i => P fun j => y (.inr (.inl (i, j))), fun j => y (.inr (.inr j)))
  have cG : Continuous G := by fun_prop
  have w := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ t.forall_aemeasurable t.aemeasurable_limit).1 t
    (F.compContinuous ⟨G, cG⟩)
  have g (x : ℕ → ℝ) (y : J → ℝ) : G (Sum.elim (numbersLimit d x) (limitAll d ι J (x, y))) =
      ((pathScore d x, x), fun _ => (pathScore d x, x), y) := rfl
  have mF := (F.compContinuous ⟨G, cG⟩).continuous.measurable.comp_aemeasurable t.aemeasurable_limit
  have i := Measure.integral_compProd (Integrable.of_bound mF.aestronglyMeasurable ‖F‖
    (.of_forall fun _ => F.norm_coe_le_norm _))
  exact (i ▸ w :)

/-- **From the counts to all statistics.** If the Gaussian copies of two sizes have the same counts, and so do the
completions and the model for one sequence of sizes m ~ T²/c, then all statements on successive splits hold. -/
theorem splits_of_agreement (hd : 1 < (d:ℝ)) (dir : Directions v z) (D : Disks)
    (can : ∀ N : Noise, N = complexNoise ∨ N = realNoise → SplitCanonical N ι) (size : Sized d m)
    (same : SplitGraph d v z ι m) : Splits (ι := ι) d v z D := by
  have can (r : Γ) := can _ (Limit.symmetry_cases (v r))
  exact ⟨fun a s k ok m t τ p q hm ht lt lp => ⟨split_reads hd D can ok hm ht lt lp, splitLimit_moving hd D can ok ht lt lp⟩,
    fun τ H => split_windows hd D can H, fun τ t self off J _ a q k ok p => split_common hd D can self off ok p,
    fun τ H S far J _ a s k ok p => split_independent hd D can H far ok p,
    fun a s k ok h H split lim le F => rooted_mean hd dir D size can same ok split lim le F⟩

end SparseEdge.Prediction
