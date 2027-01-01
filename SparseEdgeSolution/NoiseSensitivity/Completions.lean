module

public import SparseEdgeSolution.NoiseSensitivity.Limits

@[expose] public section


/-! # Redrawn copies and completions -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (keep retention copiesLaw coupled experimentCopies scaled OwnView)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

variable {𝓔 : Family}
variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {D : Disks}

/-! ### The theorems -/

/-- The limit of the means of a test of several completions. -/
lemma completion_tests (C : Circle) (hd : 1 < d) (hz : Directions v z) (D : Disks)
    (hr : Critical r h) {θ : ℝ} (hθ : θ < 1 / 16)
    (early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ) {k : ℕ}
    {f : (Fin k → ℝ) × (Fin k → Γ → Window) → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (S : Set ((Fin k → ℝ) × (Fin k → Γ → Window)))
    (hS : ∀ n (G : Fin k → Graph n), (fun i => perronFluctuation d (G i), fun i => windows d C v z (G i)) ∈ S)
    (hS' : ∀ᵐ x ∂experimentCopies (ι := Fin k) (d : ℝ) v D (scaled d h),
      ((fun _ => x.1.1, limitWindows d C (pullLimit v x)) : (Fin k → ℝ) × (Fin k → Γ → Window)) ∈ S ∧
        ContinuousWithinAt f S (fun _ => x.1.1, limitWindows d C (pullLimit v x))) :
    Tendsto (fun n => ∫ ω, f (fun i => perronFluctuation d (union ω.1 (ω.2 i)),
        fun i => windows d C v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, f (fun _ => x.1.1, limitWindows d C (pullLimit v x)) ∂experimentCopies (ι := Fin k) (d : ℝ) v D (scaled d h))) := by
  obtain ⟨H, hH, tH, eH⟩ := exists_early hr hθ early d
  have T := (Prediction.critical_completions (by exact_mod_cast hd) (dirs hz) D (Fin k)).scores
    (fun j : (Fin k × Γ) × ℕ × Bool => j.1.2) (views v C (Fin k)) (fun j => j.1.1) (fun j => view_fits _ C _) H h hH tH
  have T' := T.continuous_comp (g := fun y => ((fun i => (y.1 i).1 : Fin k → ℝ), y.2)) (by fun_prop)
  let W (n : ℕ) (ω : Graph n × (Fin k → Graph n)) : (Fin k → ℝ) × (Fin k → Γ → Window) :=
    (fun i => perronFluctuation d (union ω.1 (ω.2 i)), fun i => windows d C v z (union ω.1 (ω.2 i)))
  let W' (x : Score × (Γ → Fin k → Stored)) : (Fin k → ℝ) × (Fin k → Γ → Window) :=
    (fun _ => x.1.1, limitWindows d C (pullLimit v x))
  have ind : IsInducing (Prod.map id traces : (Fin k → ℝ) × (Fin k → Γ → Window) → _) :=
    IsInducing.id.prodMap (inducing_traces (Fin k) Γ)
  have h1 (n : ℕ) (ω : Graph n × (Fin k → Graph n)) : ((fun i => Perron.perron d (Prediction.completion i ω),
      fun j : (Fin k × Γ) × ℕ × Bool => Prediction.observe d (fun n s => z s n) (fun j => j.1.2) (views v C (Fin k)) n
        (Prediction.completion j.1.1 ω) j) : (Fin k → ℝ) × _) = Prod.map id traces (W n ω) := by
    refine Prod.ext (funext fun i => ?_) (observe_traces hd hz C fun i => union ω.1 (ω.2 i))
    change Perron.perron d _ = _
    rw [Perron.perron, ← perron_eq]; rfl
  have h2 : ∀ᵐ x ∂experimentCopies (ι := Fin k) (d : ℝ) v D (scaled d h),
      ((fun _ => x.1.1, fun j => (views v C (Fin k) j).read d x.1.1 (x.2 j.1.2 j.1.1)) : (Fin k → ℝ) × _) =
        Prod.map id traces (W' x) := by
    filter_upwards [experiment_all_good v D k (scaled d h)] with x g
    exact Prod.ext rfl (limit_traces C g)
  have h3 (n : ℕ) (ω : Graph n × (Fin k → Graph n)) : W n ω ∈ S := hS n fun i => union ω.1 (ω.2 i)
  have res := law_within ind T' (W := W) (W' := W') (.of_forall fun n => .of_forall (h1 n)) h2 mf hB S
    (.of_forall fun n => .of_forall (h3 n)) hS'
  refine res.congr' ?_
  filter_upwards [eH, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d : ℝ)] with n a b
  rw [a, copies_eq hd (r n) k b]

theorem completion_limit (C : Circle) (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hr : Critical r h) {θ : ℝ} (hθ : θ < 1 / 16)
    (early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ) (k : ℕ)
    (F : ((Fin k → ℝ) × (Fin k → Γ → Window)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (fun i => perronFluctuation d (union ω.1 (ω.2 i)),
        fun i => windows d C v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, F (fun _ => x.1, limitWindows d C x) ∂limitLaw 𝓔 d v k h)) := by
  obtain ⟨D⟩ := disks_exist
  rw [limit_integral hd h𝓔 D (g := fun x => F (fun _ => x.1, limitWindows d C x))
    (F.continuous.measurable.comp (Measurable.prodMk (by fun_prop) (measurable_limitWindows d C)))]
  exact completion_tests C hd hz D hr hθ early F.continuous.measurable (fun x => F.norm_coe_le_norm x) univ
    (fun _ _ => mem_univ _) (.of_forall fun _ => ⟨mem_univ _, F.continuous.continuousAt.continuousWithinAt⟩)

omit [Fintype Γ] in
/-- The observations on the effective circle do not depend on the Perron eigenvalue. -/
lemma own_read {k : ℕ} (x : Score × (Γ → Fin k → Stored)) (a : ℝ) :
    (fun j : (Fin k × Γ) × ℕ × Bool => (views v .effective (Fin k) j).read d a (x.2 j.1.2 j.1.1)) =
      fun j => (views v .effective (Fin k) j).read d x.1.1 (x.2 j.1.2 j.1.1) := by
  have own (K : Field) (q : ℕ × Bool) (y : Stored) (a b : ℝ) : (view K .effective q).read d a y = (view K .effective q).read d b y := by
    obtain ⟨j, b⟩ := q
    cases b <;> cases K <;> rfl
  exact funext fun j => own _ _ _ _ _

theorem completion_limit_effective (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (hr : Critical r h) (k : ℕ)
    (F : (Fin k → Γ → Window) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (fun i => windows d .effective v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, F (limitWindows d .effective x) ∂limitLaw 𝓔 d v k h)) := by
  obtain ⟨D⟩ := disks_exist
  have N : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hH := when_tendsto (p := fun n : ℕ => (d : ℝ) / n) hr (.of_forall fun n => by positivity)
    (tendsto_const_nhds.div_atTop N)
  have T := (Prediction.critical_completions (by exact_mod_cast hd) (dirs hz) D (Fin k)).completions
    (fun j : (Fin k × Γ) × ℕ × Bool => j.1.2) (views v .effective (Fin k)) (fun j => j.1.1) (fun j => view_fits _ .effective _)
    (fun j => view_own _ _) _ h hH
  let G (n : ℕ) (ω : Graph n × (Fin k → Graph n)) (i : Fin k) : Graph n := Prediction.completion i ω
  have h1 (n : ℕ) (ω : Graph n × (Fin k → Graph n)) := observe_traces hd hz .effective (G n ω)
  have res := law_continuous (inducing_traces (Fin k) Γ) T
    (W := fun n ω i => windows d .effective v z (G n ω i)) (W' := fun x => limitWindows d .effective (pullLimit v x))
    (.of_forall fun n => .of_forall (h1 n)) ?_ F
  · rw [limit_integral hd h𝓔 D (g := fun x => F (limitWindows d .effective x))
      (F.continuous.measurable.comp (measurable_limitWindows d .effective))]
    refine res.congr' ?_
    filter_upwards [N.eventually_gt_atTop (d : ℝ)] with n b
    rw [copies_eq hd (r n) k b]
    rfl
  · filter_upwards [experiment_all_good v D k (scaled d h)] with x g
    exact (own_read x 0).trans (limit_traces .effective g)

/-- Marks to be kept and marks to be drawn again. -/
lemma map_not (r : unitInterval) (n : ℕ) : (randomGraph r n).map (fun M i j => !M i j) =
    SingularValues.bernoulliMatrix n (unitInterval.symm r) := by
  have one : (bernoulliMeasure true false r).map not = bernoulliMeasure true false (unitInterval.symm r) := by
    rw [map_bernoulliMeasure' _ _ .of_discrete]
    simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm]
    exact add_comm _ _
  rw [randomGraph, Measure.pi_map_pi (f := fun _ (y : Fin n → Bool) j => !y j) fun _ => Measurable.of_discrete.aemeasurable]
  refine congrArg Measure.pi (funext fun i => ?_)
  rw [Measure.pi_map_pi (f := fun _ => not) fun _ => Measurable.of_discrete.aemeasurable]
  exact congrArg Measure.pi (funext fun j => one)

/-- The library marks the entries to be drawn again, the statements mark those that are kept. -/
lemma marks_law (d : ℝ≥0) (r : unitInterval) (n : ℕ) :
    (randomGraph (edgeProb d n) n).prod (((randomGraph r n).map (fun M i j => !M i j)).prod (randomGraph (edgeProb d n) n)) =
      (redrawLaw d r n).map (Prod.map id (Prod.map (fun M i j => !M i j) id)) := by
  have a := Measure.map_prod_map (randomGraph r n) (randomGraph (edgeProb d n) n)
    (f := fun (M : Graph n) i j => !M i j) .of_discrete measurable_id
  have b := Measure.map_prod_map (randomGraph (edgeProb d n) n) ((randomGraph r n).prod (randomGraph (edgeProb d n) n))
    (g := Prod.map (fun (M : Graph n) i j => !M i j) id) measurable_id .of_discrete
  rw [Measure.map_id] at a b
  rw [a, b]; rfl

theorem redraw_limit (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (hr : Critical r h)
    (F : (Fin 2 → Γ → Window) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F ![windows d .effective v z ω.1, windows d .effective v z (redraw ω.1 ω.2.1 ω.2.2)]
        ∂redrawLaw d (r n) n) atTop
      (𝓝 (∫ x, F (limitWindows d .effective x) ∂limitLaw 𝓔 d v 2 h)) := by
  obtain ⟨D⟩ := disks_exist
  have hH := when_tendsto (p := fun _ => 0) hr (.of_forall fun n => le_rfl) tendsto_const_nhds
  have T := (Prediction.critical_refresh (by exact_mod_cast hd) (dirs hz) D).own
    (fun j : (Fin 2 × Γ) × ℕ × Bool => j.1.2) (views v .effective (Fin 2)) (fun j => j.1.1) (fun j => view_fits _ .effective _)
    (fun j => view_own _ _) _ h hH
  let G (n : ℕ) (ω : Graph n × Graph n × Graph n) (i : Fin 2) : Graph n := Prediction.refreshPair i ω
  have res := law_continuous (inducing_traces (Fin 2) Γ) T
    (W := fun n ω i => windows d .effective v z (G n ω i)) (W' := fun x => limitWindows d .effective (pullLimit v x)) ?_ ?_ F
  · rw [limit_integral hd h𝓔 D (g := fun x => F (limitWindows d .effective x))
      (F.continuous.measurable.comp (measurable_limitWindows d .effective))]
    refine res.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [retention_when hn, Prediction.refreshLaw, ← map_not]
    change ∫ ω, _ ∂((randomGraph (edgeProb d n) n).prod (((randomGraph (r n) n).map (fun M i j => !M i j)).prod
        (randomGraph (edgeProb d n) n))) = _
    rw [marks_law, integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω => congrArg F (funext fun i => ?_))
    fin_cases i
    · rfl
    · refine congrArg (windows d .effective v z) ?_
      funext i j
      change (if (!ω.2.1 i j) = true then ω.2.2 i j else ω.1 i j) = if ω.2.1 i j = true then ω.1 i j else ω.2.2 i j
      cases ω.2.1 i j <;> rfl
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact .of_forall fun ω => observe_traces hd hz .effective (G n ω)
  · filter_upwards [experiment_all_good v D 2 (scaled d h)] with x g
    exact (own_read x 0).trans (limit_traces .effective g)

end SparseEdge.NoiseSensitivity
