module

public import SparseEdgeSolution.NoiseSensitivity.ConditionalMeans

@[expose] public section


/-! # The degrees of the residual and the law of the conditional mean -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (component character degreeLaw)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

variable {𝓔 : Family}
variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {D : Disks}
  {C : Circle} {Y : (Γ → Window) → ℝ} {g : (Γ × ℕ × Bool → ℝ) → ℝ}

/-! ### Degrees -/

lemma degree_mass (hd : 1 < d) {n : ℕ} (hn : (d : ℝ) < n) (k : ℕ) (f : Graph n → ℝ) :
    ∫ A, component d n k f A ^ 2 ∂graphLaw d n = degreeMass (edgeProb d n) f k := by
  classical
  have o := Prediction.character_orthonormal (d := d) (zero_lt_one.trans hd) hn
  obtain ⟨w, hw⟩ : ∃ w : Finset (Fin n × Fin n) → ℝ, w = fun S => ∫ B, f B * character (edgeProb d n) S B ∂graphLaw d n :=
    ⟨_, rfl⟩
  have a : (fun A => component d n k f A ^ 2) = fun A => ∑ S : Finset (Fin n × Fin n) with S.card = k,
      ∑ T : Finset (Fin n × Fin n) with T.card = k, w S * w T * (character (edgeProb d n) S A * character (edgeProb d n) T A) := by
    funext A
    have : component d n k f A = ∑ S : Finset (Fin n × Fin n) with S.card = k, w S * character (edgeProb d n) S A := by
      rw [hw]; rfl
    rw [this, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => mul_mul_mul_comm _ _ _ _
  rw [a]
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [integral_finsetSum _ fun _ _ => .of_finite, Finset.sum_eq_single S]
  · rw [integral_const_mul, show (∫ A, character (edgeProb d n) S A * character (edgeProb d n) S A ∂graphLaw d n) = 1 from
      (o S S).trans (ite_eq_left rfl), mul_one, ← sq, hw]
    rfl
  · intro T _ ne
    rw [integral_const_mul, show (∫ A, character (edgeProb d n) S A * character (edgeProb d n) T A ∂graphLaw d n) = 0 from
      (o S T).trans (ite_eq_right ne.symm), mul_zero]
  · exact fun c => (c hS).elim

theorem degree_law (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) :
    ∃ σ : FiniteMeasure ℝ≥0∞, σ {0} = 0 ∧ σ {∞} = 0 ∧
      (∀ F : ℝ≥0∞ →ᵇ ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n ^ 2 + 1),
        degreeMass (edgeProb d n) (residual 𝓔 d v C Y z (n := n)) k * F (ENNReal.ofReal (k / √n)))
          atTop (𝓝 (∫ x, F x ∂(σ : Measure ℝ≥0∞)))) ∧
      ∀ h : ℝ≥0, ∫ x, Real.exp (-(h * x.toReal)) ∂(σ : Measure ℝ≥0∞) = covariance 𝓔 d v C Y h := by
  obtain ⟨D⟩ := disks_exist
  obtain ⟨g, L⟩ := exists_lift hd hz h𝓔 hY D
  obtain ⟨σ, t, s0, s1, _, l⟩ := L.forecast.degree
  refine ⟨σ, s0, s1, fun F => ?_, fun h => ?_⟩
  · refine ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 t) F).congr' ?_
    filter_upwards [large d] with n hn
    rw [Prediction.degreeLaw_mean]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [degree_mass hd hn, ← funext (residual_eq hd hz h𝓔 L hY.measurable hn)]
  · rw [covariance_eq (D := D) hd h𝓔 hY.measurable L.measurable L.eq, ← l h ENNReal.coe_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-! ### Moments -/

instance (p : unitInterval) (n : ℕ) : IsProbabilityMeasure (randomGraph p n) := by unfold randomGraph; infer_instance

/-- The moments of the conditional mean are means over several completions. -/
lemma conditionalMean_moment (d : ℝ≥0) (r : unitInterval) {n : ℕ} (f : Graph n → ℝ) (k : ℕ) :
    ∫ B, conditionalMean d r f B ^ k ∂randomGraph (r * edgeProb d n) n =
      ∫ ω, ∏ i, f (union ω.1 (ω.2 i)) ∂completionLaw d r k n := by
  rw [completionLaw, integral_prod _ .of_finite]
  refine integral_congr_ae (.of_forall fun B => ?_)
  beta_reduce
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => fun E => f (union B E))]
  simp [conditionalMean]

/-- A local statistic is continuous at the limiting windows of each copy. -/
lemma copy_continuous (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (hY : IsLocalStatistic 𝓔 d v C Y) (D : Disks) (k : ℕ)
    (h : ℝ≥0∞) (i : Fin k) : ∀ᵐ x ∂Prediction.experimentCopies (ι := Fin k) (d : ℝ) v D (Prediction.scaled d h),
      ContinuousWithinAt Y (pointed v) (limitWindows d C (pullLimit v x) i) := by
  have one (N : Noise) (K : Field) (e : N = K.noise) (τ : ℝ≥0∞) :
      AEMeasurable (fun (y : Fin k → Stored) (_ : Fin 1) => toWindow K (y i)) (Prediction.coupled N D (Fin k) τ : Measure (Fin k → Stored)) ∧
      (𝓔 1 K 0 : Measure (Fin 1 → Window)) =
        (Prediction.coupled N D (Fin k) τ : Measure (Fin k → Stored)).map fun y _ => toWindow K (y i) := by
    subst e
    have g := coupled_good K D (Fin k) τ
    have m := toWindow_measurable K (measurable_pi_apply i) (g.mono fun _ h => h i)
    refine ⟨aemeasurable_pi_iff.2 fun _ => m, ?_⟩
    have c : Measurable fun (w : Window) (_ : Fin 1) => w := measurable_pi_iff.2 fun _ => measurable_id
    have a := (critLaw_marginal K D (Fin 1) 0 0).trans (critLaw_marginal K D (Fin k) τ i).symm
    rw [← family_eq h𝓔] at a
    have b := congrArg (Measure.map fun (w : Window) (_ : Fin 1) => w) a
    rw [Measure.map_map c (measurable_pi_apply 0)] at b
    have j : ((fun (w : Window) (_ : Fin 1) => w) ∘ fun x : Fin 1 → Window => x 0) = id := by
      funext x i; rw [Subsingleton.elim i 0]; rfl
    rw [j, Measure.map_id] at b
    rw [b]
    change (((Prediction.coupled K.noise D (Fin k) τ : Measure (Fin k → Stored)).map (pull K (Fin k))).map _).map _ = _
    rw [Measure.map_map c (measurable_pi_apply i),
      AEMeasurable.map_map_of_aemeasurable (c.comp (measurable_pi_apply i)).aemeasurable (pull_measurable g)]
    rfl
  have c := hY.continuous
  rw [limitLaw_image hd 1 0 (fun s => (one _ _ (symmetry_eq _) (Prediction.scaled d h)).1) fun s => by
    rw [ENNReal.zero_div]; exact (one _ _ (symmetry_eq _) (Prediction.scaled d h)).2] at c
  have m : AEMeasurable (fun x : Score × (Γ → Fin k → Stored) =>
      ((x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s i)) : ℝ × (Γ → Fin 1 → Window)))
      (Prediction.experimentCopies (ι := Fin k) (d : ℝ) v D (Prediction.scaled d h)) :=
    measurable_fst.fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun s => aemeasurable_pi_iff.2 fun _ =>
      toWindow_measurable _ ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp measurable_snd))
        ((experiment_all_good v D k _).mono fun _ g => g s i))
  filter_upwards [ae_of_ae_map m c] with x hx
  have e : limitWindows d C ((x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s i)) : ℝ × (Γ → Fin 1 → Window)) 0 =
      limitWindows d C (pullLimit v x) i := funext fun s => (limit_place d C _ 0 s).trans (limit_place d C (pullLimit v x) i s).symm
  rw [e] at hx
  exact hx

/-- The means of products of a local statistic over several completions converge. -/
lemma product_limit (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r h) (finite : h ≠ ∞) (k : ℕ) :
    Tendsto (fun n => ∫ ω, ∏ i, Y (windows d C v z (union ω.1 (ω.2 i))) ∂completionLaw d (r n) k n) atTop
      (𝓝 (∫ x, ∏ i, Y (limitWindows d C x i) ∂limitLaw 𝓔 d v k h)) := by
  obtain ⟨D⟩ := disks_exist
  obtain ⟨B, hB⟩ := hY.bounded
  have early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
    have a := hr.eventually_lt_const (ENNReal.lt_add_right finite one_ne_zero)
    have b := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (h + 1).toReal
    filter_upwards [a, b] with n a b
    exact ((ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 a.le).trans b
  have mY (i : Fin k) : Measurable fun w : (Fin k → ℝ) × (Fin k → Γ → Window) => Y (w.2 i) :=
    hY.measurable.comp ((measurable_pi_apply (X := fun _ : Fin k => Γ → Window) i).comp measurable_snd)
  rw [limit_integral hd h𝓔 D (Finset.measurable_fun_prod _ fun i _ => measurable_one d C hY.measurable i)]
  refine completion_tests C hd hz D hr (θ := 1 / 32) (by norm_num) early (f := fun w => ∏ i, Y (w.2 i)) (B := B ^ k)
    (Finset.measurable_fun_prod _ fun i _ => mY i) (fun x => ?_) {w | ∀ i, w.2 i ∈ pointed v} (fun n G i => graph_pointed C _) ?_
  · rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (g := fun _ => B) (fun _ _ => abs_nonneg _) fun i _ => hB _).trans (by simp)
  · filter_upwards [ae_all_iff.2 fun i => copy_continuous hd h𝓔 hY D k h i, experiment_all_good v D k (Prediction.scaled d h)]
      with x hx g
    refine ⟨fun i s => ?_, ?_⟩
    · rw [limit_place]; exact place_mem (toWindow_mem (g s i)) d C _
    · refine tendsto_finsetProd _ fun i _ => ?_
      refine (hx i).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hw i

lemma conditionalMean_bound (d : ℝ≥0) (r : unitInterval) {n : ℕ} {f : Graph n → ℝ} {B : ℝ} (hf : ∀ A, |f A| ≤ B) (G : Graph n) :
    |conditionalMean d r f G| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := randomGraph (missingProb (edgeProb d n) r) n)
    (f := fun E => f (union G E)) (.of_forall fun E => hf _)
  simpa [conditionalMean] using this

theorem conditional_mean_law (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r h) (finite : h ≠ ∞) :
    ∃ π : ProbabilityMeasure ℝ, (∀ π' : ProbabilityMeasure ℝ, π' = π ↔ ∀ k : ℕ,
        Integrable (· ^ k) (π' : Measure ℝ) ∧ ∫ y, y ^ k ∂(π' : Measure ℝ) =
          ∫ x, ∏ i, Y (limitWindows d C x i) ∂limitLaw 𝓔 d v k h) ∧
      ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ B, F (conditionalMean d (r n) (fun A => Y (windows d C v z A)) B)
        ∂randomGraph (r n * edgeProb d n) n) atTop (𝓝 (∫ y, F y ∂(π : Measure ℝ))) := by
  obtain ⟨B, hB⟩ := hY.bounded
  let M (k : ℕ) : ℝ := ∫ x, ∏ i, Y (limitWindows d C x i) ∂limitLaw 𝓔 d v k h
  obtain ⟨μ, hμ, uni, lim⟩ := Prediction.law_of_moments (K := Unit) (C := B) (m := fun e => M (e ()))
    (P := fun n => randomGraph (r n * edgeProb d n) n)
    (X := fun n G _ => conditionalMean d (r n) (fun A => Y (windows d C v z A)) G)
    (fun n => .of_discrete) (fun n G _ => conditionalMean_bound d (r n) (fun A => hB _) G) fun e => by
      simp only [Finset.univ_unique, Finset.prod_singleton, conditionalMean_moment]
      exact product_limit hd hz h𝓔 hY hr finite _
  have m1 : Measurable fun y : Unit → ℝ => y () := measurable_pi_apply ()
  have m2 : Measurable fun (y : ℝ) (_ : Unit) => y := measurable_pi_iff.2 fun _ => measurable_id
  let π : ProbabilityMeasure ℝ := μ.map (fun y : Unit → ℝ => y ())
  have eπ : (π : Measure ℝ) = (μ : Measure (Unit → ℝ)).map fun y => y () := rfl
  refine ⟨π, fun π' => ⟨?_, fun hm => ?_⟩, fun F => ?_⟩
  · rintro rfl k
    have := hμ fun _ => k
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    have c : Continuous fun y : ℝ => y ^ k := by fun_prop
    rw [eπ, integral_map m1.aemeasurable c.aestronglyMeasurable,
      integrable_map_measure c.aestronglyMeasurable m1.aemeasurable]
    exact this
  · let ν : ProbabilityMeasure (Unit → ℝ) := π'.map (fun (y : ℝ) (_ : Unit) => y)
    have eν : (ν : Measure (Unit → ℝ)) = (π' : Measure ℝ).map fun y _ => y := rfl
    have := uni ν fun e => by
      have c : Continuous fun y : Unit → ℝ => ∏ k, y k ^ e k := by fun_prop
      rw [eν, integral_map m2.aemeasurable c.aestronglyMeasurable,
        integrable_map_measure c.aestronglyMeasurable m2.aemeasurable]
      simpa [Function.comp_def] using hm (e ())
    have e : (π' : Measure ℝ) = (π : Measure ℝ) := by
      rw [eπ, ← this, eν, Measure.map_map m1 m2]
      exact Measure.map_id.symm
    exact Subtype.ext e
  · have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ lim.forall_aemeasurable lim.aemeasurable_limit).1 lim
      (F.compContinuous ⟨fun y => y (), by fun_prop⟩)
    rw [eπ, integral_map m1.aemeasurable F.continuous.aestronglyMeasurable]
    exact t

end SparseEdge.NoiseSensitivity
