module

public import SparseEdgeSolution.NoiseSensitivity.Tests

@[expose] public section


/-! # Conditional means given the known graph -/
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
  {C : Circle} {Y : (Γ → Window) → ℝ} {g : (Γ × ℕ × Bool → ℝ) → ℝ}

/-! ### The limiting quantities -/

omit [Fintype Γ] in
lemma measurable_one (d : ℝ≥0) (C : Circle) {k : ℕ} (mY : Measurable Y) (i : Fin k) :
    Measurable fun x : ℝ × (Γ → Fin k → Window) => Y (limitWindows d C x i) :=
  mY.comp ((measurable_pi_apply (X := fun _ : Fin k => Γ → Window) i).comp (measurable_limitWindows d C))

lemma mean_eq (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (mY : Measurable Y) (e : ∀ w, g (trace w) = Y w) (p : ℝ) :
    limitMean 𝓔 d v C Y p = Prediction.forecast d v D Prod.fst (look v C) g p := by
  have m : AEMeasurable (fun x : Score × (Γ → Stored) =>
      ((x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s)) : ℝ × (Γ → Fin 1 → Window))) (experiment (d : ℝ) v D) :=
    measurable_fst.fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun s => aemeasurable_pi_iff.2 fun _ =>
      toWindow_measurable _ ((measurable_pi_apply s).comp measurable_snd)
        ((Measure.quasiMeasurePreserving_snd.ae (product_good v D)).mono fun _ g => g s))
  have mF : Measurable fun x : ℝ × (Γ → Fin 1 → Window) => Y (limitWindows d C (p, x.2) 0) :=
    (measurable_one d C mY 0).comp (g := fun x : ℝ × (Γ → Fin 1 → Window) => Y (limitWindows d C x 0))
      (f := fun x : ℝ × (Γ → Fin 1 → Window) => (p, x.2)) (measurable_const.prodMk measurable_snd)
  rw [limitMean, limitLaw_one hd h𝓔 D, integral_map m mF.aestronglyMeasurable]
  have a : (fun x : Score × (Γ → Stored) => Y (limitWindows d C
      ((p, fun s _ => toWindow (fieldAt (v s)) (x.2 s)) : ℝ × (Γ → Fin 1 → Window)) 0)) =
      fun x => Y (seen d C v p x.2) := funext fun x => congrArg Y (funext fun s => limit_place d C _ 0 s)
  rw [a, integral_fun_snd (f := fun y => Y (seen d C v p y))]
  simp only [probReal_univ, one_smul]
  refine integral_congr_ae ?_
  filter_upwards [product_good v D] with y hy
  rw [read_trace C hy, e]

omit [Fintype Γ] in
/-- Readings are measurable in the score and the windows. -/
lemma reads_measurable {E J : Type} [MeasurableSpace E] (a : J → Γ) (f : J → ℝ × E → ℝ) (m : ∀ j, Measurable (f j)) :
    Measurable fun (x : ℝ × (Γ → E)) j => f j (x.1, x.2 (a j)) :=
  Measurable.of_eval fun j => (m j).comp (measurable_fst.prodMk ((measurable_pi_apply (a j)).comp measurable_snd))

/-- The mean of a test is a measurable function of the score. -/
lemma forecast_measurable (mg : Measurable g) : Measurable (Prediction.forecast (d : ℝ) v D Prod.fst (look v C) g) := by
  have m : Measurable fun x : ℝ × (Γ → Stored) => Prediction.readAll d Prod.fst (look v C) x.1 x.2 :=
    reads_measurable Prod.fst (fun j (x : ℝ × Stored) => (look v C j).read d x.1 x.2) fun j => (look v C j).measurable d
  exact ((mg.comp m).stronglyMeasurable.integral_prod_right' (ν := product v D)).measurable

lemma covariance_eq (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (mY : Measurable Y) (mg : Measurable g)
    (e : ∀ w, g (trace w) = Y w) (h : ℝ≥0∞) :
    covariance 𝓔 d v C Y h = Prediction.overlap d v D Prod.fst (look v C) g h := by
  have q : limitMean 𝓔 d v C Y = Prediction.forecast d v D Prod.fst (look v C) g :=
    funext fun p => mean_eq hd h𝓔 mY e p
  have mF : Measurable fun x : ℝ × (Γ → Fin 2 → Window) => ∏ i, (Y (limitWindows d C x i) -
      Prediction.forecast (d : ℝ) v D Prod.fst (look v C) g x.1) := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_one d C mY i).sub ((forecast_measurable mg).comp measurable_fst)
  rw [covariance, q, limit_integral hd h𝓔 D mF]
  refine integral_congr_ae ?_
  filter_upwards [experiment_all_good v D 2 (scaled d h)] with x hx
  refine Finset.prod_congr rfl fun i _ => ?_
  have : limitWindows d C (pullLimit v x) i = seen d C v x.1.1 fun s => x.2 s i :=
    funext fun s => limit_place d C _ i s
  rw [this, ← e, ← read_trace C fun s => hx s i]
  rfl

/-! ### The quantities of the graph -/

/-- The terms of the path sums of the statement and of the library agree. -/
lemma pathSum_term (d : ℝ≥0) (p : unitInterval) {n : ℕ} (B : Graph n) (k : ℕ) : (√n * (d : ℝ) ^ (k + 1))⁻¹ *
    ∑ x : Fin (k + 2) ↪ Fin n, ∏ l : Fin (k + 1), (adjacency B (x l.castSucc) (x l.succ) - p) =
      Walks.PathCoupling.coeff d p k B := by
  rw [Walks.PathCoupling.coeff, Walks.PathCoupling.scale]
  congr 1
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      have s := Real.mul_self_sqrt this.le
      have s0 := Real.sqrt_pos.2 this
      nth_rw 3 [← s]
      rw [mul_assoc, div_mul_eq_div_div, div_self s0.ne', one_div]
  · rw [Walks.simpleTotal, Finset.sum_subtype (p := Function.Injective) _ (by simp),
      ← (Equiv.subtypeInjectiveEquivEmbedding (Fin (k + 2)) (Fin n)).sum_comp]
    rfl

lemma pathSum_eq (d : ℝ≥0) (p : unitInterval) {n : ℕ} (B : Graph n) : pathSum d p B = Walks.PathCoupling.Z d p B :=
  Finset.sum_congr rfl fun k _ => pathSum_term d p B k

lemma keep_zero (hd : 1 < d) {n : ℕ} (hn : (d : ℝ) < n) : keep d 0 n = edgeProb d n := by
  have a := keep_when (zero_lt_one.trans hd) hn 1
  have b : when (d / n) ((1 : unitInterval) : ℝ) n = 0 := by simp [when, lag]
  rwa [b, one_mul] at a

lemma residual_eq (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) (L : Lift 𝓔 d v z C D Y g)
    (mY : Measurable Y) {n : ℕ} (hn : (d : ℝ) < n) (A : Graph n) :
    residual 𝓔 d v C Y z A = Prediction.residual d v (fun n s => z s n) D Prod.fst (look v C) g n A := by
  rw [residual, Prediction.residual, Prediction.pathSum, keep_zero hd hn, pathSum_eq, mean_eq hd h𝓔 mY L.eq,
    observe_trace hd hz, L.eq]

lemma conditionalMean_eq (hd : 1 < d) (r : unitInterval) {n : ℕ} (hn : (d : ℝ) < n) (f : Graph n → ℝ) (B : Graph n) :
    conditionalMean d r f B = Prediction.condMean d (when (d / n) r n) n f B := by
  have d0 := zero_lt_one.trans hd
  rw [Prediction.condMean, keep_when d0 hn]
  have := fresh_when d0 hn r
  exact (congrArg (fun p => ∫ E, f (union B E) ∂SingularValues.bernoulliMatrix n p) this).symm

lemma path_eq (d0 : 0 < d) {n : ℕ} (hn : (d : ℝ) < n) (r : unitInterval) (B : Graph n) :
    pathSum d (r * edgeProb d n) B = Prediction.pathSum d (when (d / n) r n) n B := by
  rw [Prediction.pathSum, keep_when d0 hn r, ← pathSum_eq]; rfl

lemma large (d : ℝ≥0) : ∀ᶠ n : ℕ in atTop, (d : ℝ) < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _

lemma whens (hr : Critical r h) (d : ℝ≥0) : Tendsto (fun n : ℕ => when (d / n) (r n) n) atTop (𝓝 h) :=
  when_tendsto hr (.of_forall fun n => by positivity) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- If `r_n → 1`, the times are small against `√n`. -/
lemma slow_times {r : ℕ → unitInterval} {p : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => when (p n) (r n) n / ENNReal.ofReal √(n : ℝ)) atTop (𝓝 0) := by
  have one : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) := (continuous_subtype_val.tendsto _).comp hr
  have a : Tendsto (fun n : ℕ => Real.log (1 + (1 - (r n : ℝ)) / (r n * (1 - p n)))) atTop (𝓝 0) := by
    have b := (one.const_sub 1).div (one.mul (hp.const_sub 1)) (by norm_num)
    have c := (b.const_add 1).log (by norm_num)
    simpa using c
  refine (by simpa using ENNReal.tendsto_ofReal a : Tendsto _ atTop (𝓝 (0 : ℝ≥0∞))).congr' ?_
  filter_upwards [one.eventually_const_lt one_half_lt_one, eventually_gt_atTop 0] with n r0 n0
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n0)
  rw [when, ite_eq_right (by linarith), ← ENNReal.ofReal_div_of_pos s0, lag, mul_div_cancel_left₀ _ s0.ne']

/-! ### The theorems -/

theorem conditional_mean_lost (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r ∞) (unit : C = .unit → Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ B, (conditionalMean d (r n) (fun A => Y (windows d C v z A)) B -
        limitMean 𝓔 d v C Y (pathSum d (r n * edgeProb d n) B)) ^ 2 ∂randomGraph (r n * edgeProb d n) n)
      atTop (𝓝 0) := by
  obtain ⟨D⟩ := disks_exist
  obtain ⟨g, L⟩ := exists_lift hd hz h𝓔 hY D
  have mean := mean_eq (D := D) (v := v) (C := C) hd h𝓔 hY.measurable L.eq
  have d0 := zero_lt_one.trans hd
  cases C with
  | effective =>
    refine (L.forecast.own (fun j => view_own _ _) _ (whens hr d)).congr' ?_
    filter_upwards [large d] with n hn
    rw [keep_when d0 hn]
    refine integral_congr_ae (.of_forall fun B => ?_)
    beta_reduce
    rw [conditionalMean_eq hd _ hn, ← mean]
    simp only [observe_trace hd hz, L.eq]
    rfl
  | unit =>
    have small := slow_times (unit rfl) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0))
    refine (L.forecast.mean _ (whens hr d) small).congr' ?_
    filter_upwards [large d] with n hn
    have k := keep_when d0 hn (r n)
    have e := path_eq d0 hn (r n)
    rw [k]
    refine integral_congr_ae (.of_forall fun B => ?_)
    beta_reduce
    rw [conditionalMean_eq hd _ hn, mean, e]
    simp only [observe_trace hd hz, L.eq]

theorem conditional_mean_critical (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) (hr : Critical r h) :
    Tendsto (fun n => ∫ A, residual 𝓔 d v C Y z A ^ 2 ∂randomGraph (edgeProb d n) n) atTop
      (𝓝 (covariance 𝓔 d v C Y 0)) ∧
    Tendsto (fun n => ∫ B, conditionalMean d (r n) (residual 𝓔 d v C Y z) B ^ 2
      ∂randomGraph (r n * edgeProb d n) n) atTop (𝓝 (covariance 𝓔 d v C Y h)) ∧
    covariance 𝓔 d v C Y ∞ = 0 ∧
    (0 < covariance 𝓔 d v C Y 0 → h ≠ 0 → h ≠ ∞ →
      0 < covariance 𝓔 d v C Y h ∧ covariance 𝓔 d v C Y h < covariance 𝓔 d v C Y 0) := by
  obtain ⟨D⟩ := disks_exist
  obtain ⟨g, L⟩ := exists_lift hd hz h𝓔 hY D
  have cov := covariance_eq (D := D) (v := v) (C := C) hd h𝓔 hY.measurable L.measurable L.eq
  have d0 := zero_lt_one.trans hd
  have second {r : ℕ → unitInterval} {h : ℝ≥0∞} (hr : Critical r h) :
      Tendsto (fun n => ∫ B, conditionalMean d (r n) (residual 𝓔 d v C Y z) B ^ 2
        ∂randomGraph (r n * edgeProb d n) n) atTop (𝓝 (covariance 𝓔 d v C Y h)) := by
    rw [cov]
    refine ((L.forecast.norm _ h (whens hr d)).1).congr' ?_
    filter_upwards [large d] with n hn
    rw [keep_when d0 hn]
    refine integral_congr_ae (.of_forall fun B => ?_)
    beta_reduce
    rw [conditionalMean_eq hd _ hn, funext (residual_eq hd hz h𝓔 L hY.measurable hn)]
  have zero : Prediction.overlap d v D Prod.fst (look v C) g 0 = Prediction.spread d v D Prod.fst (look v C) g := by
    obtain ⟨σ, _, _, _, m, l⟩ := L.forecast.degree
    rw [← l 0 ENNReal.zero_ne_top, ← m]
    simp [measureReal_def]
    rfl
  refine ⟨?_, second hr, by rw [cov]; exact L.forecast.infinite, fun a b c => ?_⟩
  · have one : Critical (fun _ => 1) 0 := by simp [Critical]
    refine (second one).congr fun n => ?_
    rw [one_mul]
    refine integral_congr_ae (.of_forall fun B => ?_)
    beta_reduce
    congr 1
    have : missingProb (edgeProb d n) 1 = 0 := Subtype.ext (by simp [missingProb])
    have empty : randomGraph 0 n = Measure.dirac fun _ _ => false := by
      have p (A : Type) (x : A) [MeasurableSpace A] : (Measure.pi fun _ : Fin n => Measure.dirac x) = Measure.dirac fun _ => x :=
        (Measure.pi_eq fun s hs => by
          rw [Measure.dirac_apply' _ (.univ_pi hs)]
          simp only [Measure.dirac_apply' _ (hs _)]
          by_cases c : ∀ i, x ∈ s i
          · simp [indicator, c]
          · obtain ⟨i, hi⟩ := not_forall.1 c
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), indicator_of_notMem]
            exact fun k => hi (k i (mem_univ _)))
      simp only [randomGraph, bernoulliMeasure_zero, p]
    rw [conditionalMean, this, empty, integral_dirac]
    exact congrArg _ (funext fun i => funext fun j => by simp [union])
  · rw [cov, cov, zero] at *
    exact L.forecast.strict a h b c

end SparseEdge.NoiseSensitivity
