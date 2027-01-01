module

public import SparseEdgeSolution.NoiseSensitivity.Stable
public import SparseEdge.Prediction.RefreshFixed

@[expose] public section


/-! # The effective edge after a fixed fraction of the edges is replaced

The path sums of a graph and of its redrawn copy converge to a Gaussian pair, and each of them is close to the fluctuation of
the Perron eigenvalue of its graph. The covariance of the paths with `k` steps is `r^k d^(-k)`, and the sum over `k`
gives the correlation `r(d-1)/(d-r)`. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge.Prediction SparseEdge.SingularValues SparseEdge.MicroLaw SparseEdge.MicroLaw.Drift SparseEdge.Assembly
open SparseEdge.Perron (perron)

variable {d : ℝ≥0}

/-- The refreshed graph has the law of the graph. -/
lemma refresh_law (hd : 0 < d) {n : ℕ} (hn : (d : ℝ) < n) (r : unitInterval) :
    (refreshLaw d r n).map (fun ω => refresh ω.1 ω.2.1 ω.2.2) = graphLaw d n := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := refreshLaw d r n)
    (f := fun ω => refresh ω.1 ω.2.1 ω.2.2) Measurable.of_discrete.aemeasurable).2 inferInstance
  refine ext_mean fun f => ?_
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop), ← refresh_invariant (r := r) hd hn]
  have e := refresh_pairing (d := d) (r := r) (n := n) (fun _ => 1) f
  simpa only [one_mul] using e

/-- The Perron eigenvalue and the path sum agree in probability, for the graph itself. -/
lemma perron_weighted (hd : 1 < (d : ℝ)) :
    Tendsto (fun x : Σ n, Sample n => perron d x.2 - weighted d (fun _ => 1) x.1 x.2)
      (inProbability (graphLaw d) atTop) (𝓝 0) := by
  intro s hs
  have a := (perron_original hd fun _ => 0).neg
  rw [neg_zero] at a
  refine (a hs : Tendsto _ _ _).congr fun n => ?_
  change _ = (graphLaw d n).real {A | perron d A - weighted d (fun _ => 1) n A ∉ s}
  rw [graphLaw, ← Walks.PathCoupling.fst_map (SingularValues.edgeProb d n) 0, map_measureReal_apply measurable_fst (Set.toFinite _).measurableSet]
  congr 1
  ext ω
  simp only [weighted, one_mul, Set.mem_ofPred_eq, Set.mem_preimage, neg_sub]
  rfl

/-- The same for any graph that has this law when `n` is large. -/
lemma perron_pull {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hd : 1 < (d : ℝ)) (G : ∀ n, Ω n → Sample n) (mG : ∀ n, Measurable (G n))
    (law : ∀ᶠ n in atTop, (P n).map (G n) = graphLaw d n) :
    Tendsto (fun x : Σ n, Ω n => perron d (G x.1 x.2) - weighted d (fun _ => 1) x.1 (G x.1 x.2))
      (inProbability P atTop) (𝓝 0) := by
  intro s hs
  refine (perron_weighted hd hs : Tendsto _ _ _).congr' ?_
  filter_upwards [law] with n hn
  rw [← hn, map_measureReal_apply (mG n) (Set.toFinite _).measurableSet]
  rfl

/-- The three elementary sums. -/
lemma geometric {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∑' j : ℕ, x ^ (j + 1) = x / (1 - x) := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  rw [div_eq_inv_mul]

/-- **The Perron fluctuations before and after a refresh of a fixed fraction** converge to a Gaussian pair. -/
theorem refresh_perron (hd : 1 < (d : ℝ)) (r : unitInterval) :
    let v : ℝ := 1 / (d - 1)
    let ρ : ℝ := r * (d - 1) / (d - r)
    TendstoInDistribution (fun _ ω => (perron d ω.1, perron d (refresh ω.1 ω.2.1 ω.2.2))) atTop
      (fun g : ℝ × ℝ × ℝ => (√v * g.1, ρ * (√v * g.1) + √(1 - ρ ^ 2) * (√v * g.2.2))) (refreshLaw d r) normals := by
  intro v ρ
  have r0 := r.2.1
  have r1 := r.2.2
  have d0 : 0 < (d : ℝ) := by linarith
  have dr : 0 < (d : ℝ) - r := by linarith
  have v0 : 0 ≤ v := by have : 0 < (d : ℝ) - 1 := by linarith
                        positivity
  have ρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg r0 (by linarith)) dr.le
  have ρ1 : ρ ≤ 1 := (div_le_one dr).2 (by nlinarith)
  have sv : √v ^ 2 = v := Real.sq_sqrt v0
  have sρ : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have tv : ∑' j : ℕ, (1 : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (j + 1) = v := by
    simp only [one_pow, one_mul]
    rw [geometric (by positivity) (inv_lt_one_of_one_lt₀ hd)]
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    simp only [v]; field_simp
  have tc : ∑' j : ℕ, (1 : ℝ) * 1 * (r : ℝ) ^ (j + 1) * ((d : ℝ)⁻¹) ^ (j + 1) = √v * (ρ * √v) := by
    simp only [one_mul, ← mul_pow]
    rw [geometric (by positivity) (by rw [← div_eq_mul_inv, div_lt_one d0]; linarith),
      show √v * (ρ * √v) = ρ * √v ^ 2 by ring, sv]
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    have := dr.ne'
    simp only [v, ρ]; field_simp
  have T := refresh_sums hd r (a := fun _ => 1) (b := fun _ => 1) (M := 1) (by simp) (by simp)
    (α := √v) (β := 0) (α' := ρ * √v) (β' := √(1 - ρ ^ 2) * √v) (by rw [tv, sv]; ring)
    (by rw [tv, mul_pow, mul_pow, sv, sρ]; ring) tc
  have T' : TendstoInDistribution (fun n (ω : Sample n × Sample n × Sample n) =>
      (weighted d (fun _ => 1) n ω.1, weighted d (fun _ => 1) n (refresh ω.1 ω.2.1 ω.2.2))) atTop
      (fun g : ℝ × ℝ × ℝ => (√v * g.1, ρ * (√v * g.1) + √(1 - ρ ^ 2) * (√v * g.2.2))) (refreshLaw d r) normals := by
    convert T using 2 with g
    exact Prod.ext (by simp) (by simp only []; ring)
  refine law_change T' (fun _ => .of_discrete) (fun _ => .of_discrete) (by fun_prop) ?_
  have p1 := perron_pull (P := refreshLaw d r) hd (fun n ω => ω.1) (fun _ => .of_discrete) (.of_forall fun _ => by
    rw [refreshLaw, Measure.map_fst_prod]; simp)
  have p2 := perron_pull (P := refreshLaw d r) hd (fun n ω => refresh ω.1 ω.2.1 ω.2.2) (fun _ => .of_discrete) (by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d : ℝ)] with _ hn
    exact refresh_law (by exact_mod_cast d0) hn r)
  exact p1.prodMk_nhds p2

theorem edge_correlated (hd : 1 < d) (r : unitInterval) (F : ℝ × ℝ →ᵇ ℝ) :
    let ρ : ℝ := r * (d - 1) / (d - r)
    Tendsto (fun n => ∫ ω, F (perronFluctuation d ω.1, perronFluctuation d (redraw ω.1 ω.2.1 ω.2.2)) ∂redrawLaw d r n)
      atTop (𝓝 (∫ x, F (x.1, ρ * x.1 + √(1 - ρ ^ 2) * x.2)
        ∂(gaussianReal 0 (1 / (d - 1))).prod (gaussianReal 0 (1 / (d - 1))))) := by
  intro ρ
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have T := refresh_perron hd' r
  have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ T.forall_aemeasurable T.aemeasurable_limit).1 T F
  set v : ℝ≥0 := 1 / (d - 1) with hv
  have cv : (v : ℝ) = 1 / ((d : ℝ) - 1) := by rw [hv, NNReal.coe_div, NNReal.coe_sub hd.le]; simp
  have one : MeasurePreserving (fun g : ℝ => √(v : ℝ) * g) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg _ (NNReal.eq (Real.sq_sqrt v.2))
  have two : MeasurePreserving (fun g : ℝ × ℝ × ℝ => (√(v : ℝ) * g.1, √(v : ℝ) * g.2.2)) normals
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := one.prod (one.comp measurePreserving_snd)
  have lim : ∫ x, F (x.1, ρ * x.1 + √(1 - ρ ^ 2) * x.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 v) =
      ∫ g : ℝ × ℝ × ℝ, F (√(1 / ((d : ℝ) - 1)) * g.1,
        ρ * (√(1 / ((d : ℝ) - 1)) * g.1) + √(1 - ρ ^ 2) * (√(1 / ((d : ℝ) - 1)) * g.2.2)) ∂normals := by
    rw [← two.map_eq, integral_map two.aemeasurable (by fun_prop), cv]
  rw [lim]
  refine t.congr fun n => ?_
  have law : refreshLaw d r n = (redrawLaw d r n).map (Prod.map id (Prod.map (fun M i j => !M i j) id)) := by
    rw [← marks_law, map_not]; rfl
  rw [law, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e : refresh ω.1 (fun i j => !ω.2.1 i j) ω.2.2 = redraw ω.1 ω.2.1 ω.2.2 := by
    funext i j
    change (if (!ω.2.1 i j) = true then ω.2.2 i j else ω.1 i j) = if ω.2.1 i j = true then ω.1 i j else ω.2.2 i j
    cases ω.2.1 i j <;> rfl
  simp only [Prod.map, id, e, fluctuation_eq]


end SparseEdge.NoiseSensitivity
