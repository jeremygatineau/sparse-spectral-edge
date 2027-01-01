module

public import SparseEdgeSolution.NoiseSensitivity.Correlated

@[expose] public section


/-! # Local statistics after a fixed fraction of the edges is replaced

The library has the mean over a standard Gaussian variable and the path sums with the weights `r^k` one by one. In the
statement they are one path sum with `d/r` in place of `d` and one Gaussian law. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks

variable {𝓔 : Family} {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {C : Circle} {Y : (Γ → Window) → ℝ}

/-- The path sum with the weight `r^k` for the paths with `k` steps. -/
lemma pathSum_weighted (d : ℝ≥0) (r : unitInterval) {n : ℕ} (A : Graph n) :
    ∑ j ∈ Finset.range n, (r : ℝ) ^ (j + 1) * Prediction.pathCoord d n A j =
      pathSum (d / unitInterval.toNNReal r) (edgeProb d n) A := by
  have e (δ : ℝ≥0) (j : ℕ) : (√(n : ℝ) * (δ : ℝ) ^ (j + 1))⁻¹ = (√(n : ℝ))⁻¹ * ((δ : ℝ)⁻¹) ^ (j + 1) := by
    rw [mul_inv, inv_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Prediction.pathCoord, ← pathSum_term, e, e, ← mul_assoc]
  congr 1
  have c : ((d / unitInterval.toNNReal r : ℝ≥0) : ℝ)⁻¹ = r * (d : ℝ)⁻¹ := by
    rw [NNReal.coe_div, inv_div, div_eq_mul_inv]; rfl
  rw [c, mul_pow]; ring

/-- The variance that the weights leave. -/
lemma rest_variance (hd : 1 < (d : ℝ)) (r : unitInterval) :
    ∑' j : ℕ, (1 - (r : ℝ) ^ (2 * (j + 1))) * ((d : ℝ)⁻¹) ^ (j + 1) = 1 / ((d : ℝ) - 1) - r ^ 2 / (d - r ^ 2) := by
  have d0 : 0 < (d : ℝ) := by linarith
  have r2 : (r : ℝ) ^ 2 ≤ 1 := pow_le_one₀ r.2.1 r.2.2
  have x1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have y0 : 0 ≤ (r : ℝ) ^ 2 * (d : ℝ)⁻¹ := by positivity
  have y1 : (r : ℝ) ^ 2 * (d : ℝ)⁻¹ < 1 := (mul_le_of_le_one_left (by positivity) r2).trans_lt x1
  have s {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Summable fun j : ℕ => x ^ (j + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0 h1)
  have e (j : ℕ) : (1 - (r : ℝ) ^ (2 * (j + 1))) * ((d : ℝ)⁻¹) ^ (j + 1) =
      ((d : ℝ)⁻¹) ^ (j + 1) - ((r : ℝ) ^ 2 * (d : ℝ)⁻¹) ^ (j + 1) := by rw [mul_pow, ← pow_mul]; ring
  simp only [e]
  rw [(s (by positivity) x1).tsum_sub (s y0 y1), geometric (by positivity) x1, geometric y0 y1]
  have a : (d : ℝ) - 1 ≠ 0 := by linarith
  have b : (d : ℝ) - r ^ 2 ≠ 0 := by linarith
  congr 1
  · field_simp
  · field_simp

theorem fixed_fraction (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔)
    (hY : IsLocalStatistic 𝓔 d v C Y) {r : unitInterval} (hr : r < 1) :
    Tendsto (fun n => ∫ A, ((∫ x, Y (windows d C v z (redraw A x.1 x.2))
          ∂(randomGraph r n).prod (randomGraph (edgeProb d n) n)) -
        ∫ p, limitMean 𝓔 d v C Y p ∂gaussianReal (pathSum (d / unitInterval.toNNReal r) (edgeProb d n) A)
          (1 / ((d : ℝ) - 1) - r ^ 2 / (d - r ^ 2)).toNNReal) ^ 2 ∂randomGraph (edgeProb d n) n)
      atTop (𝓝 0) := by
  obtain ⟨D⟩ := disks_exist
  obtain ⟨g, L⟩ := exists_lift hd hz h𝓔 hY D
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have q : limitMean 𝓔 d v C Y = Prediction.forecast d v D Prod.fst (look v C) g :=
    funext fun p => mean_eq hd h𝓔 hY.measurable L.eq p
  have mQ : Measurable (limitMean 𝓔 d v C Y) := q ▸ forecast_measurable L.measurable
  refine (L.refresh r (by exact_mod_cast hr)).congr fun n => ?_
  refine integral_congr_ae (.of_forall fun A => ?_)
  have left : Prediction.refreshMean d r n (fun A => g (Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n A)) A =
      ∫ x, Y (windows d C v z (redraw A x.1 x.2)) ∂(randomGraph r n).prod (randomGraph (edgeProb d n) n) := by
    have a := Measure.map_prod_map (randomGraph r n) (randomGraph (edgeProb d n) n)
      (f := fun (M : Graph n) i j => !M i j) .of_discrete measurable_id
    rw [Measure.map_id, map_not] at a
    let f (x : Graph n × Graph n) : ℝ :=
      g (Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n (Prediction.refresh A x.1 x.2))
    have t : ∫ x, f x ∂((randomGraph r n).prod (randomGraph (edgeProb d n) n)).map
        (Prod.map (fun (M : Graph n) i j => !M i j) id) = ∫ x, f (Prod.map (fun (M : Graph n) i j => !M i j) id x)
          ∂(randomGraph r n).prod (randomGraph (edgeProb d n) n) :=
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    refine ((congrArg (fun μ => ∫ x, f x ∂μ) a).trans t).trans ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : Prediction.refresh A (fun i j => !x.1 i j) x.2 = redraw A x.1 x.2 := by
      funext i j
      change (if (!x.1 i j) = true then x.2 i j else A i j) = if x.1 i j = true then A i j else x.2 i j
      cases x.1 i j <;> rfl
    change g (Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n (Prediction.refresh A (fun i j => !x.1 i j) x.2)) = _
    rw [e, observe_trace hd hz, L.eq]
  have right : Prediction.refreshPrediction d (Prediction.forecast d v D Prod.fst (look v C) g) r n A =
      ∫ p, limitMean 𝓔 d v C Y p ∂gaussianReal (pathSum (d / unitInterval.toNNReal r) (edgeProb d n) A)
        (1 / ((d : ℝ) - 1) - r ^ 2 / (d - r ^ 2)).toNNReal := by
    rw [Prediction.refreshPrediction, pathSum_weighted, rest_variance hd', ← q]
    set m := pathSum (d / unitInterval.toNNReal r) (edgeProb d n) A
    set V := 1 / ((d : ℝ) - 1) - (r : ℝ) ^ 2 / (d - r ^ 2)
    have e : (gaussianReal 0 1).map (fun g => m + √V * g) = gaussianReal m V.toNNReal := by
      have e := gaussianReal_map_const_add (μ := 0) (v := V.toNNReal) m
      have e' := gaussianReal_map_const_mul (μ := 0) (v := 1) √V
      rw [mul_zero, mul_one, show NNReal.mk (√V ^ 2) (sq_nonneg √V) = V.toNNReal from
        NNReal.eq (by rw [NNReal.coe_mk, Real.coe_toNNReal', Real.sq_sqrt'])] at e'
      rw [← e', Measure.map_map (by fun_prop) (by fun_prop), zero_add] at e
      exact e
    rw [← e, integral_map (by fun_prop) mQ.aestronglyMeasurable]
  exact congrArg₂ (fun a b : ℝ => (a - b) ^ 2) left right

end SparseEdge.NoiseSensitivity
