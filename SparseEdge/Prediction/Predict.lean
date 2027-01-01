module

public import SparseEdge.Limit.Main
public import SparseEdge.Prediction.SplitsStatement
public import SparseEdge.Prediction.PathStable
public import SparseEdge.Prediction.EarlyPerron
public import SparseEdge.Prediction.DegreeLimit

@[expose] public section


/-! # The prediction theorem for functions of the graph, from the pair means

Let Y_n be bounded functions of the graph and Q a bounded function which is continuous at almost every P. Suppose that at
each fixed time h < ∞ the mean product of the residuals Y_n - Q(Z_0) of two completions converges to L(h), where L is
continuous on [0,∞] and L(∞) = 0. Then all statements of `Predicts` hold with the variance V = L(0) (`predicts_of_pairs`).

The mean square of the conditional mean of the residual is the mean product over two completions. So the theorem on the
limit of the degree laws gives all statements on the residual. For h_n = o(√n) the path sum Z_0 in Q(Z_0) can be replaced
by the path sum of the retained graph. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks
  Bulk.EdgeIndependent Perron Walks

variable {d : ℝ≥0}

/-- The conditional mean is the best approximation by a function of the retained graph. -/
lemma condMean_best {n : ℕ} {ι : Type*} [Fintype ι] {h : ℝ≥0∞} (f G : Sample n → ℝ) (i : ι) :
    ∫ B, (condMean d h n f B-G B)^2 ∂bernoulliMatrix n (keep d h n) ≤
      ∫ ω, (f (completion i ω)-G ω.1)^2 ∂copiesLaw d h ι n := by
  have a := completion_mul (d := d) (h := h) G f i
  have b : ∫ ω, G ω.1^2 ∂copiesLaw d h ι n = ∫ B, G B^2 ∂bernoulliMatrix n (keep d h n) := by
    simpa [condMean_const] using completion_mul (d := d) (h := h) (fun B => G B^2) (fun _ => 1) i
  have c := condMean_sq_le (d := d) (h := h) f
  rw [← (completion_law d h n i).map_eq, integral_map (completion_law d h n i).aemeasurable (by fun_prop)] at c
  have e (x y : ℝ) : (x-y)^2 = x^2-2*(y*x)+y^2 := by ring
  simp only [e]
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
    integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul, a, b]
  linarith

/-- The two scores of a graph converge to (P, H). -/
lemma graph_pair_limit (hd : 1 < (d:ℝ)) : TendstoInDistribution (fun n A => (perron d A, graphScore d n A)) atTop id
    (graphLaw d) (Limit.pairLaw d) := by
  have a := (Limit.joint_points_limit (Γ := Empty) hd (v := Empty.elim) (fun r => r.elim) (fun r => r.elim) (k := 0)
    Fin.elim0 Fin.elim0 fun i => i.elim0).continuous_comp (g := Prod.fst) continuous_fst
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  have e : (Limit.pairLaw d).map id = ((Limit.pairLaw d).prod (Limit.edgeProduct Empty.elim)).map Prod.fst :=
    Measure.map_id.trans measurePreserving_fst.map_eq.symm
  simp only [e]
  exact a.tendsto

/-- The path sum and the Perron root of a completion agree up to an error which tends to zero in probability. -/
lemma path_perron {ι : Type} [Fintype ι] (hd : 1 < (d:ℝ)) (h : ℕ → ℝ≥0∞) (i : ι) :
    Tendsto (fun x : Σ n, Sample n × (ι → Sample n) =>
      pathSum d 0 x.1 (completion i x.2)-perron d (completion i x.2))
      (inProbability (fun n => copiesLaw d (h n) ι n) atTop) (𝓝 0) := by
  refine (probability_pull (fun n => completion_joint d (h n) n i) (perron_original hd fun n => keep d (h n) n)).congr' ?_
  filter_upwards [tendsto_index.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ))] with x hx
  rw [pathSum, keep_zero hx]

/-- **The path sums of the retained graph and of a completion** converge to the same variable P, for h_n = o(√n). -/
theorem path_sums_limit (hd : 1 < (d:ℝ)) {h : ℕ → ℝ≥0∞} (slow : Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n (ω : Sample n × (Fin 1 → Sample n)) => (pathSum d 0 n (completion 0 ω), pathSum d (h n) n ω.1))
      atTop (fun x => (x.1, x.1)) (fun n => copiesLaw d (h n) (Fin 1) n) (Limit.pairLaw d) := by
  have T := (graph_pair_limit hd).continuous_comp (g := fun x : ℝ × ℝ => (x.1, x.1)) (by fun_prop)
  refine law_change (X := fun n ω => (perron d (completion 0 ω), perron d (completion 0 ω)))
    ⟨fun _ => Measurable.of_discrete.aemeasurable, T.aemeasurable_limit, T.tendsto.congr fun n => Subtype.ext ?_⟩
    (fun _ => .of_discrete) (fun _ => .of_discrete) (measurable_fst.prodMk measurable_fst) ?_
  · change (graphLaw d n).map _ = (copiesLaw d (h n) (Fin 1) n).map _
    rw [← (completion_law d (h n) n (0 : Fin 1)).map_eq,
      Measure.map_map .of_discrete (completion_law d (h n) n 0).measurable]
    rfl
  · have p := path_perron (ι := Fin 1) hd h 0
    have s := null_of_sq (tendsto_of_mean
      (f := fun x : Σ n, Sample n × (Fin 1 → Sample n) => (pathSum d (h x.1) x.1 x.2.1-pathSum d 0 x.1 (completion 0 x.2))^2)
      (fun _ => sq_nonneg _) (pathSum_stable (by exact_mod_cast hd) slow 0))
    refine (tendsto_congr fun x => ?_).1 (p.prodMk_nhds (by simpa using s.add p))
    rfl

variable {Y : ∀ n, Sample n → ℝ} {Q : ℝ → ℝ} {L : ℝ≥0∞ → ℝ} {B : ℝ}

/-- For h_n = o(√n) the path sum in Q(Z) can be taken at any of the two times, up to o(1) in L². -/
theorem path_replace (hd : 1 < (d:ℝ)) (mQ : Measurable Q) (hQ : ∀ p, |Q p| ≤ B)
    (cQ : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt Q x.1) {h : ℕ → ℝ≥0∞}
    (slow : Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (Q (pathSum d 0 n (completion 0 ω))-Q (pathSum d (h n) n ω.1))^2 ∂copiesLaw d (h n) (Fin 1) n)
      atTop (𝓝 0) := law_agree (path_sums_limit hd slow) mQ hQ cQ

/-- **The prediction theorem from the pair means.** -/
theorem predicts_of_pairs (hd : 1 < (d:ℝ)) (hY : ∀ n A, |Y n A| ≤ B) (mQ : Measurable Q) (hQ : ∀ p, |Q p| ≤ B)
    (cQ : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt Q x.1) (cL : Continuous L) (top : L ∞ = 0)
    (pairs : ∀ h : ℝ≥0∞, h ≠ ∞ → Tendsto (fun n => ∫ ω, ∏ i : Fin 2,
      (Y n (completion i ω)-Q (pathSum d 0 n (completion i ω))) ∂copiesLaw d h (Fin 2) n) atTop (𝓝 (L h))) :
    Predicts d Y Q (L 0) L := by
  let R n A := Y n A-Q (pathSum d 0 n A)
  have hF n A : |R n A| ≤ B+B := (abs_sub _ _).trans (add_le_add (hY _ _) (hQ _))
  obtain ⟨degree, strict, norm⟩ := degree_limit (f := R) (zero_lt_one.trans (by exact_mod_cast hd)) hF
    (fun h hh => (pairs h hh).congr fun n => by rw [← completion_pair]; simp only [Fin.prod_univ_two]; rfl)
    (cL.tendsto 0) (top ▸ cL.tendsto ∞)
  refine ⟨degree, strict, top, fun h H hh => ⟨norm h H hh, ?_⟩, fun h hh slow => ?_⟩
  · refine ((norm (fun _ => 0) 0 tendsto_const_nhds).sub (norm h H hh)).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hn
    refine .trans ?_ (condMean_error (R n) (0 : Fin 1)).symm
    rw [keep_zero hn]
    simp only [condMean_zero hn]
  · have main := norm h ∞ hh
    rw [top] at main
    have st := squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => condMean_best (d := d)
      (h := h n) (fun A => Q (pathSum d 0 n A)) (fun A => Q (pathSum d (h n) n A)) (0 : Fin 1)) (path_replace hd mQ hQ cQ slow)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa using (main.const_mul 2).add (st.const_mul 2))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add .of_finite .of_finite]
    refine integral_mono .of_finite .of_finite fun A => ?_
    have e : condMean d (h n) n (R n) A = condMean d (h n) n (Y n) A-
      condMean d (h n) n (fun A => Q (pathSum d 0 n A)) A := condMean_sub _ _ _
    simp only [e]
    refine le_trans (le_of_eq ?_) (add_sq_le.trans_eq (mul_add _ _ _))
    rw [sub_add_sub_cancel]

/-- A function of the retained graph has the same mean over the completions. -/
lemma retained_mean {n : ℕ} (h : ℝ≥0∞) (G : Sample n → ℝ) :
    ∫ ω, G ω.1 ∂copiesLaw d h (Fin 1) n = ∫ A, G A ∂bernoulliMatrix n (keep d h n) := by
  simpa [condMean_const] using completion_mul (d := d) (h := h) G (fun _ => 1) (0 : Fin 1)

/-- The conditional mean is close to Q at the path sum of the original graph, for h_n → ∞ with h_n = o(√n). -/
theorem Predicts.original {V : ℝ} (P : Predicts d Y Q V L) (hd : 1 < (d:ℝ)) (mQ : Measurable Q) (hQ : ∀ p, |Q p| ≤ B)
    (cQ : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt Q x.1) {h : ℕ → ℝ≥0∞} (hh : Tendsto h atTop (𝓝 ∞))
    (slow : Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (condMean d (h n) n (Y n) ω.1-Q (pathSum d 0 n (completion 0 ω)))^2 ∂copiesLaw d (h n) (Fin 1) n)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (by simpa using ((P.mean h hh slow).const_mul 2).add ((path_replace hd mQ hQ cQ slow).const_mul 2))
  rw [← retained_mean (h n) fun A => (condMean d (h n) n (Y n) A-Q (pathSum d (h n) n A))^2, ← integral_const_mul,
    ← integral_const_mul, ← integral_add .of_finite .of_finite]
  refine integral_mono .of_finite .of_finite fun ω => ?_
  nlinarith [sq_nonneg (condMean d (h n) n (Y n) ω.1-Q (pathSum d (h n) n ω.1)+
    (Q (pathSum d 0 n (completion 0 ω))-Q (pathSum d (h n) n ω.1)))]

end SparseEdge.Prediction
