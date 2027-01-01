module

public import SparseEdge.Prediction.RefreshMean
public import SparseEdge.Walks.PathCouplRate
public import SparseEdge.Matrix.Bits

@[expose] public section


/-! # Path sums and scores of the retained graph

For h_n = o(√n) the path sum and the score of the retained graph differ from those of each completion by o(1) in L².
Both mean squares are at most a constant times h_n/√n. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {n : ℕ} {ι : Type*} [Fintype ι] {d : ℝ≥0} {h : ℝ≥0∞}

/-- The mean square change of the path sum. -/
theorem pathSum_rate (hd : 1 < d) (hn : (d:ℝ) ≤ n) (hh : h ≠ ∞) (i : ι) :
    ∫ ω, (pathSum d h n ω.1-pathSum d 0 n (completion i ω))^2 ∂copiesLaw d h ι n ≤
      Walks.PathCoupling.rate d*(h.toReal/√n) := by
  have m := completion_joint d h n i
  have a := Walks.PathCoupling.Z_rate (n := n) (d := d) (by exact_mod_cast hd) hn (ENNReal.toReal_nonneg (a := h))
  have k : tilt d h.toReal n = keep d h n := by simp [keep, hh]
  rw [Real.toNNReal_coe, k, ← m.map_eq, integral_map m.aemeasurable (by fun_prop)] at a
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))) a
  simp only [pathSum, keep_zero hn]
  ring

private def count (A : Sample n) : ℝ := ∑ i, ∑ j, if A i j then 1 else 0

private lemma count_mean (p : unitInterval) : ∫ A, count A ∂bernoulliMatrix n p = n^2*p := by
  have a := MicroLaw.Replace.avg_occupied (ι := Fin n × Fin n) (p : ℝ)
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at a
  rw [MicroLaw.Replace.matrix_avg, sq]
  exact a

private lemma count_var (p : unitInterval) : ∫ A, (count A-n^2*p)^2 ∂bernoulliMatrix n p = n^2*(p*(1-p)) := by
  have bit : Var[fun b => if b then (1:ℝ) else 0; bernoulliMeasure true false p] = p*(1-p) := by
    rw [variance_eq_integral (by fun_prop), integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp; ring
  have b := variance_sum_pi (μ := fun _ : Fin n => bernoulliMeasure true false p)
    (X := fun _ x => if x then (1:ℝ) else 0) fun _ => .of_discrete
  have a := variance_sum_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
    (X := fun _ => ∑ j : Fin n, fun x : Fin n → Bool => if x j then (1:ℝ) else 0) fun _ => .of_discrete
  simp only [b, bit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  rw [← count_mean p, ← variance_eq_integral (by fun_prop)]
  refine Eq.trans ?_ (a.trans (by ring))
  congr 1
  funext A
  simp [count]

/-- The conditional mean of the centered number of edges is a multiple of the centered number of retained edges. -/
private lemma condMean_count (hn : (d:ℝ) < n) (B : Sample n) :
    condMean d h n (fun A => count A-n^2*edgeProb d n) B =
      (1-edgeProb d n)/(1-keep d h n)*(count B-n^2*keep d h n) := by
  have q := (sub_pos.2 (retention_spec (h := h) hn).1).ne'
  have k := fresh_spec (keep_le d h n)
  have e (C : Sample n) : count (fill B C) = count B+∑ i, ∑ j, (1-if B i j then (1:ℝ) else 0)*if C i j then 1 else 0 := by
    simp only [count, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases hb : B i j <;> cases hc : C i j <;> simp [fill, hb, hc]
  have one (p : unitInterval) (i j : Fin n) : ∫ C : Sample n, (if C i j then (1:ℝ) else 0) ∂bernoulliMatrix n p = p := by
    rw [bernoulliMatrix, integral_comp_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
      (i := i) (f := fun x : Fin n → Bool => if x j then (1:ℝ) else 0) (by fun_prop),
      integral_comp_eval (μ := fun _ : Fin n => bernoulliMeasure true false p) (i := j)
      (f := fun x : Bool => if x then (1:ℝ) else 0) (by fun_prop), integral_bernoulliMeasure]
    simp
  have total : ∫ C, count (fill B C) ∂bernoulliMatrix n (fresh (keep d h n) (edgeProb d n)) =
      count B+(n^2-count B)*fresh (keep d h n) (edgeProb d n) := by
    simp_rw [e]
    rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
    simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_const_mul, one, ← sum_mul, sum_sub_distrib]
    simp [count, sq]
  rw [condMean, integral_sub .of_finite .of_finite, total]
  have s : (fresh (keep d h n) (edgeProb d n):ℝ) = 1-(1-edgeProb d n)/(1-keep d h n) := by
    field_simp; linear_combination -k
  rw [s, integral_const]; simp; field_simp; ring

/-- The mean square change of the score. -/
theorem score_rate (hd : 0 < d) (hn : (d:ℝ) < n) (hh : h ≠ ∞) (i : ι) :
    ∫ ω, (graphScore d n (completion i ω)-score d (keep d h n) ω.1)^2 ∂copiesLaw d h ι n ≤ h.toReal/√n := by
  have d0 : (0:ℝ) < d := hd
  have n0 : (0:ℝ) < n := d0.trans hn
  have q := (sub_pos.2 (retention_spec (h := h) hn).1).ne'
  have gap := (tilt_expansion d0 hn.le (ENNReal.toReal_nonneg (a := h))).1
  rw [show tilt d h.toReal n = keep d h n by simp [keep, hh]] at gap
  let X (A : Sample n) := count A-n^2*edgeProb d n
  let Y (A : Sample n) := count A-n^2*keep d h n
  have a := completion_mul (d := d) (h := h) (fun _ => 1) (fun A => X A^2) i
  have b := completion_mul (d := d) (h := h) Y X i
  have c := completion_mul (d := d) (h := h) (fun B => Y B^2) (fun _ => 1) i
  simp only [one_mul, mul_one, condMean_const] at a c
  have m : ∫ B, Y B*condMean d h n X B ∂bernoulliMatrix n (keep d h n) =
      (1-edgeProb d n)/(1-keep d h n)*∫ B, Y B^2 ∂bernoulliMatrix n (keep d h n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun B => by
      change _*condMean d h n (fun A => count A-n^2*edgeProb d n) B = _
      rw [condMean_count hn]; ring)
  rw [condMean_mean, show ∫ A, X A^2 ∂graphLaw d n = _ from count_var _] at a
  rw [m, show ∫ A, Y A^2 ∂bernoulliMatrix n (keep d h n) = _ from count_var _] at b
  rw [show ∫ A, Y A^2 ∂bernoulliMatrix n (keep d h n) = _ from count_var _] at c
  have e (ω : Sample n × (ι → Sample n)) : (graphScore d n (completion i ω)-score d (keep d h n) ω.1)^2 =
      (X (completion i ω)^2-2*(Y ω.1*X (completion i ω))+Y ω.1^2)/(n*d) := by
    have : graphScore d n (completion i ω)-score d (keep d h n) ω.1 = (X (completion i ω)-Y ω.1)/√(n*d) := by
      simp only [graphScore, score, X, Y, count, edgeProb_value hn.le]; ring
    rw [this, div_pow, Real.sq_sqrt (by positivity)]; ring
  simp_rw [e]
  rw [integral_div, integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite, integral_const_mul, a, b, c,
    edgeProb_value hn.le]
  have v : ((n:ℝ)^2*(d/n*(1-d/n))-2*((1-d/n)/(1-keep d h n)*(n^2*(keep d h n*(1-keep d h n))))+
      n^2*(keep d h n*(1-keep d h n)))/(n*d) = (1-n*keep d h n/d)-d/n*(1-n*keep d h n/d)^2 := by
    field_simp; ring
  rw [v]
  have : 0 ≤ (d:ℝ)/n*(1-n*keep d h n/d)^2 := by positivity
  linarith

/-! ### Limits -/

private lemma slow_times {h : ℕ → ℝ≥0∞} (slow : Tendsto (fun n => h n/ENNReal.ofReal √n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, h n ≠ ∞) ∧ Tendsto (fun n => (h n).toReal/√n) atTop (𝓝 0) := by
  constructor
  · filter_upwards [slow.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn e
    rw [e, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hn
    exact hn.ne rfl
  · refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp slow).congr fun n => ?_
    simp [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **Path stability.** For h_n = o(√n) the path sums of the retained graph and of a completion are close in L². -/
theorem pathSum_stable (hd : 1 < d) {h : ℕ → ℝ≥0∞} (slow : Tendsto (fun n => h n/ENNReal.ofReal √n) atTop (𝓝 0))
    (i : ι) : Tendsto (fun n => ∫ ω, (pathSum d (h n) n ω.1-pathSum d 0 n (completion i ω))^2 ∂copiesLaw d (h n) ι n)
      atTop (𝓝 0) := by
  obtain ⟨fin, lim⟩ := slow_times slow
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    (by simpa using lim.const_mul (Walks.PathCoupling.rate d))
  filter_upwards [fin, tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hh hn
  exact pathSum_rate hd hn hh i

end SparseEdge.Prediction
