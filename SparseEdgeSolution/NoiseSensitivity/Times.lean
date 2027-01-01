module

public import SparseEdgeSolution.NoiseSensitivity.Structure

@[expose] public section


/-! # The times of a critical sequence of retention probabilities -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (keep retention copiesLaw)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

variable {h : ℝ≥0∞}

/-- The time at which the entries of probability p are kept with probability r. -/
def lag (p r : ℝ) (n : ℕ) : ℝ := √n * Real.log (1 + (1 - r) / (r * (1 - p)))

def when (p r : ℝ) (n : ℕ) : ℝ≥0∞ := if r = 0 then ∞ else ENNReal.ofReal (lag p r n)

variable {p r : ℝ} {n : ℕ}

lemma lag_ge (p0 : 0 ≤ p) (p1 : p < 1) (r0 : 0 < r) (r1 : r ≤ 1) : √n * (1 - r) ≤ lag p r n := by
  have a : 0 < r * (1 - p) := mul_pos r0 (by linarith)
  have b : 0 ≤ (1 - r) / (r * (1 - p)) := div_nonneg (by linarith) a.le
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + (1 - r) / (r * (1 - p)) by linarith)
  refine le_trans ?_ this
  rw [show 1 + (1 - r) / (r * (1 - p)) = (1 - r * p) / (r * (1 - p)) by field_simp; ring, inv_div]
  have c : 0 < 1 - r * p := by nlinarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ c]
  nlinarith [mul_nonneg p0 r0.le, mul_nonneg (mul_nonneg p0 r0.le) (sub_nonneg.2 r1)]

lemma lag_le (p1 : p < 1) (r0 : 0 < r) (r1 : r ≤ 1) : lag p r n ≤ √n * (1 - r) / (r * (1 - p)) := by
  have a : 0 < r * (1 - p) := mul_pos r0 (by linarith)
  have b : 0 ≤ (1 - r) / (r * (1 - p)) := div_nonneg (by linarith) a.le
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (1 - r) / (r * (1 - p)) by linarith)]

lemma lag_exp (hn : 0 < n) (p1 : p < 1) (r0 : 0 < r) (r1 : r ≤ 1) :
    Real.exp (-(lag p r n / √n)) = r * (1 - p) / (1 - r * p) := by
  have a : 0 < r * (1 - p) := mul_pos r0 (by linarith)
  have b : 0 ≤ (1 - r) / (r * (1 - p)) := div_nonneg (by linarith) a.le
  have s : √(n : ℝ) ≠ 0 := by positivity
  rw [lag, mul_div_cancel_left₀ _ s, Real.exp_neg, Real.exp_log (by linarith),
    show 1 + (1 - r) / (r * (1 - p)) = (1 - r * p) / (r * (1 - p)) by field_simp; ring, inv_div]

/-- These times converge. -/
lemma when_tendsto {p : ℕ → ℝ} {r : ℕ → unitInterval} (hr : Critical r h) (p0 : ∀ᶠ n in atTop, 0 ≤ p n)
    (hp : Tendsto p atTop (𝓝 0)) : Tendsto (fun n : ℕ => when (p n) (r n) n) atTop (𝓝 h) := by
  have p1 := hp.eventually_lt_const one_pos
  have ge : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (√(n : ℝ) * (1 - (r n : ℝ))) ≤ when (p n) (r n) n := by
    filter_upwards [p0, p1] with n a b
    rw [when]
    split_ifs with e
    · exact le_top
    · exact ENNReal.ofReal_le_ofReal (lag_ge a b ((r n).2.1.lt_of_ne' e) (r n).2.2)
  by_cases ht : h = ∞
  · subst ht
    exact tendsto_nhds_top_mono hr ge
  · have one := critical_one hr ht
    have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ) * (1 - (r n : ℝ))) / ENNReal.ofReal (r n * (1 - p n))) atTop
        (𝓝 h) := by
      have : Tendsto (fun n : ℕ => ENNReal.ofReal (r n * (1 - p n))) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal (one.mul (hp.const_sub 1))
      simpa using ENNReal.Tendsto.div hr (.inr one_ne_zero) this (.inl ENNReal.one_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr lim ge ?_
    filter_upwards [p1, one.eventually_const_lt one_half_lt_one] with n b c
    have r0 : 0 < (r n : ℝ) := by linarith
    rw [when, ite_eq_right r0.ne', ← ENNReal.ofReal_div_of_pos (mul_pos r0 (by linarith))]
    exact ENNReal.ofReal_le_ofReal (lag_le b r0 (r n).2.2)

lemma retention_when (hn : 0 < n) (r : unitInterval) : retention (when 0 r n) n = r := by
  rw [retention, when]
  by_cases e : (r : ℝ) = 0
  · rw [ite_eq_left e, ite_eq_left rfl]; exact Subtype.ext e.symm
  · have r0 := r.2.1.lt_of_ne' e
    rw [ite_eq_right e, ite_eq_right ENNReal.ofReal_ne_top]
    refine Subtype.ext ?_
    have l0 : 0 ≤ lag 0 r n := (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 r.2.2)).trans (lag_ge le_rfl one_pos r0 r.2.2)
    simp only [ENNReal.toReal_ofReal l0]
    rw [lag_exp hn one_pos r0 r.2.2]; simp

lemma keep_when {d : ℝ≥0} (d0 : 0 < d) (hn : (d : ℝ) < n) (r : unitInterval) :
    keep d (when (d / n) r n) n = r * edgeProb d n := by
  have d0' : (0 : ℝ) < d := d0
  have n0 : (0 : ℝ) < n := d0'.trans hn
  have p1 : (d : ℝ) / n < 1 := (div_lt_one n0).2 hn
  have pe : (edgeProb d n : ℝ) = d / n := min_eq_left p1.le
  refine Subtype.ext ?_
  rw [keep, when, show ((r * edgeProb d n : unitInterval) : ℝ) = r * edgeProb d n from rfl, pe]
  by_cases e : (r : ℝ) = 0
  · rw [ite_eq_left e, ite_eq_left rfl, e, zero_mul]; rfl
  · have r0 := r.2.1.lt_of_ne' e
    have l0 : 0 ≤ lag (d / n) r n :=
      (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 r.2.2)).trans (lag_ge (by positivity) p1 r0 r.2.2)
    rw [ite_eq_right e, ite_eq_right ENNReal.ofReal_ne_top, Drift.tilt, dite_eq_left ⟨d0', hn.le⟩]
    simp only [ENNReal.toReal_ofReal l0]
    rw [lag_exp (by exact_mod_cast n0) p1 r0 r.2.2]
    have a : 0 < (n : ℝ) - r * d := by nlinarith [r.2.2]
    have a' : (n : ℝ) - d * r ≠ 0 := by rw [mul_comm (d : ℝ)]; exact a.ne'
    have b : (n : ℝ) - d ≠ 0 := by linarith
    have e1 : (r : ℝ) * (1 - d / n) / (1 - r * (d / n)) = r * (n - d) / (n - r * d) := by field_simp
    have e2 : (n : ℝ) - d + d * (r * (n - d) / (n - r * d)) = n * (n - d) / (n - r * d) := by field_simp; ring
    rw [e1, e2]
    field_simp

lemma fresh_when {d : ℝ≥0} (d0 : 0 < d) (hn : (d : ℝ) < n) (r : unitInterval) :
    Prediction.fresh (r * edgeProb d n) (edgeProb d n) = missingProb (edgeProb d n) r := by
  have d0' : (0 : ℝ) < d := d0
  have n0 : (0 : ℝ) < n := d0'.trans hn
  have p1 : (d : ℝ) / n < 1 := (div_lt_one n0).2 hn
  have pe : (edgeProb d n : ℝ) = d / n := min_eq_left p1.le
  have le : r * edgeProb d n ≤ edgeProb d n := mul_le_of_le_one_left (edgeProb d n).2.1 r.2.2
  have lt : r * edgeProb d n < 1 := lt_of_le_of_lt le (show (edgeProb d n : ℝ) < 1 by rw [pe]; exact p1)
  rw [Prediction.fresh, dite_eq_left ⟨le, lt⟩]
  rfl

end SparseEdge.NoiseSensitivity
