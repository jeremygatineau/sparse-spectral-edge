module

public import SparseEdge.Coarse.LimitMeasure
public import SparseEdge.Matrix.Model
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The count of small singular values from the trace

Let a_n be a deterministic width. Suppose that the trace statistic Σ_j t/((s_j/a)² + t²), with the weight
1/(n a^(4/3)), converges in probability to c^(-1/3) t^(1/3) at each scale t of `testScales`. This is the transform
of the density proportional to x^(1/3), so the inversion `power_count_in_probability` gives the number of singular
values below a_n (`count_at_width`). For the Bernoulli matrices the statistic is `scaledAt`, a scaled mean of the
resolvent (`count_of_scaledAt`). Its variance is at most `1/(n a_n^(8/3) t²)` (`variance_scaledAt`). Where
this tends to zero, the limit follows from the limit of the mean (`of_variance_limit`), as in `Coarse/Widths`.
`width γ n = (log n)^(-γ)` is the logarithmic width. -/
open Filter Topology MeasureTheory Real ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseEdge.SingularValues

/-- The logarithmic width (log n)^(-γ). -/
def width (γ : ℝ) (n : ℕ) := (log n) ^ (-γ)

lemma width_pos (γ : ℝ) {n : ℕ} (hn : 1 < n) : 0 < width γ n :=
  rpow_pos_of_pos (log_pos (by exact_mod_cast hn)) _

/-- The normalization of a count at the width `width γ n`. -/
def weight (γ : ℝ) (n : ℕ) := 1 / (n * width γ n ^ (4/3:ℝ))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℝ≥0} {γ t : ℝ}

/-- Chebyshev: convergence of the means and vanishing variance give convergence in probability. -/
theorem of_variance_limit {X : ℕ → Ω → ℝ} {L : ℝ}
    (h2 : ∀ᶠ n in atTop, MemLp (X n) 2 P)
    (mean : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 L))
    (hvar : Tendsto (fun n => variance (X n) P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop (fun _ => L) := by
  refine tendstoInMeasure_iff_dist.mpr fun δ hδ => ?_
  have lim := ENNReal.tendsto_ofReal (hvar.div_const ((δ/2)^2))
  rw [zero_div, ENNReal.ofReal_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h2, Metric.tendsto_nhds.mp mean _ (half_pos hδ)] with n hn hmean
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq hn (half_pos hδ))
  intro ω hω
  change δ ≤ dist (X n ω) _ at hω
  change δ/2 ≤ |X n ω - ∫ ω, X n ω ∂P|
  rw [← Real.dist_eq]
  linarith [dist_triangle (X n ω) (∫ ω, X n ω ∂P) L]

/-- Inversion for a deterministic width, shared by the logarithmic and
polynomial counts. A zero width at a finite number of sizes is harmless. -/
theorem count_at_width (hd : 1 < (d:ℝ)) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hp : ∀ᶠ n in atTop, 0 < a n)
    (s : (n : ℕ) → Ω → Fin n → ℝ) (hs : ∀ n ω i, 0 ≤ s n ω i)
    (H : ∀ t ∈ testScales, TendstoInMeasure P
      (fun n ω => 1 / (n * a n ^ (4/3:ℝ)) * ∑ j, t / ((s n ω j / a n)^2 + t^2))
      atTop (fun _ => (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ) * t ^ (1/3:ℝ))) :
    TendstoInMeasure P
      (fun n ω => 1 / (n * a n ^ (4/3:ℝ)) * ∑ j, if s n ω j ≤ a n then (1 : ℝ) else 0)
      atTop (fun _ => 3 * √3 / (4 * π) * (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ)) := by
  let C := √3 / π * (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ)
  have hC : 0 ≤ C := by
    have : 0 ≤ 1 - 1/(d:ℝ) := sub_nonneg.mpr ((div_lt_one (by linarith)).mpr hd).le
    positivity
  have lim (t : ℝ) (ht : t ∈ testScales) := H t ht
  simp only [show ∀ t : ℝ, (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ) * t ^ (1/3:ℝ) =
    C * (t ^ (1/3:ℝ) * (π / √3)) from fun t => by simp only [C]; field_simp] at lim
  have mass := lim 1 (Set.mem_insert 1 _)
  simp only [one_pow, one_rpow, one_mul] at mass
  refine (power_count_in_probability hC (fun n ω j => s n ω j / a n)
    (fun n ω j => div_nonneg (hs n ω j) (ha n)) (fun n => 1 / (n * a n ^ (4/3:ℝ)))
    (fun n => by have := ha n; positivity) (by simpa only [add_comm (1:ℝ)] using mass)
    fun k => lim _ (Set.mem_insert_of_mem 1 ⟨k, rfl⟩)).congr' ?_ (.of_forall fun _ => ?_)
  · filter_upwards [hp] with n h
    simp only [div_le_iff₀ h, one_mul]
    rfl
  · simp only [C]; ring

/-! ### The scaled statistic and the count -/

section model
variable (M : BernoulliModel P d) (z : ℂ)

/-- The statistic at the width `t aₙ`, divided by `aₙ^(1/3)`. -/
def scaledAt (a : ℕ → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :=
  a n ^ (-(1/3):ℝ) * resolventMean (M.singular z) (t*a n) n ω

/-- The scaled mean of the resolvent at the width `t aₙ` has a finite second moment. -/
theorem memLp_scaledAt (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    MemLp (scaledAt M z a t n) 2 P :=
  (MemLp.of_discrete (μ := P.map (M.A n)) (f := fun A : Fin n → Fin n → Bool =>
    a n ^ (-(1/3):ℝ) * (1 / (n:ℝ) * ∑ j, (t*a n) /
      (singularValues (shifted d z A) j ^ 2 + (t*a n) ^ 2)))).comp_of_map
    (M.measurable n).aemeasurable

omit [IsProbabilityMeasure P] in
/-- The variance of the scaled mean of the resolvent is at most `1/(n aₙ^(8/3) t²)`. -/
theorem variance_scaledAt {t : ℝ} {a : ℕ → ℝ} (ht : 0 < t) {n : ℕ} (ha : 0 < a n) :
    variance (scaledAt M z a t n) P ≤ 1 / ((n:ℝ) * a n ^ (8/3:ℝ)) / t^2 := by
  unfold scaledAt
  simp only [M.resolventMean_eq z (mul_pos ht ha)]
  rw [variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (variance_rows d z (mul_pos ht ha) (M.measurable n) _ (M.law n))
    (sq_nonneg _)).trans_eq ?_
  rw [← rpow_natCast, ← rpow_mul ha.le, show -(1/3:ℝ) * (↑(2:ℕ):ℝ) = 2-8/3 by norm_num, rpow_sub ha, rpow_two]
  field_simp

/-- Convert the scaled resolvent limits at the inversion tests into a closed count. -/
theorem count_of_scaledAt {a : ℕ → ℝ} (hd : 1 < (d:ℝ))
    (ha : ∀ n, 0 ≤ a n) (hp : ∀ᶠ n in atTop, 0 < a n)
    (h : ∀ t ∈ testScales, TendstoInMeasure P (scaledAt M z a t) atTop
      (fun _ => (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ) * t ^ (1/3:ℝ))) :
    TendstoInMeasure P
      (fun n ω => 1 / (n * a n ^ (4/3:ℝ)) *
        ∑ j, if M.singular z n ω j ≤ a n then (1 : ℝ) else 0)
      atTop (fun _ => 3 * √3 / (4 * π) * (1/(1-1/(d:ℝ))) ^ (-(1/3):ℝ)) := by
  refine count_at_width hd a ha hp (M.singular z) (M.singular_nonneg z) fun t ht => ?_
  refine (h t ht).congr' (hp.mono fun n hn => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
  have tp := testScales_pos ht
  rw [scaledAt, resolventMean, show (-(1/3) : ℝ) = 1-4/3 by norm_num, rpow_sub hn, rpow_one]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end model

end SparseEdge.SingularValues
