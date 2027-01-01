module

public import SparseEdge.Prediction.Degree
public import SparseEdge.Prediction.SplitsStatement

@[expose] public section


/-! # The mean after a refresh, and the degree

The refresh with retention r multiplies each product of k centered entries by r^k (`refreshMean_prod`). So the refresh
operator R_r is symmetric with R_r R_r = R_{r²} (`refresh_square`), and the mean square of R_r f is the mean square of the
conditional mean of f given the graph retained at the time h = -2√n log r (`refresh_condMean`). If these tend to zero at
all diverging times, then R_r f_n → 0 in L² for each fixed r < 1, also for r = 0 (`refresh_small`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {n : ℕ} {d : ℝ≥0} {r : unitInterval}

/-! ### Products of centered entries -/

/-- **The refresh multiplies a product of k centered entries by r^k.** -/
theorem refreshMean_prod (d : ℝ≥0) (r : unitInterval) {φ : Bool → ℝ}
    (hφ : (edgeProb d n:ℝ)*φ true+(1-edgeProb d n)*φ false = 0) (S : Finset (Fin n × Fin n)) (A : Sample n) :
    refreshMean d r n (fun A => ∏ e ∈ S, φ (A e.1 e.2)) A = (r:ℝ)^#S*∏ e ∈ S, φ (A e.1 e.2) := by
  let μ := (bernoulliMeasure true false (unitInterval.symm r)).prod (bernoulliMeasure true false (edgeProb d n))
  let ψ (e : Fin n × Fin n) (b : Bool × Bool) : ℝ := if e ∈ S then φ (if b.1 then b.2 else A e.1 e.2) else 1
  have z := entries_zip (n := n) (bernoulliMeasure true false (unitInterval.symm r)) (bernoulliMeasure true false (edgeProb d n))
  have one (e : Fin n × Fin n) : ∫ b, ψ e b ∂μ = if e ∈ S then r*φ (A e.1 e.2) else 1 := by
    by_cases he : e ∈ S
    · simp only [ψ, he, ite_true, μ]
      rw [integral_prod _ .of_finite, integral_bernoulliMeasure, integral_bernoulliMeasure]
      simp only [integral_bernoulliMeasure, unitInterval.coe_symm_eq, ite_true, ite_false, Bool.false_eq_true, smul_eq_mul]
      linear_combination (1-(r:ℝ))*hφ
    · simp [ψ, he]
  have total : ∫ M : Fin n → Fin n → Bool × Bool, ∏ i, ∏ j, ψ (i,j) (M i j) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) =
      ∏ i, ∏ j, ∫ b, ψ (i,j) b ∂μ := by
    rw [integral_fintype_prod_eq_prod (fun i (x : Fin n → Bool × Bool) => ∏ j, ψ (i,j) (x j))]
    exact prod_congr rfl fun i _ => integral_fintype_prod_eq_prod (fun j => ψ (i,j))
  rw [← z.map_eq, integral_map z.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    ← Fintype.prod_prod_type' (f := fun i j => ∫ b, ψ (i,j) b ∂μ)] at total
  simp only [one] at total
  rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const] at total
  rw [← total]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← Fintype.prod_prod_type' (f := fun i j => ψ (i,j) (x.1 i j, x.2 i j))]
  simp only [ψ, prod_ite_mem, univ_inter]
  rfl

lemma refreshMean_sum {κ : Type*} (s : Finset κ) (f : κ → Sample n → ℝ) (A : Sample n) :
    refreshMean d r n (fun A => ∑ k ∈ s, f k A) A = ∑ k ∈ s, refreshMean d r n (f k) A :=
  integral_finsetSum _ fun _ _ => .of_finite

lemma refreshMean_mul (c : ℝ) (f : Sample n → ℝ) (A : Sample n) :
    refreshMean d r n (fun A => c*f A) A = c*refreshMean d r n f A := integral_const_mul _ _

lemma refreshMean_sub (f g : Sample n → ℝ) (A : Sample n) :
    refreshMean d r n (fun A => f A-g A) A = refreshMean d r n f A-refreshMean d r n g A :=
  integral_sub .of_finite .of_finite

/-- The mean of a product of functions of a graph and its refresh. -/
lemma refresh_pairing (f g : Sample n → ℝ) : ∫ ω, f ω.1*g (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d r n =
    ∫ A, f A*refreshMean d r n g A ∂graphLaw d n := by
  rw [refreshLaw, integral_prod _ .of_finite]
  simp only [integral_const_mul]; rfl

/-! ### The refresh operator -/

private lemma refreshMean_character (S : Finset (Fin n × Fin n)) (A : Sample n) :
    refreshMean d r n (character (edgeProb d n) S) A = (r:ℝ)^#S*character (edgeProb d n) S A :=
  refreshMean_prod d r (φ := fun b => ((if b then 1 else 0)-(edgeProb d n:ℝ))/√(edgeProb d n*(1-edgeProb d n)))
    (by simp; ring) S A

private lemma refreshMean_expansion (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) (A : Sample n) :
    refreshMean d r n f A = ∑ S, (r:ℝ)^#S*weight d n f S*character (edgeProb d n) S A := by
  conv_lhs => rw [show f = fun A => ∑ S, weight d n f S*character (edgeProb d n) S A from
    funext (character_expansion hd hn f)]
  rw [refreshMean_sum]
  exact sum_congr rfl fun S _ => by rw [refreshMean_mul, refreshMean_character]; ring

private lemma refresh_parseval (hd : 0 < d) (hn : (d:ℝ) < n) (a b : Finset (Fin n × Fin n) → ℝ) :
    ∫ A, (∑ S, a S*character (edgeProb d n) S A)*∑ S, b S*character (edgeProb d n) S A ∂graphLaw d n = ∑ S, a S*b S := by
  simp_rw [sum_mul_sum, mul_mul_mul_comm]
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_const_mul, character_orthonormal hd hn, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

private lemma refresh_inner (hd : 0 < d) (hn : (d:ℝ) < n) (f g : Sample n → ℝ) :
    ∫ A, f A*refreshMean d r n g A ∂graphLaw d n = ∑ S, weight d n f S*((r:ℝ)^#S*weight d n g S) := by
  have e (A : Sample n) : f A*refreshMean d r n g A = (∑ S, weight d n f S*character (edgeProb d n) S A)*
      ∑ S, (r:ℝ)^#S*weight d n g S*character (edgeProb d n) S A := by
    rw [← character_expansion hd hn, refreshMean_expansion hd hn]
  simp only [e, refresh_parseval hd hn]

/-- **R_r is symmetric and R_r R_r = R_{r²}**: the mean square of R_r f is the mean product of f at a graph and at its refresh
with retention r². -/
theorem refresh_square (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ∫ A, refreshMean d r n f A^2 ∂graphLaw d n = ∫ ω, f ω.1*f (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d (r*r) n := by
  rw [refresh_pairing]
  rw [refresh_inner hd hn]
  simp only [sq, refreshMean_expansion hd hn f, refresh_parseval hd hn]
  exact sum_congr rfl fun S _ => by push_cast; ring

/-- Each refresh of the graph has the law of the graph. -/
lemma refresh_invariant (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ∫ A, refreshMean d r n f A ∂graphLaw d n = ∫ A, f A ∂graphLaw d n := by
  have a := refresh_inner (r := r) hd hn (fun _ => 1) f
  have b := refresh_inner (r := r) hd hn f fun _ => 1
  have c (A : Sample n) : refreshMean d r n (fun _ => 1) A = 1 := by simp [refreshMean]
  simp only [one_mul, mul_one, c] at a b
  rw [a, b]
  exact sum_congr rfl fun S _ => by ring

/-- The time at which the retention probability is r. -/
def refreshTime (r : unitInterval) (n : ℕ) : ℝ≥0∞ := if (r:ℝ) = 0 then ∞ else ENNReal.ofReal (-(√n*Real.log r))

lemma retention_time (r : unitInterval) (hn : 0 < n) : retention (refreshTime r n) n = r := by
  have n0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  ext
  by_cases h : (r:ℝ) = 0
  · simp [refreshTime, retention, h]
  · have p : 0 < (r:ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h)
    simp only [refreshTime, retention, h, ite_false, ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos n0.le (Real.log_nonpos p.le r.2.2))),
      neg_div, neg_neg, mul_div_cancel_left₀ _ n0.ne', Real.exp_log p]

lemma refreshTime_top (hr : (r:ℝ) < 1) : Tendsto (refreshTime r) atTop (𝓝 ∞) := by
  by_cases h : (r:ℝ) = 0
  · exact tendsto_const_nhds.congr fun n => by simp [refreshTime, h]
  · have p : 0 < (r:ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h)
    have t : Tendsto (fun n : ℕ => -(√(n:ℝ)*Real.log r)) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (neg_pos.2 (Real.log_neg p hr))).congr
        fun n => by simp
    exact (ENNReal.tendsto_ofReal_atTop.comp t).congr fun n => by simp [refreshTime, h]

/-- **The mean square of R_r f** is that of the conditional mean at the retention r². -/
theorem refresh_condMean (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ∫ A, refreshMean d r n f A^2 ∂graphLaw d n =
      ∫ B, condMean d (refreshTime (r*r) n) n f B^2 ∂bernoulliMatrix n (keep d (refreshTime (r*r) n) n) := by
  have n0 : 0 < n := by exact_mod_cast lt_of_le_of_lt d.2 hn
  rw [refresh_square hd hn, ← completion_pair]
  have e := congrArg (fun μ : Measure (Sample n × Sample n) => ∫ x, f x.1*f x.2 ∂μ) (pair_law (h := refreshTime (r*r) n) hn)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), retention_time _ n0] at e
  exact e.symm

/-- **A fixed refresh removes the residual.** If the conditional means of f_n at all diverging times tend to zero in L²,
then so do the means after a refresh with a fixed retention r < 1. -/
theorem refresh_small (hd : 0 < d) {f : ∀ n, Sample n → ℝ} (h : ∀ t : ℕ → ℝ≥0∞, Tendsto t atTop (𝓝 ∞) →
    Tendsto (fun n => ∫ B, condMean d (t n) n (f n) B^2 ∂bernoulliMatrix n (keep d (t n) n)) atTop (𝓝 0)) (hr : (r:ℝ) < 1) :
    Tendsto (fun n => ∫ A, refreshMean d r n (f n) A^2 ∂graphLaw d n) atTop (𝓝 0) := by
  refine (h (refreshTime (r*r)) (refreshTime_top ?_)).congr' ?_
  · push_cast; nlinarith [r.2.1]
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
    exact (refresh_condMean hd hn (f n)).symm

end SparseEdge.Prediction
