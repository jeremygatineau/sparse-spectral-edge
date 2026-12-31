module

public import SparseEdge.Assembly.Moved
public import SparseEdge.Assembly.LawMerge

@[expose] public section


/-! # From the random radius p_n to its limit

The mean of a function of the zeros of the model is E J_n(θ_n, a_n(p_n), H'_n), where J_n is the mean over the
Ginibre matrices (`model_mean`, with `movedMean` for J_n) and H'_n is any number of the thinned matrix. Here p_n = P_n
with probability tending to one, θ_n → 1 and a_n(p) → p/(2√c), uniformly for bounded p. If (P_n, H'_n) converges in law to
a pair (P, H'), these means are asymptotically E J_n(1, P/(2√c), H') (`model_limit_of_law`). Since the score S of the
thinned matrix converges to H jointly with P_n, this holds with H'_n = s P_n + t S and H' = s P + t H (`model_limit`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen Nearby

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
  {m : ℕ → ℕ} {k : ℕ} (r : Fin k → Γ) {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ)
include hd hv tf

/-- **The mean over the model** as a mean over the thinned matrix, for any score H'. -/
lemma model_mean (H' : ∀ n, Sample n → ℝ) {n : ℕ} (hT : 16 ≤ time n) (hm : 0 < m n) :
    ∫ ω, F (H' n ω.1, fun i => ((pencilZeros (modelPencil d 1 v (level m) n (r i) ω)
      (levelSlope v m n (r i))).map fun w => f i (conj (v (r i))*w/(√((d:ℝ)/(d-1)) : ℝ))).sum) ∂modelLaw d v m n =
    ∫ A, movedMean v r f F (m n) (dilation (time n) (d/(d-1)) (m n))
      (drift (time n) (d/(d-1)) (radial d 1 n A), H' n A) ∂tiltedLaw d time n := by
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have T0 := time_pos n
  set θ := dilation (time n) (d/(d-1)) (m n)
  have θ0 : θ ≠ 0 := by
    have : (0:ℝ) < m n := by exact_mod_cast hm
    have : 0 < θ := by simp only [θ, dilation]; positivity
    exact this.ne'
  let G (x : (ℝ × ℝ) × Noises v (m n)) : ℝ := F (x.1.2, movedStat v r f θ x.1.1 x.2)
  let y (A : Sample n) : ℝ × ℝ := (drift (time n) (d/(d-1)) (radial d 1 n A), H' n A)
  have mG : Measurable G := measurable_movedStat v r F tf θ0
  have neg : MeasurePreserving (fun (g : Noises v (m n)) r => -(g r)) (ginibreLaw v (m n)) (ginibreLaw v (m n)) := by
    refine ⟨Measurable.of_eval fun r => (measurable_pi_apply r).neg, ?_⟩
    have := Measure.pi_map_pi (μ := fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))
      (f := fun _ g => -g) (fun r => measurable_neg.aemeasurable)
    rw [this]
    exact congrArg _ (funext fun r => (noise_symmetric _).map_eq)
  have e (ω : Sample n × Noises v (m n)) : F (H' n ω.1, fun i => ((pencilZeros
      (modelPencil d 1 v (level m) n (r i) ω) (levelSlope v m n (r i))).map
        fun w => f i (conj (v (r i))*w/(√((d:ℝ)/(d-1)) : ℝ))).sum) = G (y ω.1, fun r => -(ω.2 r)) := by
    refine congrArg F (Prod.ext rfl (funext fun i => ?_))
    exact model_points T0 c0 (root_time hT (radial_le d 1 n ω.1)).2.2 hm (hv (r i)) (symmetry (v (r i))) (ω.2 (r i)) (f i)
  have my : Measurable y := .of_discrete
  have mH : Measurable fun ω : Sample n × Noises v (m n) => G (y ω.1, fun r => -(ω.2 r)) :=
    mG.comp ((my.comp measurable_fst).prodMk (neg.measurable.comp measurable_snd))
  simp only [e]
  rw [modelLaw, integral_prod _ (.of_bound mH.aestronglyMeasurable ‖F‖ (.of_forall fun ω => F.norm_coe_le_norm _))]
  refine integral_congr_ae (.of_forall fun A => ?_)
  have i := integral_map (μ := ginibreLaw v (m n)) neg.measurable.aemeasurable (f := fun g => G (y A, g))
    (mG.comp measurable_prodMk_left).aestronglyMeasurable
  rw [neg.map_eq] at i
  exact i.symm

variable [DecidableEq Γ] (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) (size : Sized d m)
include distinct size

/-- **The limit of the radius** for any score H' and the limit law ν of (P_n, H'_n): the means over the model are
asymptotically E J_n(1, P/(2√c), H), where (P, H) has the law ν. -/
theorem model_limit_of_law {H' : ∀ n, Sample n → ℝ} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (law : TendstoInDistribution (fun n A => (‖inverse d 1 0 n A‖^2-time n, H' n A)) atTop id (tiltedLaw d time) ν)
    {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, movedMean v r f F (m n) (dilation (time n) (d/(d-1)) (m n))
        (drift (time n) (d/(d-1)) (radial d 1 n A), H' n A) ∂tiltedLaw d time n-
      ∫ y, movedMean v r f F (m n) 1 (y.1/(2*√((d:ℝ)/(d-1))), y.2) ∂ν)
      atTop (𝓝 0) := by
  set c := (d:ℝ)/(d-1)
  have c0 : 0 < c := div_pos (by linarith) (by linarith)
  have c1 : 1 ≤ √c := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  let φ (n : ℕ) (y : ℝ × ℝ) : ℝ := movedMean v r f F (m n) (dilation (time n) c (m n)) (drift (time n) c y.1, y.2)
  let ψ (n : ℕ) (y : ℝ × ℝ) : ℝ := movedMean v r f F (m n) 1 (y.1/(2*√c), y.2)
  have small {x : ℝ} : |x/(2*√c)| ≤ |x| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*√c)]
    exact div_le_self (abs_nonneg x) (by linarith)
  have fst {y : ℝ × ℝ} {R : ℝ} (hy : y ∈ closedBall (0 : ℝ × ℝ) R) : |y.1| ≤ R :=
    (norm_fst_le y).trans (mem_closedBall_zero_iff.1 hy)
  have mlim : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (sized_large hd size)
  have one : |(1:ℝ)-1| ≤ 1/2 := by norm_num
  have main := law_merge (B := ‖F‖) (φ := φ) (ψ := ψ) law (fun n => .of_discrete)
    (fun n => (measurable_movedMean v r F tf one_ne_zero (m n)).comp
      (f := fun y : ℝ × ℝ => (y.1/(2*√c), y.2)) (by fun_prop)) (fun n => .of_discrete)
    (fun n y => movedMean_bound v r f F _ _ _) (fun n y => movedMean_bound v r f F _ _ _) (fun R η hη => ?_)
    fun R η hη => ?_
  · -- the truncation of the radius
    have diff : Tendsto (fun n => ∫ A, φ n (radial d 1 n A, H' n A) ∂tiltedLaw d time n-
        ∫ A, φ n (common d 1 n A, H' n A) ∂tiltedLaw d time n) atTop (𝓝 0) := by
      have z := (eventually_inProbability.1 (radial_common (u := 1) hd (norm_one (α := ℂ)))).const_mul (2*‖F‖)
      rw [mul_zero] at z
      refine squeeze_zero_norm (fun n => ?_) z
      have := mean_close (P := tiltedLaw d time n) (X := fun A => φ n (radial d 1 n A, H' n A))
        (Y := fun A => φ n (common d 1 n A, H' n A)) .of_discrete .of_discrete (B := ‖F‖) le_rfl
        (fun A => movedMean_bound v r f F _ _ _) (fun A => movedMean_bound v r f F _ _ _)
        (s := {A | ¬radial d 1 n A = common d 1 n A}) fun A hA => by
          have : radial d 1 n A = common d 1 n A := not_not.1 hA
          rw [this, sub_self, abs_zero]
      rwa [zero_add] at this
    have := diff.add main
    rw [add_zero] at this
    exact this.congr fun n => sub_add_sub_cancel _ _ _
  · obtain ⟨δ, δ0, h⟩ := moved_equi r F hd hv distinct size tf hF (3*|R|) hη
    have t1 : Tendsto (fun n => 2*R^2/time n) atTop (𝓝 0) := time_large.const_div_atTop _
    have t2 : Tendsto (fun n => 1/(m n : ℝ)) atTop (𝓝 0) := mlim.const_div_atTop _
    filter_upwards [h, time_large.eventually_ge_atTop (2*|R|), mlim.eventually_gt_atTop 0,
      t1.eventually_le_const δ0, t2.eventually_le_const (lt_min δ0 (by norm_num : (0:ℝ) < 1/2))] with n hn hT hm h1 h3 y hy
    have T0 := time_pos n
    have y1 := (fst hy).trans (le_abs_self R)
    have near := drift_near (c := c) (p := y.1) T0 (by linarith)
    have sq : 2*y.1^2/time n/√c ≤ 2*R^2/time n := by
      have : y.1^2 ≤ R^2 := by rw [← sq_abs y.1, ← sq_abs R]; gcongr
      calc _ ≤ 2*y.1^2/time n := div_le_self (by positivity) c1
        _ ≤ _ := by gcongr
    have dil := (dilation_near T0 c0 (by exact_mod_cast hm) (size n)).trans h3
    have near := near.trans sq
    have b : 2*R^2/time n ≤ |R| := by
      rw [div_le_iff₀ T0, ← sq_abs R]; nlinarith [abs_nonneg R]
    refine hn _ _ _ _ (dil.trans (min_le_right _ _)) one ?_ ?_ (dil.trans (min_le_left _ _)) ?_
    · have := abs_sub_abs_le_abs_sub (drift (time n) c y.1) (y.1/(2*√c))
      have := small (x := y.1)
      change |drift (time n) c y.1| ≤ _
      linarith [abs_nonneg R]
    · have := small (x := y.1)
      change |y.1/(2*√c)| ≤ _
      linarith [abs_nonneg R]
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact near.trans h1
  · obtain ⟨δ, δ0, h⟩ := moved_equi r F hd hv distinct size tf hF R hη
    refine ⟨δ, δ0, h.mono fun n hn y hy y' hy' hd' => ?_⟩
    refine hn _ _ _ _ one one (small.trans (fst hy)) (small.trans (fst hy')) (by simpa using δ0.le) ?_
    rw [Prod.dist_eq] at hd' ⊢
    refine max_le ?_ ((le_max_right _ _).trans hd')
    refine le_trans ?_ ((le_max_left _ _).trans hd')
    rw [Real.dist_eq, Real.dist_eq]
    change |y.1/(2*√c)-y'.1/(2*√c)| ≤ _
    rw [← sub_div]; exact small

/-- **The limit of the radius**: the means over the model with the number s P_n + t S are asymptotically
E J_n(1, P/(2√c), s P + t H). -/
theorem model_limit (s t : ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, movedMean v r f F (m n) (dilation (time n) (d/(d-1)) (m n))
        (drift (time n) (d/(d-1)) (radial d 1 n A), s*common d 1 n A+t*S d time n A) ∂tiltedLaw d time n-
      ∫ y, movedMean v r f F (m n) 1 (y.1/(2*√((d:ℝ)/(d-1))), s*y.1+t*y.2) ∂gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)))
      atTop (𝓝 0) := by
  let g (y : ℝ × ℝ) : ℝ × ℝ := (y.1, s*y.1+t*y.2)
  have mg : Measurable g := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) mg.aemeasurable).2 inferInstance
  have law := (trace_law hd (norm_one (α := ℂ))).continuous_comp (g := g) (by fun_prop)
  refine (model_limit_of_law hd hv r tf F distinct size (H' := fun n A => s*common d 1 n A+t*S d time n A)
    (limit_of_map mg rfl measurable_id law) hF).congr fun n => congrArg _ ?_
  exact integral_map mg.aemeasurable ((measurable_movedMean v r F tf one_ne_zero (m n)).comp
    (f := fun y : ℝ × ℝ => (y.1/(2*√((d:ℝ)/(d-1))), y.2)) (by fun_prop)).aestronglyMeasurable

end SparseEdge.Assembly
