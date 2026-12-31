module

public import SparseEdge.Nearby.DataShift
public import SparseEdge.Noise.TypicalRates

@[expose] public section


/-! # The law of the trace at one shift

For a sequence u of unit directions let F_u(0) = T K⁻¹ be the scaled inverse of the thinned matrix at the shift u. The pair of
P_n = ‖F_u(0)‖² - T and the score converges in law to the Gaussian pair with variances 1/(d-1), 1 and
covariance 1/√d (`trace_law`). In particular |P_n| ≤ √T with high probability (`trace_tight`). The entrance
law gives this for the regularized trace at the width T a, and the difference tends to zero in probability
since all weights are small. -/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix
open scoped NNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing

/-- **A small change in probability does not change the limit in law**, on varying probability spaces. -/
lemma law_shift {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X Y : ∀ i, Ω i → E} {X' : Ω' → E} (hX : TendstoInDistribution X atTop X' P P')
    (h : Tendsto (fun x : Σ i, Ω i => Y x.1 x.2-X x.1 x.2) (inProbability P atTop) (𝓝 0)) :
    TendstoInDistribution Y atTop X' P P' := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun i => (measurable_of_finite (Y i)).aemeasurable) hX.aemeasurable_limit).2 fun f => ?_
  have a := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
    hX.aemeasurable_limit).1 hX f
  have small := mean_small (P := P) (X := X) (f := fun x => f (Y x.1 x.2)-f (X x.1 x.2)) (B := ‖f‖+‖f‖) hX
    (fun x => (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) fun K hK => ?_
  · refine (by simpa using small.add a : Tendsto _ _ _).congr fun i => ?_
    rw [FiniteMean.sub]; simp
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have u := hK.uniformContinuousAt_of_continuousAt f (fun x _ => f.continuous.continuousAt)
        (Metric.dist_mem_uniformity hε)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_uniformity_dist.1 u
    refine eventually_inf_principal.2 ((Metric.tendsto_nhds.1 h δ δ0).mono fun x hx hK => ?_)
    rw [dist_zero_right] at hx
    have := hδ (a := X x.1 x.2) (b := Y x.1 x.2) (by rwa [dist_comm, dist_eq_norm]) hK
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact this

variable {d : ℝ≥0} (hd : 1 < (d:ℝ))

section Moving
variable {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1)
include hd hu

/-- **The trace is a primary coordinate**, up to an error which tends to zero in probability: P_n and the first
coordinate of `primary` for the moving shift u. -/
theorem trace_primary_moving : Tendsto (fun x : Σ n, Sample n => ‖inverse d (u x.1) 0 x.1 x.2‖^2-time x.1-
    (primary d time Closing.scale (fun (_ : Unit) => u) (fun _ _ => 0) x.1 x.2).1 ((),0))
      (inProbability (tiltedLaw d time) atTop) (𝓝 0) := by
  let z : Unit → ℕ → ℂ := fun _ => u
  let o : Unit → ℕ → ℝ := fun _ _ => 0
  have ho : ∀ r n, |o r n| ≤ 0 := by simp [o]
  have rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n := .of_forall fun n r => by simp [z, o, hu]
  have inp := sparse_balance hd ho rad (TraceLaw.entrance hd ho rad)
  have small := small_of_rate time_pos time_large inp (by norm_num) rate'
  have law := entrance_law hd time_large ho inp time_pos (Replace.time_small time_pos slow) small
  have c1 := null_of_law law (φ := fun y => y.1 ((),1)-y.1 ((),0)) (by fun_prop) (by simp)
  have pw : Tendsto (fun n => time n^(-(1/16):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp time_large
  have b : ∀ᶠ x in inProbability (tiltedLaw d time) atTop, matrixBend (tiltedQ d (time x.1) (u x.1) x.2)
      (Closing.scale x.1) (time x.1) < 1/12*time x.1^(-(1/16):ℝ) := by
    refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/32)).comp time_large))
    filter_upwards [bend_tail (κ := 1/16) hd time_large ho inp scale_pos time_pos (by norm_num) rate' ()
      (c := 1/12) (by norm_num) (by norm_num)] with n h
    simp only [not_lt]
    exact h.trans_eq (by simp only [Function.comp_apply]; norm_num)
  have lim := (c1.abs.add ((pw.comp tendsto_index).const_mul 4))
  rw [abs_zero, mul_zero, add_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [b] with ⟨n, A⟩ b
  have T0 := time_pos n
  have t1 : time n^(-(1/48):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num)
  have t3 : (time n^(-(1/48):ℝ))^3 = time n^(-(1/16):ℝ) := by rw [← Real.rpow_mul_natCast T0.le]; norm_num
  obtain ⟨p, e, -⟩ := list_of_bend (tiltedQ d (time n) (u n) A) (scale_pos n) T0 ((d:ℝ)/(d-1)) t1
    (by rw [t3]; linarith) (Real.rpow_nonneg T0.le _)
  obtain ⟨-, m, -⟩ := list_norms (scale_pos n) T0 fun j => (p j).1
  have f : inverse d (u n) 0 n A = (time n:ℂ) • ((Closing.scale n:ℂ)⁻¹ • tiltedQ d (time n) (u n) A)⁻¹ := by
    rw [inverse_eq, nearby]; simp
  have g2 : (primary (d:ℝ) time Closing.scale z o n A).1 ((),1)-(primary (d:ℝ) time Closing.scale z o n A).1 ((),0) =
      matrixTest (tiltedQ d (time n) (u n) A) (Closing.scale n) (time n) 2-
        matrixTest (tiltedQ d (time n) (u n) A) (Closing.scale n) (time n) 1+d/(d-1) := by
    simp [primary, traceVector, z, o]; ring_nf
  have g1 : (primary (d:ℝ) time Closing.scale z o n A).1 ((),0) =
      matrixTest (tiltedQ d (time n) (u n) A) (Closing.scale n) (time n) 1+d/(d-1) := by
    simp [primary, traceVector, z, o]
  rw [← g2, ← g1] at e
  rw [f, m]
  simp only [add_sub_cancel_left, Real.norm_eq_abs, Function.comp_apply]
  exact e.trans (by linarith)

/-- **The law of the trace and the score.** -/
theorem trace_law_moving : TendstoInDistribution (fun n A => (‖inverse d (u n) 0 n A‖^2-time n, S d time n A)) atTop id
    (tiltedLaw d time) (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) := by
  let z : Unit → ℕ → ℂ := fun _ => u
  let o : Unit → ℕ → ℝ := fun _ _ => 0
  have ho : ∀ r n, |o r n| ≤ 0 := by simp [o]
  have rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n := .of_forall fun n r => by simp [z, o, hu]
  have inp := sparse_balance hd ho rad (TraceLaw.entrance hd ho rad)
  have small := small_of_rate time_pos time_large inp (by norm_num) rate'
  have law := entrance_law hd time_large ho inp time_pos (Replace.time_small time_pos slow) small
  have law' := law.continuous_comp (g := fun y => (y.1 ((),0), y.2)) (by fun_prop)
  refine law_shift (X := fun n A => ((primary d time Closing.scale z o n A).1 ((),0), S d time n A)) law' ?_
  have p := ((trace_primary_moving hd hu).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  exact p.congr fun x => by rw [Prod.mk_sub_mk, sub_self]

/-- The trace differs from T by at most a √T with high probability, for every a > 0. -/
theorem trace_tight {a : ℝ} (ha : 0 < a) : ∀ᶠ x in inProbability (tiltedLaw d time) atTop,
    |‖inverse d (u x.1) 0 x.1 x.2‖^2-time x.1| ≤ a*√(time x.1) := by
  refine eventually_inProbability.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨K, hK, h⟩ := tight_of_law (trace_law_moving hd hu) (half_pos hε)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  filter_upwards [((Real.tendsto_sqrt_atTop.comp time_large).const_mul_atTop ha).eventually_ge_atTop C] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  refine ((measureReal_mono (s₂ := {A | _ ∉ K}) fun A hA hK => (hA : ¬ _) ?_).trans (h n)).trans_lt (half_lt_self hε)
  exact ((norm_fst_le _).trans (hC _ hK)).trans hn

end Moving

variable {u : ℂ} (hu : ‖u‖ = 1)
include hd hu

/-- The primary-coordinate comparison for a fixed reference direction. -/
theorem trace_primary : Tendsto (fun x : Σ n, Sample n => ‖inverse d u 0 x.1 x.2‖^2-time x.1-
    (primary d time Closing.scale (fun (_ : Unit) _ => u) (fun _ _ => 0) x.1 x.2).1 ((),0))
      (inProbability (tiltedLaw d time) atTop) (𝓝 0) :=
  trace_primary_moving hd (u := fun _ => u) (fun _ => hu)

/-- The law of the trace and the score for a fixed reference direction. -/
theorem trace_law : TendstoInDistribution (fun n A => (‖inverse d u 0 n A‖^2-time n, S d time n A)) atTop id
    (tiltedLaw d time) (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) :=
  trace_law_moving hd (u := fun _ => u) (fun _ => hu)

end SparseEdge.Nearby
