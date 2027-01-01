module

public import SparseEdge.Entrance.Sparse
public import SparseEdge.Rate.Microscopic
public import SparseEdge.Walks.Interface
public import SparseEdge.Walks.LimitPair
public import SparseEdge.Walks.Moment
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

@[expose] public section


/-! # The traces and the walk statistic converge to a pair (P, S)

The argument of `Entrance/Sparse` with the walk statistic in place of the number of edges. By `WalkBalance` all
primary coordinates U_α satisfy the same equation for waves, and the constant in front of the derivative in the
statistic is σ = `walkVar d k`. So

    E exp(i(ξ·U+tS)) = exp(-ξ̄²/(2(d-1))-σξ̄t) E exp(itS)+o(1),   ξ̄ = ∑ ξ_α.

The law of S is not computed. Along a sequence of sizes on which it converges, (U,S) converges to ((P,…,P),S), where P
is Gaussian with variance 1/(d-1). The second moment of S is at most σ in the limit, and `pair_gap` bounds E|P-S|²
(`walk_pair`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Process SingularValues

/-- A sequence of laws of random variables with bounded second moments is tight. -/
lemma tight_of_square {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {C : ℝ} (h : ∀ i, ∫ w, X i w^2 ∂P i ≤ C) :
    IsTightMeasureSet (range fun i => (P i).map (X i)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε e => ?_
  obtain ⟨δ, d0, dε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 e
  have d0 : (0:ℝ) < δ := NNReal.coe_pos.2 (ENNReal.coe_pos.1 d0)
  have C0 : 0 ≤ C := (integral_nonneg fun w => sq_nonneg _).trans (h 0)
  let M := √(C/δ)+1
  have M0 : 0 < M := by positivity
  have hM : C/δ ≤ M^2 := by
    have := Real.sq_sqrt (div_nonneg C0 d0.le)
    simp only [M]; nlinarith [Real.sqrt_nonneg (C/δ)]
  refine ⟨Icc (-M) M, isCompact_Icc, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Measure.map_apply .of_discrete measurableSet_Icc.compl]
  refine le_trans (measure_mono fun w hw => ?_) (le_trans ?_ dε.le) (b := P i {w | M^2 ≤ X i w^2})
  · have : ¬|X i w| ≤ M := fun h => hw (abs_le.1 h)
    rw [mem_ofPred_eq, ← sq_abs (X i w)]
    exact pow_le_pow_left₀ M0.le (not_le.1 this).le 2
  · rw [← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have m := mul_meas_ge_le_integral_of_nonneg (μ := P i) (.of_forall fun w => sq_nonneg (X i w)) .of_finite (M^2)
    rw [div_le_iff₀ d0] at hM
    refine le_of_mul_le_mul_left (m.trans ((h i).trans hM)) (by positivity)

/-- A tight sequence of laws has a convergent subsequence. -/
lemma subseq_of_tight {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} (h : IsTightMeasureSet (range fun i => (μ i : Measure E))) :
    ∃ (ν : ProbabilityMeasure E) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ν) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  obtain ⟨ν, -, ψ, hψ, lim⟩ := (isCompact_closure_of_isTightMeasureSet (S := range μ)
    (h.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))).tendsto_subseq
      fun i => subset_closure (mem_range_self i)
  exact ⟨ν, ψ, hψ, lim⟩

/-- A convergent sequence of laws is tight. -/
lemma tight_of_tendsto {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun i => (μ i : Measure E)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have : T2Space (ProbabilityMeasure E) := TopologicalSpace.t2Space_of_metrizableSpace
  refine (isTightMeasureSet_of_isCompact_closure (S := insert ν (range μ))
    (by rw [h.isCompact_insert_range.isClosed.closure_eq]; exact h.isCompact_insert_range)).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨μ i, .inr ⟨i, rfl⟩, rfl⟩

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ} {T a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
  {e D : ℕ → ℝ} {k : ℕ}

/-- The walk statistic of the thinned matrix. -/
abbrev thinStat (d : ℝ) (T : ℕ → ℝ) (k n : ℕ) : Sample n → ℝ := walkStat d (tilt d (T n) n) k

/-- The law of the walk statistic of the thinned matrix. -/
def thinLaw (d : ℝ) (T : ℕ → ℝ) (k n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(tiltedLaw d T n).map (thinStat d T k n), inferInstance⟩

/-- The primary coordinates and the walk statistic of the thinned matrix. -/
abbrev walkVector (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) (k : ℕ) :
    ∀ n, Sample n → (Γ × Fin 3 → ℝ) × ℝ :=
  traceVector (fun r n => tiltedQ d (T n) (z r n)) a T o (d/(d-1)) (thinStat d T k)

/-- The laws of the walk statistic have limits along subsequences. -/
lemma thin_subseq (hd : 0 < d) (slow : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0)) (k : ℕ) (φ : ℕ → ℕ) :
    ∃ (η : ProbabilityMeasure ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun i => thinLaw d T k (φ (ψ i))) atTop (𝓝 η) := by
  obtain ⟨C, hC⟩ := (walkStat_second_moment_tilted hd slow k).bddAbove_range
  exact subseq_of_tight (μ := fun i => thinLaw d T k (φ i))
    (tight_of_square (P := fun i => tiltedLaw d T (φ i)) (X := fun i => thinStat d T k (φ i))
      fun i => hC ⟨φ i, rfl⟩)

/-- **The entrance law with the walk statistic.** -/
theorem walk_pair [Nonempty Γ] (hd : 1 < d) (ht : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    (slow : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0)) (ho : ∀ r i, |o r i| ≤ O)
    (small : Tendsto (fun n => e n+D n/T n) atTop (𝓝 0)) (inp : ∀ᶠ n in atTop, WalkBalance d T a z o e D k n)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {η : ProbabilityMeasure ℝ}
    (conv : Tendsto (fun i => thinLaw d T k (φ i)) atTop (𝓝 η)) :
    ∃ μ : ProbabilityMeasure (ℝ × ℝ), (μ : Measure (ℝ × ℝ)).map Prod.fst = gaussianReal 0 (1/(d-1)).toNNReal ∧
      Integrable (fun x => (x.1-x.2)^2) (μ : Measure (ℝ × ℝ)) ∧
      ∫ x, (x.1-x.2)^2 ∂(μ : Measure (ℝ × ℝ)) ≤ (1/d)^k/(d-1) ∧
      TendstoInDistribution (fun i => walkVector d T a z o k (φ i)) atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2))
        (fun i => tiltedLaw d T (φ i)) (μ : Measure (ℝ × ℝ)) := by
  have v0 : 0 ≤ 1/(d-1) := div_nonneg zero_le_one (by linarith)
  let ψ (t : ℝ) : ℂ := charFun (η : Measure ℝ) t
  have score (t : ℝ) : Tendsto (fun i => ∫ w, Complex.exp ((t*thinStat d T k (φ i) w : ℝ)*Complex.I)
      ∂tiltedLaw d T (φ i)) atTop (𝓝 (ψ t)) := by
    refine (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 conv t).congr fun i => ?_
    rw [charFun_apply_real]
    refine (integral_map Measurable.of_discrete.aemeasurable (by fun_prop)).trans ?_
    simp only [Complex.ofReal_mul]
  have cut_le (n) (w : Sample n) : cutoff d T a z n w ≤ 1 := (cut_mem _ _).2
  have loss : Tendsto (fun i => ∫ w, 1-cutoff d T a z (φ i) w ∂tiltedLaw d T (φ i)) atTop (𝓝 0) := by
    refine (squeeze_zero' (.of_forall fun n => integral_nonneg fun w => sub_nonneg.2 (cut_le n w)) ?_ small).comp hφ
    filter_upwards [inp] with n i
    exact (cutoff_loss (Γ := Γ) i.trace).trans (le_add_of_nonneg_right (div_nonneg (by linarith [i.crude]) (ht n).le))
  have wave (ξ : Γ × Fin 3 → ℝ) (t : ℝ) : Tendsto (fun i => ∫ w, Complex.exp (((∑ j, ξ j*
      (walkVector d T a z o k (φ i) w).1 j+t*(walkVector d T a z o k (φ i) w).2 : ℝ) : ℂ)*Complex.I)
      ∂tiltedLaw d T (φ i)) atTop
      (𝓝 (Complex.exp (-(1/(d-1)*(∑ j, ξ j)^2/2+walkVar d k*t*∑ j, ξ j) : ℝ)*ψ t)) := by
    obtain ⟨C, hC⟩ := statistic_wave (Γ := Γ) hd O (walkVar d k) ξ t
    refine wave_char (P := fun i => tiltedLaw d T (φ i)) (X := fun i => walkVector d T a z o k (φ i)) (ξ := ξ) (t := t)
      (r := walkVar d k) (C := C) v0 (χ := fun i => cutoff d T a z (φ i)) (E := fun i => e (φ i)+D (φ i)/T (φ i))
      (fun i w => cut_le _ w) loss (score t) (small.comp hφ) ?_
    filter_upwards [hφ.eventually inp, (hT.comp hφ).eventually_ge_atTop 1] with i h hn y hy j
    obtain ⟨Om, q⟩ := h.identity
    exact hC (T := T) (a := a) (z := z) (o := o) (s := thinStat d T k) (n := φ i) (fun r => ho r _) hn h.small.1
      h.small.2 h.crude q y hy j
  have cψ : Continuous ψ := continuous_charFun
  let j : Γ × Fin 3 := (Classical.arbitrary Γ, 0)
  obtain ⟨μ, hμ⟩ := exists_pair (P := fun i => tiltedLaw d T (φ i))
    (X := fun i w => ((walkVector d T a z o k (φ i) w).1 j, (walkVector d T a z o k (φ i) w).2))
    (fun i => .of_discrete)
    (f := fun x t => Complex.exp (-(1/(d-1)*x^2/2+walkVar d k*t*x) : ℝ)*ψ t) (by fun_prop) fun x t => by
      simpa [Pi.single_apply] using wave (Pi.single j x) t
  have low (h : ℝ) : 1-walkVar d k*h^2/2 ≤ (ψ (-h)).re := by
    have m := ((walkStat_second_moment_tilted (zero_lt_one.trans hd) slow k).comp hφ).mul_const (h^2)
      |>.div_const 2 |>.const_sub 1
    refine le_of_tendsto_of_tendsto m ((Complex.continuous_re.tendsto _).comp (score (-h))) (.of_forall fun i => ?_)
    have r := integral_re (Integrable.of_finite (μ := tiltedLaw d T (φ i))
      (f := fun w => Complex.exp ((-h*thinStat d T k (φ i) w : ℝ)*Complex.I)))
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at r
    simp only [Function.comp_apply]
    rw [← r]
    have b (w : Sample (φ i)) : 1-thinStat d T k (φ i) w^2*h^2/2 ≤ Real.cos (-h*thinStat d T k (φ i) w) := by
      refine le_trans (le_of_eq ?_) (Real.one_sub_sq_div_two_le_cos)
      ring
    have := FiniteMean.mono (P := tiltedLaw d T (φ i)) b
    mean_simp at this
    exact this
  obtain ⟨int, gap⟩ := pair_gap (μ := μ) (v := 1/(d-1)) (σ := walkVar d k) (m := fun h => (ψ (-h)).re) (fun h => by
    rw [hμ, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    congr 2; ring) low
  refine ⟨μ, pair_gaussian v0 fun x => ?_, int, gap.trans_eq (walkVar_gap hd k),
    diagonal_law (fun i => .of_discrete) fun ξ t => ?_⟩
  · rw [hμ]; simp [ψ]
  · exact (wave ξ t).trans_eq (by rw [← hμ]; rfl)

end SparseEdge.Walks
