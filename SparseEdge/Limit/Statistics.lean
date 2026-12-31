module

public import SparseEdge.Limit.Cauchy
public import SparseEdge.Limit.Regular
public import SparseEdge.Assembly.Tight

@[expose] public section


/-! # The statistics of the edge points of Gaussian matrices converge

Let f_1, ..., f_k be test functions and X_m the vector of the sums of f_i over the points √m (λ_j(G/√m) - 1). The Ginibre
pencils along two sequences of sizes a_n, b_n → ∞ have the same counts (`edge_same`), because the counts form a Cauchy
sequence, and each satisfies the assumptions of the comparison of zeros (`edge_input`). So E F(X_a) - E F(X_b) → 0 for
bounded Lipschitz F, that is, E F(X_m) is a Cauchy sequence (`statistics_cauchy`). The sizes m need not be even. The sums
are tight (`statistics_tight`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Eigen Assembly Pencil

/-- A sequence is a Cauchy sequence if it has the same limits along any two sequences of indices. -/
lemma cauchy_of_pairs {u : ℕ → ℝ} (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
    Tendsto (fun n => u (a n)-u (b n)) atTop (𝓝 0)) : CauchySeq u := by
  by_contra c
  rw [Metric.cauchySeq_iff] at c
  push Not at c
  obtain ⟨ε, ε0, c⟩ := c
  choose a ha b hb far using c
  have := h a b (tendsto_atTop_mono ha tendsto_id) (tendsto_atTop_mono hb tendsto_id)
  obtain ⟨n, hn⟩ := (this.norm.eventually_lt_const (by simpa using ε0)).exists
  exact (far n).not_gt (by rwa [Real.dist_eq])

variable {N : Noise} (hN : N = complexNoise ∨ N = realNoise)
include hN

/-- The means of smooth functions of the counts converge. -/
theorem edge_counts {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℂ} {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (closed : ∀ i, ∃ j, w j = conj (w i) ∧ κ j = κ i) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    CauchySeq fun m : ℕ => ∫ g, F (fun i => reg (κ i) (pencil (edgeMatrix N m g) (edgeSlope m) (w i))) ∂std _ := by
  choose σ hσ hκσ using closed
  have c : CauchySeq fun m : ℕ => pencilMean N κ F √(m:ℝ) (Ginibre.slopeLevels 1 √(m:ℝ) 0 m w) := by
    rcases hN with rfl | rfl
    · exact counts_cauchy (.circular complex_square κ) hκ hF hs norm_one fun m => closed_zero _ _
    · exact counts_cauchy (.real hκσ) hκ hF hs norm_one fun m _ q =>
        Ginibre.slope_conj (map_one _) _ _ _ (hσ q)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete c
  refine (hL.congr' ((eventually_gt_atTop 0).mono fun m hm => ?_)).cauchySeq
  have T0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  exact integral_congr_ae (.of_forall fun g => congrArg F (funext fun i => congrArg (reg (κ i))
    (Ginibre.slope_pencil N 1 T0 (by simpa using T0) m w i g).symm))

/-- **Two sequences of sizes have the same counts.** -/
theorem edge_same {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    SameCounts (fun n => std (Fin (a n) × Fin (a n) × Fin N.c)) (fun n => std (Fin (b n) × Fin (b n) × Fin N.c))
      (fun n (_ : Unit) => edgeMatrix N (a n)) (fun n (_ : Unit) => edgeMatrix N (b n)) (fun n _ => edgeSlope (a n))
      (fun n _ => edgeSlope (b n)) (fun _ _ => 0) (fun _ _ => 0) := by
  intro k w κ hκ closed F hF hs τ
  have c := edge_counts hN (w := fun q : Unit × Fin k => w q.2) (κ := fun q => κ q.2) (fun q => hκ q.2)
    (fun q => (closed q.2).elim fun j h => ⟨(q.1, j), h⟩) hF hs
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete c
  have d := (Complex.continuous_ofReal.tendsto _).comp ((hL.comp ha).sub (hL.comp hb))
  rw [sub_self, Complex.ofReal_zero] at d
  refine d.congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    Complex.ofReal_sub, ← integral_complex_ofReal]

/-- The Ginibre pencils along a sequence of sizes, in the setting of `Ginibre.Model`. -/
lemma edge_model {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Ginibre.Model (fun _ : Unit => N) 1 (fun n => std (Fin (a n) × Fin (a n) × Fin N.c)) (fun n => √(a n:ℝ)) a
      (fun _ => 1) (fun _ _ _ => 0) (fun _ _ g => g) where
  kind _ := by rcases hN with rfl | rfl; exacts [⟨_, kind_complex⟩, ⟨_, kind_real⟩]
  c_pos := one_pos
  T_lim := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  size n := by simp
  unit _ := norm_one
  measurable_p _ _ := measurable_const
  measurable_G _ _ := measurable_id
  small _ _ _ := by rw [abs_zero]; positivity
  gauss _ _ := Measure.map_id
  indep _ _ := indepFun_const_left _ _
  moment _ := ⟨1, .of_forall fun n => by simp⟩

/-- **The assumptions of the comparison of zeros** hold along each sequence of sizes. -/
theorem edge_input {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    SplitInput (fun n => std (Fin (a n) × Fin (a n) × Fin N.c)) (fun n (_ : Unit) => edgeMatrix N (a n))
      (fun n _ => edgeSlope (a n)) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ => 1) fun n => (1/√(a n:ℝ) : ℝ) :=
  (edge_model hN ha).input (fun _ => measurable_const) (fun ε hε => ⟨0, by simp [hε.le]⟩) le_rfl fun _ t ε hε =>
    (edge_log hN one_pos t ε hε).imp fun _ h => ha.eventually h

omit hN in
/-- The zeros of the pencil are the edge points of the matrix -G. -/
lemma edge_zeros {m : ℕ} (hm : 0 < m) (g : Fin m × Fin m × Fin N.c → ℝ) (f : ℂ → ℝ) :
    ((pencilZeros (edgeMatrix N m g) (edgeSlope m)).map f).sum = statistic f (ginibrePoints N (-g)) := by
  have T0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have := model_points T0 one_pos (p := 0) (by simpa using T0) hm (norm_one (α := ℂ)) N g f
  have l : (fun w : ℂ => f (conj (1:ℂ)*w/(√(1:ℝ) : ℝ))) = f := by funext w; simp
  rw [l] at this
  refine this.trans (congrArg (statistic · _) (funext fun x => ?_))
  simp [dilation, drift, div_self T0.ne']

omit hN in
/-- A mean over the zeros of the pencil is a mean over the edge points. -/
lemma edge_mean {m k : ℕ} (hm : 0 < m) {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : (Fin k → ℝ) →ᵇ ℝ) :
    ∫ g, F (fun i => ((pencilZeros (edgeMatrix N m g) (edgeSlope m)).map (f i)).sum) ∂std _ =
      ∫ g, F (fun i => statistic (f i) (ginibrePoints N g)) ∂std (Fin m × Fin m × Fin N.c) := by
  simp only [edge_zeros hm]
  have s := noise_symmetric (Fin m × Fin m × Fin N.c)
  conv_rhs => rw [← s.map_eq]
  exact (integral_map s.measurable.aemeasurable (F.continuous.measurable.comp
    (Measurable.of_eval fun i => measurable_ginibre N (tf i))).aestronglyMeasurable).symm

/-- **The statistics of the edge points converge**: the means of bounded Lipschitz functions form Cauchy sequences. -/
theorem statistics_cauchy {k : ℕ} {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : (Fin k → ℝ) →ᵇ ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    CauchySeq fun m : ℕ => ∫ g, F (fun i => statistic (f i) (ginibrePoints N g)) ∂std (Fin m × Fin m × Fin N.c) := by
  refine cauchy_of_pairs fun a b ha hb => ?_
  let F' : ℝ × (Fin k → ℝ) →ᵇ ℝ := F.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hF' : LipschitzWith L F' := by
    have := hF.comp (LipschitzWith.prod_snd (α := ℝ) (β := Fin k → ℝ))
    rwa [mul_one] at this
  refine (zeros_same_functional (edge_input hN ha) (edge_input hN hb) (edge_same hN ha hb) (fun _ => ()) f tf F'
    hF').congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, hb.eventually_gt_atTop 0] with n h1 h2
  exact congr_arg₂ (· - ·) (edge_mean h1 tf F) (edge_mean h2 tf F)

/-- **The statistics are tight.** -/
theorem statistics_tight {f : ℂ → ℝ} (tf : Test f) :
    BoundedInLaw (fun m => std (Fin m × Fin m × Fin N.c)) fun _ g => statistic f (ginibrePoints N g) := fun ε hε => by
  obtain ⟨C, hC⟩ := zeros_tight (edge_input hN tendsto_id) () tf ε hε
  refine ⟨C, (hC.and (eventually_gt_atTop 0)).mono fun m ⟨h, m0⟩ => ?_⟩
  simp only [id, edge_zeros m0] at h
  have s := noise_symmetric (Fin m × Fin m × Fin N.c)
  exact (s.measureReal_preimage (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_ginibre N tf))).nullMeasurableSet).symm.trans_le h

end SparseEdge.Limit
