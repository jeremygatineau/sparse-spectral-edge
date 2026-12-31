module

public import SparseEdge.Perron.Gap
public import SparseEdge.Walks.Main

@[expose] public section


/-! # Exchanging the growth rate for the Perron root in the joint law

Two estimates for a bounded function Φ of the configurations and of one number, Lipschitz in the number.

* `state_swap`: in the mean of Φ the growth rate of the number of walks may be replaced by the Perron root, with an
  error that tends to zero as n → ∞ and then k → ∞. This follows from `perron_sub_growth_eventually`.
* `mixture_swap`: in the limit law over a pair (P,S) with E|P-S|² small, S may be replaced by P. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron
open Walks MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ]

/-- The configurations {n^(3/4) s_j(A/√d-z_{r,n} I)} together with the Perron root. -/
def perronState (d : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) : State Γ :=
  (fun r => cloud (scaled d scale z n r A), perron d A)

/-- The law of the pair (P,P), P ~ N(0,1/(d-1)). -/
def doubled (d : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(radiusLaw d).map fun x => (x, x), (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

lemma doubled_integral (d : ℝ) {h : ℝ × ℝ → ℝ} (ch : Continuous h) :
    ∫ x, h x ∂(doubled d : Measure (ℝ × ℝ)) = ∫ x, h (x, x) ∂radiusLaw d :=
  integral_map (by fun_prop) ch.aestronglyMeasurable

omit [Fintype Γ] in
/-- Close random variables have close means of Φ. -/
lemma state_swap {d : ℝ} (hd : 1 < d) (z : Γ → ℕ → ℂ) {Φ : State Γ → ℝ} {L M : ℝ}
    (lip : ∀ c x y, |Φ (c, x)-Φ (c, y)| ≤ L*|x-y|) (bdd : ∀ y, |Φ y| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
      |∫ A, Φ (perronState d z n A) ∂bernoulliMatrix n (edgeProb d.toNNReal n)-
        ∫ A, Φ (walkState d scale z k n A) ∂bernoulliMatrix n (edgeProb d.toNNReal n)| ≤ ε := by
  have L0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (lip default 1 0)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bdd default)
  let a := ε/(2*(L+1))
  have a0 : 0 < a := by positivity
  let η := ε/(2*(2*M+1))
  have η0 : 0 < η := by positivity
  have lim : Tendsto (fun k : ℕ => (1/d)^k/((d-1)*a^2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/d) (by positivity)
      ((div_lt_one (by linarith)).2 hd)).div_const ((d-1)*a^2)
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 (lim.eventually_lt_const η0)
  refine ⟨max k₀ 1, fun k hk => ?_⟩
  filter_upwards [perron_sub_growth_eventually hd ((le_max_right _ _).trans hk) a0 (h₀ k ((le_max_left _ _).trans hk))]
    with n hn
  let bad : Set (Sample n) := {A | a ≤ |perron d A-growth d k A|}
  have p (A : Sample n) : |Φ (perronState d z n A)-Φ (walkState d scale z k n A)| ≤ L*a+2*M*bad.indicator 1 A := by
    by_cases h : A ∈ bad
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      have := (abs_sub _ _).trans (add_le_add (bdd (perronState d z n A)) (bdd (walkState d scale z k n A)))
      have : 0 ≤ L*a := by positivity
      linarith
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      exact (lip _ _ _).trans (mul_le_mul_of_nonneg_left (not_le.1 h).le L0)
  rw [← FiniteMean.sub]
  integrate p
  rw [integral_indicator_one bad.toFinite.measurableSet]
  have e1 : L*a ≤ ε/2 := by
    simp only [a]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have e2 : 2*M*η ≤ ε/2 := by
    simp only [η]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have : 2*M*(bernoulliMatrix n (edgeProb d.toNNReal n)).real bad ≤ 2*M*η := by gcongr
  linarith

variable {Z : Γ → Noise} {ϑ o : Γ → ℝ} {c d : ℝ}

/-- The mean over a piece of the mixture. -/
lemma piece_integral (Φ : State Γ →ᵇ ℝ) (x : ℝ × ℝ) : ∫ y, Φ y ∂(piece Z o c x : Measure (State Γ)) =
    ∫ w, Φ (w, x.2) ∂Measure.pi fun r => (gaussLaw (Z r) (x.1-o r) c : Measure Cloud) := by
  change ∫ y, Φ y ∂((Measure.pi fun r => (gaussLaw (Z r) (x.1-o r) c : Measure Cloud)).prod (Measure.dirac x.2)) = _
  rw [integral_prod _ (Φ.integrable _)]
  simp only [integral_dirac]

/-- **The limit law depends little on S-P.** -/
lemma mixture_swap [DecidableEq Γ] (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (Φ : State Γ →ᵇ ℝ) {L : ℝ}
    (lip : ∀ c x y, |Φ (c, x)-Φ (c, y)| ≤ L*|x-y|) {μ : ProbabilityMeasure (ℝ × ℝ)}
    (fst : (μ : Measure (ℝ × ℝ)).map Prod.fst = radiusLaw d)
    (int : Integrable (fun x => (x.1-x.2)^2) (μ : Measure (ℝ × ℝ))) {s : ℝ} (s0 : 0 < s)
    (gap : ∫ x, (x.1-x.2)^2 ∂(μ : Measure (ℝ × ℝ)) ≤ s^2) :
    |∫ y, Φ y ∂(mixtureOf o h hc (μ : Measure (ℝ × ℝ)) : Measure (State Γ))-
      ∫ y, Φ y ∂(mixtureOf o h hc (doubled d : Measure (ℝ × ℝ)) : Measure (State Γ))| ≤ L*s := by
  let m (x : ℝ × ℝ) := ∫ y, Φ y ∂(piece Z o c x : Measure (State Γ))
  have cm : Continuous m :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).comp (piece_continuous o h hc)
  have bm (x) : ‖m x‖ ≤ ‖Φ‖ := Φ.norm_integral_le_norm _
  have L0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (lip default 1 0)
  have close (x : ℝ × ℝ) : ‖m x-m (x.1, x.1)‖ ≤ L*|x.1-x.2| := by
    simp only [m, piece_integral]
    have i (t : ℝ) : Integrable (fun w : Γ → Cloud => Φ (w, t))
        (Measure.pi fun r => (gaussLaw (Z r) (x.1-o r) c : Measure Cloud)) :=
      (Φ.compContinuous ⟨fun w => (w, t), by fun_prop⟩).integrable _
    rw [← integral_sub (i _) (i _)]
    refine (norm_integral_le_of_norm_le_const (C := L*|x.1-x.2|) (.of_forall fun w => ?_)).trans_eq (by simp)
    rw [abs_sub_comm x.1]
    exact lip w _ _
  rw [mixtureOf_integral, mixtureOf_integral, doubled_integral d cm, ← fst,
    integral_map measurable_fst.aemeasurable (by fun_prop), ← integral_sub (.of_bound cm.aestronglyMeasurable _
      (.of_forall bm)) (.of_bound (by fun_prop) _ (.of_forall fun x => bm (x.1, x.1))), ← Real.norm_eq_abs]
  have f : Continuous fun x : ℝ × ℝ => x.1-x.2 := by fun_prop
  have ia : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ : Measure (ℝ × ℝ)) :=
    ((memLp_two_iff_integrable_sq f.aestronglyMeasurable).2 int).integrable one_le_two |>.abs
  refine (norm_integral_le_of_norm_le (ia.const_mul L) (.of_forall close)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mean_abs_le f.aestronglyMeasurable int s0 gap) L0

end SparseEdge.Perron
