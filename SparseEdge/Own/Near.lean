module

public import SparseEdge.Assembly.Radius
public import SparseEdge.Assembly.Model
public import SparseEdge.Nearby.DataLaw
public import SparseEdge.Perron.Traces
public import SparseEdge.Walks.Main

@[expose] public section


/-! # The random edge and the walk statistic of the thinned matrix

The points of the thinned matrix at every direction are moved by P_n = ‖T K⁻¹‖² - T, computed at the shift 1.
For large k this number is close to the walk statistic S^(k) of the thinned matrix (`common_near_walks`): for
a, η > 0 and all large k, Pr(|P_n - S_n^(k)| > a) ≤ η for all large n.

The proof is by subsequences. Along a subsequence S^(k) converges in law. Then the pair (P_n, S_n^(k))
converges in law to a pair (P,S) with E|P-S|² ≤ d⁻ᵏ/(d-1) (`Walks.walk_pair`), and the first coordinate of
that theorem is P_n up to a small error (`Nearby.trace_primary`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Own
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Closing Walks Nearby Assembly

variable {d : ℝ≥0}

/-- The first coordinate of the entrance law at the shift 1. -/
def firstTrace (d : ℝ) (n : ℕ) (A : Sample n) : ℝ :=
  (primary d time scale (fun (_ : Unit) _ => 1) (fun _ _ => 0) n A).1 ((),0)

/-- The limsup bound at each fixed walk length, after truncating the radius. -/
theorem radial_walk_bound (hd : 1 < (d:ℝ)) {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) {a η : ℝ} (ha : 0 < a)
    (hη : (1/(d:ℝ))^k/((d:ℝ)-1)/a^2 < η) : ∀ᶠ n in atTop,
    (tiltedLaw d time n).real {A | a ≤ |radial d u n A-thinStat d time k n A|} ≤ η := by
  have d0 : 0 < (d:ℝ) := by linarith
  let V := (1/(d:ℝ))^k/((d:ℝ)-1)
  have cont : ContinuousAt (fun x : ℝ => V/x^2) a := by fun_prop (disch := positivity)
  obtain ⟨b, hb, b0, ba⟩ := (((cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hη)).and (Ioo_mem_nhdsLT ha)).exists
  change V/b^2 < η at hb
  let e₀ := (η-V/b^2)/2
  have e0 : 0 < e₀ := by unfold e₀; linarith
  have close := (radial_common hd hu).and (Metric.tendsto_nhds.1 (trace_primary hd hu) (a-b) (sub_pos.2 ba))
  by_contra bad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 bad)
  let z : Unit → ℕ → ℂ := fun _ _ => u
  have oz : offset z = fun _ _ => 0 := by funext r n; simp [offset, z, hu]
  obtain ⟨e, D, sm, bal⟩ := (walk_inputs (v := fun _ => u) (p := fun _ => 0) hd z (by simp [hu])
    (fun _ => tendsto_const_nhds) (fun r l h => (h (Subsingleton.elim r l)).elim) (by simp [oz]) k).balance
  rw [oz] at bal
  obtain ⟨ζ, ψ, hψ, stat⟩ := thin_subseq d0 time_slow k φ
  have hθ : Tendsto (fun i => φ (ψ i)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨μ, -, int, gap, law⟩ := walk_pair hd time_pos time_large time_slow (O := 0) (by simp) sm bal hθ stat
  let h (x : ℝ) : ℝ := min (x^2/b^2) 1
  have h0 (x) : 0 ≤ h x := le_min (by positivity) zero_le_one
  let H : ℝ →ᵇ ℝ := .ofNormedAddCommGroup h (by fun_prop) 1 fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact min_le_right _ _
  have law' := law.continuous_comp (g := fun y : (Unit × Fin 3 → ℝ) × ℝ => y.1 ((),0)-y.2) (by fun_prop)
  have lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ law'.forall_aemeasurable
    law'.aemeasurable_limit).1 law' H
  have up : ∫ x : ℝ × ℝ, H (x.1-x.2) ∂(μ : Measure (ℝ × ℝ)) ≤ V/b^2 := by
    refine (integral_mono_of_nonneg (.of_forall fun x => h0 _) (int.div_const (b^2))
      (.of_forall fun x => min_le_left _ _)).trans ?_
    rw [integral_div]; exact div_le_div_of_nonneg_right gap (sq_nonneg _)
  obtain ⟨i, hi, hi'⟩ := ((lim.eventually_le_const (show _ < V/b^2+e₀ from lt_add_of_le_of_pos up e0)).and
    (hθ.eventually ((eventually_inProbability.1 close).eventually_le_const e0))).exists
  let n := φ (ψ i)
  let Q := tiltedLaw d time n
  let X (A : Sample n) := (primary d time scale z (fun _ _ => 0) n A).1 ((),0)
  let S := {A : Sample n | b ≤ |X A-thinStat d time k n A|}
  have small : Q.real S ≤ V/b^2+e₀ := by
    refine le_trans ?_ hi
    change Q.real S ≤ ∫ A, h (X A-thinStat d time k n A) ∂Q
    rw [← integral_indicator_one (Set.toFinite S).measurableSet]
    refine integral_mono .of_finite .of_finite fun A => ?_
    by_cases c : A ∈ S
    · rw [Set.indicator_of_mem c, Pi.one_apply]
      refine le_min ((one_le_div (by positivity)).2 ?_) le_rfl
      simpa using pow_le_pow_left₀ b0.le (show b ≤ |X A-thinStat d time k n A| from c) 2
    · rw [Set.indicator_of_notMem c]; exact h0 _
  apply hbad (ψ i)
  refine (measureReal_mono fun A hA => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hi' small).trans_eq (by unfold e₀; ring)))
  by_contra c
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at c
  have eq : radial d u n A = common d u n A := c.1.1
  have p : dist (common d u n A-X A) 0 < a-b := c.1.2
  rw [Real.dist_eq, sub_zero] at p
  have q : |X A-thinStat d time k n A| < b := not_le.1 c.2
  change a ≤ |radial d u n A-thinStat d time k n A| at hA
  rw [eq] at hA
  linarith [abs_sub_le (common d u n A) (X A) (thinStat d time k n A)]

/-- The first coordinate of the entrance law is close to the walk statistic for large k. -/
lemma primary_near_walks {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (i : Γ) {O : ℝ} (ho : ∀ r n, |offset z r n| ≤ O)
    {Z : Γ → Noise} (inp : ∀ k, WalkInputs d k z Z) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) : ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
    (tiltedLaw d time n).real {A | a < |(primary d time scale z (offset z) n A).1 (i,0)-thinStat d time k n A|} ≤ η := by
  have d0 : 0 < (d:ℝ) := by linarith
  have d1 : 0 < (d:ℝ)-1 := by linarith
  have small : Tendsto (fun k : ℕ => √((1/(d:ℝ))^k/((d:ℝ)-1))/a) atTop (𝓝 0) := by
    have p := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/(d:ℝ)) (by positivity)
      ((div_lt_one (by linarith)).2 hd)).div_const ((d:ℝ)-1)).sqrt.div_const a
    simpa using p
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 (small.eventually_lt_const hη)
  refine ⟨k₀, fun k hk => ?_⟩
  by_contra bad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 bad)
  let : Nonempty Γ := ⟨i⟩
  obtain ⟨e, D, sm, bal⟩ := (inp k).balance
  obtain ⟨ζ, ψ, hψ, stat⟩ := thin_subseq d0 time_slow k φ
  have hθ : Tendsto (fun i => φ (ψ i)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨μ, -, int, gap, law⟩ := walk_pair hd time_pos time_large time_slow ho sm bal hθ stat
  -- the difference as a test function
  let h (x : ℝ) : ℝ := min (|x|/a) 1
  have h0 (x) : 0 ≤ h x := le_min (by positivity) zero_le_one
  let H : ℝ →ᵇ ℝ := .ofNormedAddCommGroup h (by fun_prop) 1 fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact min_le_right _ _
  have law' := law.continuous_comp (g := fun y : (Γ × Fin 3 → ℝ) × ℝ => y.1 (i,0)-y.2) (by fun_prop)
  have lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ law'.forall_aemeasurable
    law'.aemeasurable_limit).1 law' H
  have s0 : 0 < (1/(d:ℝ))^k/((d:ℝ)-1) := by positivity
  have f : Continuous fun x : ℝ × ℝ => x.1-x.2 := by fun_prop
  have ia : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ : Measure (ℝ × ℝ)) :=
    ((memLp_two_iff_integrable_sq f.aestronglyMeasurable).2 int).integrable one_le_two |>.abs
  have up : ∫ x : ℝ × ℝ, H (x.1-x.2) ∂(μ : Measure (ℝ × ℝ)) ≤ √((1/(d:ℝ))^k/((d:ℝ)-1))/a := by
    refine (integral_mono ((H.compContinuous ⟨_, f⟩).integrable _) (ia.div_const a) fun x => min_le_left _ _).trans ?_
    rw [integral_div]
    gcongr
    exact Perron.mean_abs_le f.aestronglyMeasurable int (Real.sqrt_pos.2 s0) (gap.trans_eq (Real.sq_sqrt s0.le).symm)
  refine absurd (ge_of_tendsto' (b := η) lim fun j => ?_) (not_le.2 (up.trans_lt (h₀ k hk)))
  -- Markov's inequality
  refine (not_le.1 (hbad (ψ j))).le.trans ?_
  let Q := tiltedLaw d time (φ (ψ j))
  let S : Set (Sample (φ (ψ j))) := {A | a < |(primary d time scale z (offset z) _ A).1 (i,0)-thinStat d time k _ A|}
  change Q.real S ≤ ∫ A, h ((primary d time scale z (offset z) _ A).1 (i,0)-thinStat d time k _ A) ∂Q
  rw [← integral_indicator_one (Set.toFinite S).measurableSet]
  refine integral_mono .of_finite .of_finite fun A => ?_
  by_cases c : A ∈ S
  · rw [Set.indicator_of_mem c, Pi.one_apply]
    exact le_min ((one_le_div ha).2 (le_of_lt c)) le_rfl
  · rw [Set.indicator_of_notMem c]; exact h0 _

lemma first_near_walks (hd : 1 < (d:ℝ)) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) : ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
    (tiltedLaw d time n).real {A | a < |firstTrace d n A-thinStat d time k n A|} ≤ η := by
  let z : Unit → ℕ → ℂ := fun _ _ => 1
  have oz : offset z = fun _ _ => 0 := by funext r n; simp [offset, z]
  have inputs := fun k => walk_inputs (v := fun _ => 1) (p := fun _ => 0) hd z (by simp)
    (fun _ => tendsto_const_nhds) (fun r l h => (h (Subsingleton.elim r l)).elim) (by simp [oz]) k
  have h := primary_near_walks hd z () (O := 0) (by simp [oz]) inputs ha hη
  rw [oz] at h
  exact h

/-- **The random edge of the thinned matrix is close to its walk statistic** for large k. -/
theorem common_near_walks (hd : 1 < (d:ℝ)) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) : ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
    (tiltedLaw d time n).real {A | a < |common d 1 n A-thinStat d time k n A|} ≤ η := by
  obtain ⟨k₀, h₀⟩ := first_near_walks hd (half_pos ha) (half_pos hη)
  refine ⟨k₀, fun k hk => ?_⟩
  have t := Metric.tendsto_nhds.1 (trace_primary hd (norm_one (α := ℂ))) (a/2) (half_pos ha)
  filter_upwards [h₀ k hk, (eventually_inProbability.1 t).eventually_le_const (half_pos hη)] with n h1 h2
  rw [← add_halves η]
  refine (measureReal_mono fun A hA => ?_).trans ((measureReal_union_le _ _).trans (add_le_add h2 h1))
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, dist_zero_right, Real.norm_eq_abs, not_lt] at c hA
  have := abs_sub_le (common d 1 n A) (firstTrace d n A) (thinStat d time k n A)
  have c1 : |common d 1 n A-firstTrace d n A| < a/2 := not_le.1 c.1
  linarith [c.2]

end SparseEdge.Own
