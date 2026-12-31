module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import SparseEdge.Noise.Tests
public import SparseEdge.Process.Space
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


/-! # From trace tests to convergence in law

A state is a configuration for every shift together with the score. A test is a product of smooth functions, one of the
score and for each shift a compactly supported one of finitely many traces. `tendsto_of_tests` shows that convergence of
all tests to those of a probability law implies weak convergence. No tightness is assumed: the tests contain cut-offs of
the compact sets of bounded mass and score, so the masses cannot escape (`tendsto_of_class`). Tests are closed under
products and separate states, which gives the rest. `exists_limit` constructs the limit law from bounded mean masses and
convergent tests: a cluster point exists by Prokhorov's theorem, and its tests identify it. -/

open Finset Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues Replace

/-! ### Convergence determining classes with cut-offs -/
section general
variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {𝒯 : Set (E →ᵇ ℝ)}

/-- Suppose that a multiplicative separating class contains cut-offs of a compact exhaustion. If its integrals converge
to those of a probability law, then the laws converge. -/
theorem tendsto_of_class (mul : ∀ f ∈ 𝒯, ∀ g ∈ 𝒯, f*g ∈ 𝒯) (sep : ∀ x y, x ≠ y → ∃ f ∈ 𝒯, f x ≠ f y)
    {K : ℕ → Set E} (comp : ∀ R, IsCompact (K R)) (mono : Monotone K) (cover : ⋃ R, K R = Set.univ)
    (cut : ∀ R, ∃ f ∈ 𝒯, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K R, f x = 1) ∧ ∀ x ∉ K (R+1), f x = 0)
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : ∀ f ∈ 𝒯, Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂(ν : Measure E)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have full (ρ : ProbabilityMeasure E) : Tendsto (fun R => (ρ : Measure E).real (K R)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := (ρ : Measure E)) mono
    rw [cover, measure_univ] at this
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  have tight : IsTightMeasureSet {(μ n : Measure E) | n} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε e => ?_
    obtain ⟨δ, d0, dε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 e
    have d1 : 1-(δ:ℝ) < 1 := sub_lt_self _ (NNReal.coe_pos.2 (ENNReal.coe_pos.1 d0))
    obtain ⟨R, hR⟩ := ((full ν).eventually (lt_mem_nhds d1)).exists
    obtain ⟨f, fT, fb, f1, f0⟩ := cut R
    have low : (ν : Measure E).real (K R) ≤ ∫ x, f x ∂(ν : Measure E) := by
      rw [← integral_indicator_one (comp R).measurableSet]
      refine integral_mono ((integrable_const 1).indicator (comp R).measurableSet) (f.integrable _) fun x => ?_
      exact Set.indicator_le' (fun x hx => (f1 x hx).ge) (fun x _ => (fb x).1) x
    have high (n) : ∫ x, f x ∂(μ n : Measure E) ≤ (μ n : Measure E).real (K (R+1)) := by
      rw [← integral_indicator_one (comp _).measurableSet]
      refine integral_mono (f.integrable _) ((integrable_const 1).indicator (comp _).measurableSet) fun x => ?_
      exact Set.le_indicator (fun x _ => (fb x).2) (fun x hx => (f0 x hx).le) x
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h f fT).eventually (lt_mem_nhds (hR.trans_le low)))
    obtain ⟨S, hS, le⟩ := (((eventually_all_finset (range N)).2 fun n _ => (full (μ n)).eventually
      (lt_mem_nhds d1)).and (eventually_ge_atTop (R+1))).exists
    refine ⟨K S, comp S, ?_⟩
    rintro _ ⟨n, rfl⟩
    have : 1-(δ:ℝ) < (μ n : Measure E).real (K S) := by
      by_cases hn : n < N
      · exact hS n (mem_range.2 hn)
      · exact ((hN n (not_lt.1 hn)).trans_le (high n)).trans_le (measureReal_mono (mono le))
    refine le_trans ?_ dε.le
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub (comp S).measurableSet, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { Algebra.adjoin ℝ 𝒯 with star_mem' := fun {f} hf => (show star f = f by ext; simp) ▸ hf }
  have closed (f) (hf : f ∈ Submonoid.closure 𝒯) : f = 1 ∨ f ∈ 𝒯 := by
    induction hf using Submonoid.closure_induction with
    | mem f hf => exact .inr hf
    | one => exact .inl rfl
    | mul f g _ _ a b =>
      rcases a, b with ⟨rfl | a, rfl | b⟩
      exacts [.inl (one_mul _), .inr (by rwa [one_mul]), .inr (by rwa [mul_one]), .inr (mul _ a _ b)]
  have all (f) (hf : f ∈ Submodule.span ℝ (Submonoid.closure 𝒯 : Set (E →ᵇ ℝ))) :
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
    induction hf using Submodule.span_induction with
    | mem f hf => rcases closed f hf with rfl | hf; exacts [by simp, h f hf]
    | zero => simp
    | add f g _ _ a b => simpa only [FunLike.coe_add, Pi.add_apply,
        fun ρ : ProbabilityMeasure E => integral_add (f.integrable (ρ : Measure E)) (g.integrable _)] using a.add b
    | smul c f _ a => simpa only [FunLike.coe_smul, Pi.smul_apply, integral_smul] using a.const_smul c
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ tight (A := A) (fun x y n => ?_) fun f hf => ?_
  · obtain ⟨f, hf, d⟩ := sep x y n
    exact ⟨f, ⟨_, ⟨f, Algebra.subset_adjoin hf, rfl⟩, rfl⟩, d⟩
  · exact all f (Algebra.adjoin_eq_span ℝ 𝒯 ▸ hf)

end general

/-! ### Joint states and their tests -/
variable {Γ : Type*} [Fintype Γ]

/-- A cloud for each shift and the score. -/
abbrev State (Γ : Type*) := (Γ → Cloud) × ℝ

/-- A product of a test of the score and tests of the traces. -/
def test {J : Type} (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ) (y : State Γ) : ℝ :=
  g y.2*∏ r, F r fun j => (y.1 r).trace (η j)

/-- The hypotheses on a test. -/
structure Good {J : Type} [Fintype J] (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ) : Prop where
  pos : ∀ j, 0 < η j
  smooth : ∀ r, ContDiff ℝ ∞ (F r)
  supp : ∀ r, HasCompactSupport (F r)
  flat : Flat g

variable {J : Type} [Fintype J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ}

/-- A test as a bounded continuous function. -/
lemma Good.exists_eq (h : Good η F g) : ∃ φ : State Γ →ᵇ ℝ, ⇑φ = test η F g := by
  obtain ⟨G, hG⟩ := h.flat.2 0
  choose A hA using fun r => (h.supp r).exists_bound_of_continuous (h.smooth r).continuous
  have c : Continuous (test η F g) :=
    (h.flat.1.continuous.comp continuous_snd).mul (continuous_finsetProd _ fun r _ => (h.smooth r).continuous.comp
      (continuous_pi fun j => (Cloud.continuous_trace _).comp ((continuous_apply r).comp continuous_fst)))
  refine ⟨.ofNormedAddCommGroup _ c (G*∏ r, A r) fun y => ?_, rfl⟩
  have a : ‖g y.2‖ ≤ G := by simpa using hG y.2
  rw [test, norm_mul, norm_prod]
  exact mul_le_mul a (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => hA r _) (prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg _).trans a)

/-- The class of all tests. -/
def tests (Γ : Type*) [Fintype Γ] : Set (State Γ →ᵇ ℝ) :=
  {φ | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ),
    Good η F g ∧ ⇑φ = test η F g}

lemma tests_mul : ∀ φ ∈ tests Γ, ∀ ψ ∈ tests Γ, φ*ψ ∈ tests Γ := by
  rintro φ ⟨J, _, _, η, F, g, h, e⟩ ψ ⟨J', _, _, η', F', g', h', e'⟩
  let a : (J ⊕ J' → ℝ) →L[ℝ] (J → ℝ) := .pi fun j => .proj (.inl j)
  let b : (J ⊕ J' → ℝ) →L[ℝ] (J' → ℝ) := .pi fun j => .proj (.inr j)
  refine ⟨J ⊕ J', inferInstance, inferInstance, Sum.elim η η', fun r x => F r (a x)*F' r (b x), fun x => g x*g' x,
    ⟨Sum.rec h.pos h'.pos, fun r => ((h.smooth r).comp a.contDiff).mul ((h'.smooth r).comp b.contDiff), fun r => ?_,
      h.flat.mul h'.flat⟩, ?_⟩
  · let e : (J ⊕ J' → ℝ) ≃ₜ (J → ℝ) × (J' → ℝ) := Homeomorph.sumArrowHomeomorphProdArrow
    refine .intro (e.symm.isCompact_image.2 ((h.supp r).prod (h'.supp r))) fun x hx => ?_
    by_contra n
    exact hx ⟨e x, ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩,
      e.symm_apply_apply x⟩
  · ext y
    rw [mul_apply, e, e', test, test, mul_mul_mul_comm, ← prod_mul_distrib]; rfl

/-- Tests of one trace per shift which are one near given values and zero farther away. -/
lemma exists_bump {κ : ℝ} (hκ : 0 < κ) (c : Γ → ℝ) (s : ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    ∃ φ ∈ tests Γ, (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ z, (∀ r, |(z.1 r).trace κ-c r| ≤ ρ) → |z.2-s| ≤ ρ → φ z = 1) ∧
      ∀ z, ((∃ r, R ≤ |(z.1 r).trace κ-c r|) ∨ R ≤ |z.2-s|) → φ z = 0 := by
  let f (r) : ContDiffBump (fun _ : Unit => c r) := ⟨ρ, R, hρ, hR⟩
  let g : ContDiffBump s := ⟨ρ, R, hρ, hR⟩
  have good : Good (fun _ : Unit => κ) (fun r => f r) g := ⟨fun _ => hκ, fun r => (f r).contDiff,
    fun r => (f r).hasCompactSupport, flat_compact g.contDiff g.hasCompactSupport⟩
  obtain ⟨φ, e⟩ := good.exists_eq
  have d (r) (z : State Γ) : dist (fun _ : Unit => (z.1 r).trace κ) (fun _ => c r) = |(z.1 r).trace κ-c r| :=
    dist_pi_const _ _
  refine ⟨φ, ⟨Unit, inferInstance, inferInstance, _, _, _, good, e⟩, ?_⟩
  simp only [e, test]
  have nn (z : State Γ) : 0 ≤ ∏ r, f r fun _ => (z.1 r).trace κ := prod_nonneg fun r _ => (f r).nonneg
  refine ⟨fun z => ⟨mul_nonneg g.nonneg (nn z), (mul_le_of_le_one_left (nn z) g.le_one).trans
    (prod_le_one₀ (fun r _ => (f r).nonneg) fun r _ => (f r).le_one)⟩, fun z a b => ?_, fun z a => ?_⟩
  · rw [g.one_of_mem_closedBall b, one_mul]
    exact prod_eq_one fun r _ => (f r).one_of_mem_closedBall ((d r z).trans_le (a r))
  · rcases a with ⟨r, a⟩ | a
    · rw [prod_eq_zero (mem_univ r) ((f r).zero_of_le_dist (a.trans_eq (d r z).symm)), mul_zero]
    · rw [g.zero_of_le_dist a, zero_mul]

lemma tests_sep (x y : State Γ) (h : x ≠ y) : ∃ φ ∈ tests Γ, φ x ≠ φ y := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (∃ r, (x.1 r).trace (scale k) ≠ (y.1 r).trace (scale k)) ∨ x.2 ≠ y.2 := by
    by_contra! c
    exact h (Prod.ext (funext fun r => Cloud.ext_trace fun k => (c k).1 r) (c 0).2)
  obtain ⟨R, R0, hR⟩ : ∃ R > 0, (∃ r, R ≤ |(x.1 r).trace (scale k)-(y.1 r).trace (scale k)|) ∨ R ≤ |x.2-y.2| := by
    rcases hk with ⟨r, a⟩ | a
    · exact ⟨_, abs_pos.2 (sub_ne_zero.2 a), .inl ⟨r, le_rfl⟩⟩
    · exact ⟨_, abs_pos.2 (sub_ne_zero.2 a), .inr le_rfl⟩
  obtain ⟨φ, hφ, -, one, zero⟩ := exists_bump (scale_pos k) (fun r => (y.1 r).trace (scale k)) y.2 (half_pos R0)
    (half_lt_self R0)
  refine ⟨φ, hφ, ?_⟩
  rw [zero x hR, one y (fun r => by simpa using (half_pos R0).le) (by simpa using (half_pos R0).le)]
  exact zero_ne_one

/-- **Identification.** If the smooth compact trace tests converge to those of a probability law on configurations, then
the joint laws converge weakly. -/
theorem tendsto_of_tests {μ : ℕ → ProbabilityMeasure (State Γ)} {ν : ProbabilityMeasure (State Γ)}
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ), Good η F g →
      Tendsto (fun n => ∫ y, test η F g y ∂(μ n : Measure (State Γ))) atTop
        (𝓝 (∫ y, test η F g y ∂(ν : Measure (State Γ))))) : Tendsto μ atTop (𝓝 ν) := by
  let K (R : ℕ) : Set (State Γ) := {y | (∀ r, (y.1 r).mass ≤ R) ∧ |y.2| ≤ R}
  refine tendsto_of_class tests_mul tests_sep (K := K) (fun R => ?_) (fun R S le y hy => ?_) ?_ (fun R => ?_) ?_
  · convert! (isCompact_univ_pi fun _ : Γ => Cloud.isCompact_mass R).prod (isCompact_Icc (a := -(R:ℝ)) (b := R)) using 1
    ext y; simp [K, abs_le]
  · have : (R:ℝ) ≤ S := Nat.cast_le.2 le
    exact ⟨fun r => (hy.1 r).trans this, hy.2.trans this⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨R, hR⟩ := exists_nat_ge (∑ r, (y.1 r).mass+|y.2|)
    have s := sum_nonneg fun r (_ : r ∈ univ) => (y.1 r).mass_nonneg
    refine Set.mem_iUnion.2 ⟨R, fun r => ?_, by linarith⟩
    have := single_le_sum (fun r _ => (y.1 r).mass_nonneg) (mem_univ r)
    linarith [abs_nonneg y.2]
  · obtain ⟨φ, hφ, bd, one, zero⟩ := exists_bump one_pos (fun _ : Γ => 0) 0 (ρ := R+1/2) (R := R+1) (by positivity)
      (by linarith)
    simp only [Cloud.trace_one, sub_zero, abs_of_nonneg (Cloud.mass_nonneg _)] at one zero
    refine ⟨φ, hφ, bd, fun y hy => one y (fun r => by linarith [hy.1 r]) (by linarith [hy.2]), fun y hy => zero y ?_⟩
    simp only [K, Nat.cast_add, Nat.cast_one, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hy
    exact hy.imp (fun ⟨r, hr⟩ => ⟨r, hr.le⟩) le_of_lt
  · rintro f ⟨J, _, _, η, F, g, hg, e⟩
    simp only [e]; exact h J η F g hg

/-- **Existence.** Laws of configurations with bounded mean mass and convergent tests have a limit. -/
theorem exists_limit {μ : ℕ → ProbabilityMeasure Cloud} {C : NNReal}
    (bound : ∀ᶠ n in atTop, ∫⁻ w, .ofReal w.mass ∂(μ n : Measure Cloud) ≤ C)
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ) (F : (J → ℝ) → ℝ), (∀ j, 0 < η j) → ContDiff ℝ ∞ F →
      HasCompactSupport F → ∃ l, Tendsto (fun n => ∫ w, F fun j => w.trace (η j) ∂(μ n : Measure Cloud)) atTop (𝓝 l)) :
    ∃ ν : ProbabilityMeasure Cloud, Tendsto μ atTop (𝓝 ν) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Cloud
  let S : Set (ProbabilityMeasure Cloud) := {ρ | ∫⁻ w, .ofReal w.mass ∂(ρ : Measure Cloud) ≤ C}
  have tight : IsTightMeasureSet {((ρ : ProbabilityMeasure Cloud) : Measure Cloud) | ρ ∈ S} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε e => ?_
    have small := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr (ENNReal.coe_ne_top (r := C)))
    rw [ENNReal.div_top] at small
    obtain ⟨R, hR, R0⟩ := ((small.eventually_lt_const e).and (eventually_gt_atTop 0)).exists
    refine ⟨_, Cloud.isCompact_mass R, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have markov := meas_ge_le_lintegral_div (μ := (ρ : Measure Cloud)) (ε := R)
      Cloud.continuous_mass.measurable.ennreal_ofReal.aemeasurable (by simpa using R0.ne') (ENNReal.natCast_ne_top R)
    refine (measure_mono fun w hw => ?_).trans (markov.trans ((ENNReal.div_le_div_right hρ _).trans hR.le))
    exact (ENNReal.ofReal_natCast R).symm.trans_le (ENNReal.ofReal_le_ofReal (le_of_not_ge hw))
  obtain ⟨ν, -, hν⟩ := (isCompact_closure_of_isTightMeasureSet tight).exists_mapClusterPt (f := atTop) (u := μ)
    (tendsto_principal.2 (bound.mono fun n hn => subset_closure hn))
  let ι (w : Cloud) : State Unit := (fun _ => w, 0)
  have cι : Continuous ι := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  have pr : Continuous fun y : State Unit => y.1 () := (continuous_apply ()).comp continuous_fst
  have back (ρ : ProbabilityMeasure Cloud) : (ρ.map ι).map (fun y => y.1 ()) = ρ :=
    Subtype.ext ((Measure.map_map pr.measurable cι.measurable).trans Measure.map_id)
  refine ⟨ν, ?_⟩
  suffices Tendsto (fun n => (μ n).map ι) atTop (𝓝 (ν.map ι)) by
    simpa only [back] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ this pr
  refine tendsto_of_tests fun J _ _ η F g hg => ?_
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  have e (ρ : ProbabilityMeasure Cloud) : ∫ y, test η F g y ∂(ρ.map ι : Measure (State Unit)) =
      ∫ w, φ (ι w) ∂(ρ : Measure Cloud) := by
    rw [← hφ]; exact integral_map cι.measurable.aemeasurable φ.continuous.aestronglyMeasurable
  obtain ⟨l, hl⟩ := h J η (F ()) hg.pos (hg.smooth ()) (hg.supp ())
  have lim : Tendsto (fun n => ∫ w, φ (ι w) ∂(μ n : Measure Cloud)) atTop (𝓝 (g 0*l)) := by
    simpa only [hφ, test, ι, univ_unique, prod_singleton, integral_const_mul] using hl.const_mul (g 0)
  have c : Continuous fun ρ : ProbabilityMeasure Cloud => ∫ w, φ (ι w) ∂(ρ : Measure Cloud) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (φ.compContinuous ⟨ι, cι⟩)
  have cl : MapClusterPt (∫ w, φ (ι w) ∂(ν : Measure Cloud)) atTop fun n => ∫ w, φ (ι w) ∂(μ n : Measure Cloud) :=
    hν.continuousAt_comp c.continuousAt
  simp only [e]
  rwa [show ∫ w, φ (ι w) ∂(ν : Measure Cloud) = g 0*l from eq_of_nhds_neBot (cl.neBot.mono (inf_le_inf_left _ lim))]

end SparseEdge.MicroLaw.Process
