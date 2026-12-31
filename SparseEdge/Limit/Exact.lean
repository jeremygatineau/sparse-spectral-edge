module

public import SparseEdge.Limit.Remove
public import SparseEdge.Limit.Rounded
public import SparseEdge.Limit.Tests

@[expose] public section


/-! # Singular values at the exact Perron radius

For converging directions, the graph configurations at √(ρ(A)/d) converge
jointly with the Perron fluctuation and the centered edge count. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Process MicroLaw.Replace MicroLaw.Closing Assembly Perron Eigen

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  {J : Type} [Fintype J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {h : ℝ → ℝ}

omit [DecidableEq Γ] in
private lemma uniform_product (good : Good η F h) :
    UniformContinuous fun x : Γ → J → ℝ => ∏ i, F i (x i) := by
  have c : Continuous fun x : Γ → J → ℝ => ∏ i, F i (x i) :=
    continuous_finsetProd _ fun i _ => (good.smooth i).continuous.comp (continuous_apply i)
  refine HasCompactSupport.uniformContinuous_of_continuous ?_ c
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i =>
    show IsCompact (tsupport (F i)) from good.supp i) fun x hx i _ => subset_tsupport _ ?_
  exact fun e => hx (prod_eq_zero (mem_univ i) e)

variable (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include hd hv distinct z hz converges real

lemma trace_list (pos : ∀ j, 0 < η j) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, (graphLaw d n).real
      {A | τ < dist (fun i j => (perronOwn d (z n) δ n A i).trace (η j))
        (fun i j => (exactOwn d (z n) n A i).trace (η j))} ≤ ε := by
  let q := ε/(Fintype.card (Γ × J)+1)
  have small (a : Γ × J) := remove_rounding hd hv distinct z hz converges real a.1 (pos a.2) (show 0 < q by positivity) hτ
  filter_upwards [eventually_all.2 small] with δ hδ
  filter_upwards [eventually_all.2 hδ] with n hn
  let E (a : Γ × J) := {A : Sample n | τ < |(perronOwn d (z n) δ n A a.1).trace (η a.2) -
    (exactOwn d (z n) n A a.1).trace (η a.2)|}
  refine le_trans (measureReal_mono (s₂ := ⋃ a, E a) fun A hA => ?_)
    ((measureReal_iUnion_fintype_le E).trans ((sum_le_sum fun a _ => hn a).trans ?_))
  · by_contra e
    apply not_lt_of_ge ((dist_pi_le_iff hτ.le).2 fun i => (dist_pi_le_iff hτ.le).2 fun j => ?_) hA
    rw [Real.dist_eq]
    exact not_lt.1 (fun h => e (Set.mem_iUnion.2 ⟨(i,j),h⟩))
  · rw [sum_const, card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (show 0 ≤ q by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

lemma exact_test [Nonempty Γ] [DecidableEq J] (good : Good η F h) (g : ℝ →ᵇ ℝ) (sg : HasCompactSupport g) :
    Tendsto (fun n => ∫ A, g (perron d A)*test η F h (exactOwn d (z n) n A, graphScore d n A) ∂graphLaw d n)
      atTop (𝓝 (∫ x, g x.1.1*test η F h (x.2,x.1.2) ∂pairEdge d v)) := by
  obtain ⟨φ, eq⟩ := good.exists_eq
  obtain ⟨H,H0,bh⟩ := flat_bound good.flat
  have b (x) (y) : |g x * test η F h y| ≤ ‖g‖*‖φ‖ := by
    rw [← eq,abs_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (φ.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let q := ε/(4*(2*(‖g‖*‖φ‖)+1))
  let a := ε/(4*(‖g‖*H+1))
  obtain ⟨t,t0,near⟩ := Metric.uniformContinuous_iff.1 (uniform_product good) a (by positivity)
  obtain ⟨δ,cost,lim⟩ := ((trace_list hd hv distinct z hz converges real good.pos (show 0 < q by positivity) (half_pos t0)).and
    (rounded_joint hd hv distinct z hz converges real good g sg (ε/4) (by positivity))).exists
  filter_upwards [cost, lim] with n hn hl
  let X (A : Sample n) := g (perron d A)*test η F h (exactOwn d (z n) n A, graphScore d n A)
  let Y (A : Sample n) := g (perron d A)*test η F h (perronOwn d (z n) δ n A, graphScore d n A)
  have est := mean_close (P := graphLaw d n) (X := X) (Y := Y) .of_discrete .of_discrete
    (δ := ε/4) (by positivity) (fun _ => b _ _) (fun _ => b _ _)
    (s := {A | t/2 < dist (fun i j => (perronOwn d (z n) δ n A i).trace (η j))
        (fun i j => (exactOwn d (z n) n A i).trace (η j))}) fun A hA => by
      have le := near ((not_lt.1 hA).trans_lt (half_lt_self t0))
      rw [Real.dist_eq, abs_sub_comm] at le
      unfold X Y test
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
      refine (mul_le_mul (g.norm_coe_le_norm _) (mul_le_mul (bh _) le.le (abs_nonneg _) H0)
        (by positivity) (norm_nonneg _)).trans ?_
      have : 4*(‖g‖*H+1)*a = ε := by unfold a; field_simp
      linarith [show 0 < a by positivity]
  rw [Real.dist_eq]
  refine (abs_sub_le _ (∫ A, Y A ∂graphLaw d n) _).trans_lt ((add_le_add est hl).trans_lt ?_)
  have : 4*(2*(‖g‖*‖φ‖)+1)*q = ε := by unfold q; field_simp
  linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*(‖g‖*‖φ‖)), show 0 < q by positivity]

/-- The limit at the exact radius for converging directions, including the two auxiliary coordinates. -/
theorem moving_exact_radius :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A),
        fun r => cloud (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*z n r) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Cloud) => x) (graphLaw d)
      ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (plainEdge v : Measure (Γ → Cloud))) := by
  rcases isEmpty_or_nonempty Γ with empty | nonempty
  · have pair := moving_own_joint_limit hd hv distinct z hz converges real (k := 0) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    have law := pair.continuous_comp continuous_fst
    let a : Γ → Cloud := default
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ => Measurable.of_discrete.aemeasurable)
      measurable_id.aemeasurable).2 fun F => ?_
    let G := F.compContinuous ⟨fun y : ℝ × ℝ => (y,a), by fun_prop⟩
    have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ law.forall_aemeasurable
      law.aemeasurable_limit).1 law G
    have e (x : Triple Γ) : F x = G x.1 := congrArg F (Prod.ext rfl (Subsingleton.elim _ _))
    simp only [e]
    change Tendsto _ _ (𝓝 (∫ x, G x.1 ∂pairEdge d v))
    rw [pairEdge, integral_fun_fst, probReal_univ, one_smul]
    change Tendsto _ _ (𝓝 (∫ x, G x.1 ∂(pairLaw d).prod (edgeProduct v))) at t
    rw [integral_fun_fst, probReal_univ, one_smul] at t
    exact t
  · refine ⟨fun _ => Measurable.of_discrete.aemeasurable, measurable_id.aemeasurable, triple_tests ?_⟩
    rintro g sg φ ⟨J, _, _, η, F, h, good, e⟩
    have t := exact_test hd hv distinct z hz converges real good g sg
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id']
    simp_rw [integral_map Measurable.of_discrete.aemeasurable (paired g φ).continuous.aestronglyMeasurable,
      paired_apply, e]
    exact t

omit z hz converges real in
/-- The limit at the exact radius for fixed directions, including the two auxiliary coordinates. -/
theorem exact_radius :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A),
        fun r => cloud (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*v r) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Cloud) => x) (graphLaw d)
      ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (plainEdge v : Measure (Γ → Cloud))) :=
  moving_exact_radius hd hv distinct (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds) (fun _ h _ => h)

end SparseEdge.Limit
