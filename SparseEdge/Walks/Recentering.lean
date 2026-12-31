module

public import SparseEdge.Walks.RecenteringJoint

@[expose] public section


/-! # Each graph from its own radius

The radius R of a graph, R² = 1+[P]_δ/√n, is computed from the growth rate P of its number
of walks, rounded to a multiple of δ (`ownRadius`). At the shifts R·v_r the configurations converge to independent
configurations with the laws L(0,c), the edge law of a Ginibre matrix at squared modulus one, dilated by c^(1/4). The
limits are taken in the order n → ∞, k → ∞, δ → 0 (`recentering`, and `recentering_law` as convergence in law).

Up to a small probability P is rounded to one of finitely many values p. On this event the shifts are deterministic and
the limit law is L(P-p,c) by `walk_joint`, where |P-p| ≤ δ/2. The indicator of the event is replaced by a Lipschitz
function. All errors are bounded by the mass that these functions miss (`recentered_split`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {k : ℕ}

omit [Fintype Γ] in
/-- The configurations at the graph's own radius in terms of deterministic shifts. -/
lemma recentered_split (F : (Γ → Cloud) →ᵇ ℝ) (δ : ℝ) (N k n : ℕ) (A : Sample n) :
    |F (recentered d v δ k n A)-∑ m ∈ indices N,
      F (walkState d scale (shiftAt v (δ*m)) k n A).1*plateau δ N m (growth d k A)| ≤
      ‖F‖*(1-∑ m ∈ indices N, plateau δ N m (growth d k A)) := by
  have e : ∑ m ∈ indices N, F (walkState d scale (shiftAt v (δ*m)) k n A).1*plateau δ N m (growth d k A) =
      F (recentered d v δ k n A)*∑ m ∈ indices N, plateau δ N m (growth d k A) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : plateau δ N m (growth d k A) = 0
    · simp [h]
    · rw [recentered_eq (plateau_round h)]
  rw [e, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (plateau_sum_le _))]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (sub_nonneg.2 (plateau_sum_le _))

variable [DecidableEq Γ] [Nonempty Γ]

/-- **Each graph from its own radius**. Let v_r be finitely many distinct points of the
unit circle, no two conjugate. As n → ∞, then k → ∞, then δ → 0, the mean of every bounded continuous function of the
configurations at the shifts R·v_r converges to its mean under independent laws L(0,d/(d-1)). -/
theorem recentering (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (inp : ∀ k, 1 ≤ k → ∀ p : ℝ, WalkInputs d k (shiftAt v p) fun r => symmetry (v r))
    (F : (Γ → Cloud) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∃ K, ∀ k ≥ K, ∀ᶠ n in atTop,
      |∫ A, F (recentered d v δ k n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)-
        ∫ w, F w ∂(recenteredLaw d v : Measure (Γ → Cloud))| ≤ ε := by
  let M := productMean (fun r => symmetry (v r)) (d/(d-1)) F
  have cM : Continuous M := productMean_continuous (fun r => symmetry_kind (v r)) (ratio_pos hd) F
  have bM (x) : |M x| ≤ ‖F‖ := productMean_bound F x
  obtain ⟨δ₀, δ0, near⟩ := Metric.continuousAt_iff.1 cM.continuousAt (ε/4) (by positivity)
  refine ⟨δ₀, δ0, fun δ hδ => ?_⟩
  have v0 : (1/((d:ℝ)-1)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (one_div_pos.2 (by linarith))).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) v0
  have F0 := norm_nonneg F
  obtain ⟨N, hN⟩ := exists_plateaus (radiusLaw d) hδ.1 (show 0 < ε/(8*(‖F‖+1)) by positivity)
  let I : ℝ := (indices N).card
  have I1 : 1 ≤ I := by
    have : 0 < (indices N).card := card_pos.2 ⟨0, by simp [indices]⟩
    exact Nat.one_le_cast.2 this
  let ι := ε/(4*(‖F‖+1)*I)
  have ι0 : 0 < ι := by positivity
  let s (k : ℕ) := √((1/d)^k/((d:ℝ)-1))
  have ls : Tendsto (fun k => 2*(I*(‖F‖*(N/δ*s k)))) atTop (𝓝 0) := by
    have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/(d:ℝ)) (by positivity)
      ((div_lt_one (by linarith)).2 hd)).div_const ((d:ℝ)-1) |>.sqrt
    rw [zero_div, Real.sqrt_zero] at p
    have := (((p.const_mul (N/δ)).const_mul ‖F‖).const_mul I).const_mul 2
    simp only [mul_zero] at this
    exact this
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ls.eventually_le_const (show 0 < ε/4 by positivity))
  refine ⟨max K 1, fun k hk => ?_⟩
  have k1 : 1 ≤ k := (le_max_right _ _).trans hk
  have g1 (m : ℤ) (x : ℝ) : |plateau δ N m x| ≤ 1 := by rw [abs_of_nonneg plateau_nonneg]; exact plateau_le
  filter_upwards [(eventually_all_finset (indices N)).2 fun m _ => walk_joint (p := δ*m) hd hv distinct k1
      (inp k k1 _) F plateau_continuous (g1 m) (plateau_lipschitz hδ.1) ι0,
    (eventually_all_finset (indices N)).2 fun m _ => growth_joint hd hv distinct k1 (inp k k1 0)
      plateau_continuous (g1 m) (plateau_lipschitz hδ.1) ι0] with n h1 h2
  let P := bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)
  let g (m : ℤ) := plateau δ N m
  -- the four errors
  have e1 : |∫ A, F (recentered d v δ k n A) ∂P-∑ m ∈ indices N,
      ∫ A, F (walkState d scale (shiftAt v (δ*m)) k n A).1*g m (growth d k A) ∂P| ≤
      ‖F‖*(1-∑ m ∈ indices N, ∫ A, g m (growth d k A) ∂P) := by
    have := FiniteMean.abs_le (P := P) (recentered_split (d := d) (v := v) F δ N k n)
    mean_simp at this
    exact this
  have e2 : |∑ m ∈ indices N, ∫ A, F (walkState d scale (shiftAt v (δ*m)) k n A).1*g m (growth d k A) ∂P-
      ∑ m ∈ indices N, ∫ x, M (x-δ*m)*g m x ∂radiusLaw d| ≤ I*(‖F‖*(N/δ*s k)+ι) := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans_eq (nsmul_eq_mul _ _))
  have e3 : |∑ m ∈ indices N, ∫ A, g m (growth d k A) ∂P-∑ m ∈ indices N, ∫ x, g m x ∂radiusLaw d| ≤
      I*(N/δ*s k+ι) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m hm => ?_).trans_eq (nsmul_eq_mul _ _))
    exact h2 m hm
  have mass : 1-ε/(8*(‖F‖+1)) ≤ ∑ m ∈ indices N, ∫ x, g m x ∂radiusLaw d := by
    rw [← integral_finsetSum _ fun m _ => plateau_integrable _]; exact hN
  have e4 : |∑ m ∈ indices N, ∫ x, M (x-δ*m)*g m x ∂radiusLaw d-M 0| ≤
      ε/4+‖F‖*(1-∑ m ∈ indices N, ∫ x, g m x ∂radiusLaw d) :=
    plateau_mean (radiusLaw d) cM bM hδ.1 fun x hx => (near (by
      rw [dist_zero_right]; exact hx.trans_lt (by linarith [hδ.1, hδ.2]))).le
  -- their sum
  have limit : ∫ w, F w ∂(recenteredLaw d v : Measure (Γ → Cloud)) = M 0 := rfl
  have b1 : ‖F‖*(ε/(8*(‖F‖+1))) ≤ ε/8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b2 : (‖F‖+1)*(I*ι) = ε/4 := by simp only [ι]; field_simp
  have b3 := hK k ((le_max_left _ _).trans hk)
  have b4 := mul_le_mul_of_nonneg_left (abs_le.1 e3).1 F0
  have b5 := mul_le_mul_of_nonneg_left mass F0
  rw [limit]
  refine (abs_sub_le _ _ _).trans ((add_le_add e1 ((abs_sub_le _ _ _).trans (add_le_add e2 e4))).trans ?_)
  linarith

/-- The iterated limit n → ∞, k → ∞, δ → 0, as a filter on the triples (δ,k,n). -/
abbrev iterated : Filter (ℝ × ℕ × ℕ) := (𝓝[>] (0:ℝ)).curry (atTop.curry atTop)

/-- **Each graph from its own radius, as convergence in law** in the iterated limit. -/
theorem recentering_law (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (inp : ∀ k, 1 ≤ k → ∀ p : ℝ, WalkInputs d k (shiftAt v p) fun r => symmetry (v r)) :
    Tendsto (fun x : ℝ × ℕ × ℕ => sparseLaw d x.2.2 (recentered d v x.1 x.2.1 x.2.2)) iterated
      (𝓝 (recenteredLaw d v)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ₀, δ0, h⟩ := recentering hd hv distinct inp F (half_pos hε)
  refine eventually_curry_iff.2 ?_
  filter_upwards [Ioo_mem_nhdsGT δ0] with δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine eventually_curry_iff.2 ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  filter_upwards [hK k hk] with n hn
  have e : ∫ w, F w ∂(sparseLaw d n (recentered d v δ k n) : Measure (Γ → Cloud)) =
      ∫ A, F (recentered d v δ k n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n) :=
    integral_map Measurable.of_discrete.aemeasurable F.continuous.aestronglyMeasurable
  rw [Real.dist_eq, e]
  exact hn.trans_lt (half_lt_self hε)

end SparseEdge.Walks
