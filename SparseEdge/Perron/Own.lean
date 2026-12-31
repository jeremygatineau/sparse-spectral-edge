module

public import SparseEdge.Perron.Limit

@[expose] public section


/-! # Each graph measured from its largest eigenvalue

The radius R of a graph, R² = 1+[P_n]_δ/√n, is computed from its Perron root P_n = √n(ρ(A)/d-1), rounded to a multiple
of δ (`perronRadius`). At the shifts R·v_r the configurations converge to independent Ginibre edge configurations with
parameter 0, as n → ∞ and then δ → 0 (`perron_own_radius`), and along one deterministic sequence δ_n → 0
(`perron_own_radius_sequence`). There is no number k of steps.

The proof is that of `Walks.recentering`. It is shorter because `perron_joint` is an exact limit: for fixed δ the means of
the finitely many plateau functions converge, and only the mass that they miss has to be estimated. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron
open Walks MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ}

/-- The radius of a graph from its Perron root, R² = 1+[P_n]_δ/√n. It is 0 if the right side is negative. -/
def perronRadius (d δ : ℝ) {n : ℕ} (A : Sample n) : ℝ := √(1+rounded δ (perron d A)/√n)

/-- Both recentering statistics use the larger grid point at a tie, including negative ties. -/
lemma rounded_tie {δ : ℝ} (hd : 0 < δ) (m : ℤ) :
    rounded δ (δ*((m:ℝ)+1/2)) = δ*((m:ℝ)+1) := by
  rw [rounded, mul_div_cancel_left₀ _ hd.ne', round_eq,
    show (m:ℝ)+1/2+1/2 = ((m+1:ℤ):ℝ) by push_cast; ring, Int.floor_intCast]
  push_cast; rfl

/-- The squared radius is clamped at zero for both choices of the statistic. -/
lemma radius_squares (d δ : ℝ) (k : ℕ) {n : ℕ} (A : Sample n) :
    ownRadius d δ k A^2 = max 0 (1+rounded δ (growth d k A)/√n) ∧
    perronRadius d δ A^2 = max 0 (1+rounded δ (perron d A)/√n) := by
  have e (x : ℝ) : √x^2 = max 0 x := by
    rcases le_total 0 x with h | h
    · rw [Real.sq_sqrt h, max_eq_right h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_left h]; simp
  exact ⟨e _, e _⟩

/-- The configurations {n^(3/4) s_j(A/√d-R v_r I)}, measured from the graph's own radius. -/
def perronRecentered (d : ℝ) (v : Γ → ℂ) (δ : ℝ) (n : ℕ) (A : Sample n) : Γ → Cloud :=
  fun r => cloud (((scale n : ℂ)⁻¹) • shifted d (perronRadius d δ A*v r) A)

/-- The configurations {c^(-1/4) n^(3/4) s_j(A/√d-R v_r I)}, in the normalization of the random edge. -/
def perronOwn (d : ℝ) (v : Γ → ℂ) (δ : ℝ) (n : ℕ) (A : Sample n) : Γ → Cloud :=
  fun r => cloud (edgeMatrix d (perronRadius d δ A*v r) A)

omit [Fintype Γ] in
/-- On the graphs with the rounded Perron root δm the shifts are deterministic. -/
lemma perronRecentered_eq {d δ : ℝ} {n : ℕ} {A : Sample n} {m : ℤ} (h : round (perron d A/δ) = m) :
    perronRecentered d v δ n A = (perronState d (shiftAt v (δ*m)) n A).1 := by
  funext r
  simp only [perronRecentered, perronRadius, rounded, h]; rfl

omit [Fintype Γ] in
/-- The configurations at the graph's own radius in terms of deterministic shifts. -/
lemma perronRecentered_split (F : (Γ → Cloud) →ᵇ ℝ) (δ : ℝ) (N n : ℕ) (A : Sample n) :
    |F (perronRecentered d v δ n A)-∑ m ∈ indices N,
      F (perronState d (shiftAt v (δ*m)) n A).1*plateau δ N m (perron d A)| ≤
      ‖F‖*(1-∑ m ∈ indices N, plateau δ N m (perron d A)) := by
  have e : ∑ m ∈ indices N, F (perronState d (shiftAt v (δ*m)) n A).1*plateau δ N m (perron d A) =
      F (perronRecentered d v δ n A)*∑ m ∈ indices N, plateau δ N m (perron d A) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : plateau δ N m (perron d A) = 0
    · simp [h]
    · rw [perronRecentered_eq (plateau_round h)]
  rw [e, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (plateau_sum_le _))]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (sub_nonneg.2 (plateau_sum_le _))

variable [DecidableEq Γ] [Nonempty Γ]

/-- For small δ and n → ∞ the mean of a bounded continuous function of the recentered configurations is close to its mean
under independent laws L(0,d/(d-1)). -/
theorem perron_recentering (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) (F : (Γ → Cloud) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ᶠ n in atTop,
      |∫ A, F (perronRecentered d v δ n A) ∂bernoulliMatrix n (edgeProb d n)-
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
  let g (m : ℤ) : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (plateau δ N m) plateau_continuous 1
    fun x => by rw [Real.norm_of_nonneg plateau_nonneg]; exact plateau_le
  -- the two limits for fixed δ
  have l1 := tendsto_finsetSum (indices N) fun m _ => perron_joint hd hv distinct (δ*m) F (g m)
  have l2 := tendsto_finsetSum (indices N) fun m _ => perron_gaussian hd (g m)
  have mass : 1-ε/(8*(‖F‖+1)) ≤ ∑ m ∈ indices N, ∫ x, plateau δ N m x ∂radiusLaw d := by
    rw [← integral_finsetSum _ fun m _ => plateau_integrable _]; exact hN
  have e4 : |∑ m ∈ indices N, ∫ x, M (x-δ*m)*plateau δ N m x ∂radiusLaw d-M 0| ≤
      ε/4+‖F‖*(1-∑ m ∈ indices N, ∫ x, plateau δ N m x ∂radiusLaw d) :=
    plateau_mean (radiusLaw d) cM bM hδ.1 fun x hx => (near (by
      rw [dist_zero_right]; exact hx.trans_lt (by linarith [hδ.1, hδ.2]))).le
  have b1 : ‖F‖*(ε/(8*(‖F‖+1))) ≤ ε/8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b5 := mul_le_mul_of_nonneg_left mass F0
  have total := ((l1.sub_const (M 0)).abs).add ((l2.const_sub 1).const_mul ‖F‖)
  have bound : |∑ m ∈ indices N, ∫ x, M (x-δ*m)*plateau δ N m x ∂radiusLaw d-M 0|+
      ‖F‖*(1-∑ m ∈ indices N, ∫ x, plateau δ N m x ∂radiusLaw d) < ε := by linarith
  filter_upwards [total.eventually_lt_const bound] with n hn
  let P := bernoulliMatrix n (edgeProb d n)
  have e1 : |∫ A, F (perronRecentered d v δ n A) ∂P-∑ m ∈ indices N,
      ∫ A, F (perronState d (shiftAt v (δ*m)) n A).1*plateau δ N m (perron d A) ∂P| ≤
      ‖F‖*(1-∑ m ∈ indices N, ∫ A, plateau δ N m (perron d A) ∂P) := by
    have := FiniteMean.abs_le (P := P) (perronRecentered_split (d := d) (v := v) F δ N n)
    mean_simp at this
    exact this
  have hn' : |∑ m ∈ indices N, ∫ A, F (perronState d (shiftAt v (δ*m)) n A).1*plateau δ N m (perron d A) ∂P-M 0|+
      ‖F‖*(1-∑ m ∈ indices N, ∫ A, plateau δ N m (perron d A) ∂P) < ε := hn
  have limit : ∫ w, F w ∂(recenteredLaw d v : Measure (Γ → Cloud)) = M 0 := rfl
  rw [limit]
  refine (abs_sub_le _ _ _).trans ((add_le_add_left e1 _).trans ?_)
  linarith

/-- **Each graph from its largest eigenvalue**. Let v_r be finitely many distinct
points of the unit circle, no two conjugate, and R² = 1+[√n(ρ(A)/d-1)]_δ/√n. In the limits n → ∞, then δ → 0 the
configurations at the shifts R·v_r converge jointly in law to independent Ginibre edge configurations at squared modulus
one. The limit does not depend on the degree. -/
theorem perron_own_radius (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    Tendsto (fun x : ℝ × ℕ => sparseLaw d x.2 (perronOwn d v x.1 x.2)) ((𝓝[>] (0:ℝ)).curry atTop)
      (𝓝 (plainEdge v)) := by
  have law : Tendsto (fun x : ℝ × ℕ => sparseLaw d x.2 (perronRecentered d v x.1 x.2)) ((𝓝[>] (0:ℝ)).curry atTop)
      (𝓝 (recenteredLaw d v)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ₀, δ0, h⟩ := perron_recentering hd hv distinct F (half_pos hε)
    refine eventually_curry_iff.2 ?_
    filter_upwards [Ioo_mem_nhdsGT δ0] with δ hδ
    filter_upwards [h δ hδ] with n hn
    have e : ∫ w, F w ∂(sparseLaw d n (perronRecentered d v δ n) : Measure (Γ → Cloud)) =
        ∫ A, F (perronRecentered d v δ n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n) :=
      integral_map Measurable.of_discrete.aemeasurable F.continuous.aestronglyMeasurable
    rw [Real.dist_eq, e, Real.toNNReal_coe]
    exact hn.trans_lt (half_lt_self hε)
  have l0 : 0 < ((d:ℝ)/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  have c : Continuous fun (y : Γ → Cloud) r => (y r).dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ)) :=
    continuous_pi fun r => (Cloud.continuous_dilate _).comp (continuous_apply r)
  have limit : (recenteredLaw d v).map (fun y r => (y r).dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ))) = plainEdge v := by
    refine Subtype.ext ((Measure.pi_map_pi fun _ => (Cloud.continuous_dilate _).measurable.aemeasurable).trans ?_)
    refine congrArg Measure.pi (funext fun r => ?_)
    have := congrArg Subtype.val (gaussLaw_ginibre (v r) 0 (ratio_pos hd))
    rwa [zero_div] at this
  rw [← limit]
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ law c).congr fun x => ?_
  refine Subtype.ext ((Measure.map_map c.measurable .of_discrete).trans (congrArg (Measure.map · _) ?_))
  funext A r
  have e := edgeMatrix_eq (d:ℝ) (fun (r : Γ) (_ : ℕ) => (perronRadius d x.1 A*v r : ℂ)) x.2 r A
  simp only [Function.comp_def, perronRecentered, perronOwn, ← cloud_dilate l0, e]; rfl

/-- The same along one sequence: there are deterministic δ_n → 0 for which the convergence holds as n → ∞. -/
theorem perron_own_radius_sequence (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => sparseLaw d n (perronOwn d v (δ n) n)) atTop (𝓝 (plainEdge v)) := by
  have h : Tendsto (fun x : ℝ × ℕ × ℕ => sparseLaw d x.2.2 (perronOwn d v x.1 x.2.2)) iterated (𝓝 (plainEdge v)) := by
    intro U hU
    have u : ∀ᶠ x in (𝓝[>] (0:ℝ)).curry atTop, sparseLaw d x.2 (perronOwn d v x.1 x.2) ∈ U :=
      perron_own_radius hd hv distinct hU
    refine eventually_curry_iff.2 ((eventually_curry_iff.1 u).mono fun δ e => ?_)
    exact eventually_curry_iff.2 (.of_forall fun _ => e)
  obtain ⟨δ, _, pos, zero, _, conv⟩ := exists_diagonal h
  exact ⟨δ, pos, zero, conv⟩

end SparseEdge.Perron
