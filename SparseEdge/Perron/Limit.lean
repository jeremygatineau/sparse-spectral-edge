module

public import SparseEdge.Perron.Swap

@[expose] public section


/-! # The random edge is the largest eigenvalue

The configurations and the Perron root P_n = √n(ρ(A)/d-1) converge jointly in law, and the limit is the law of the
configurations together with the random edge P itself. No subsequence and no second Gaussian variable is needed.

* `perron_process` and `perron_edge`: convergence in law, the second in the normalization of the random edge.
* `perron_mean`, `perron_joint`, `perron_edge_mean`: the mean of F(configurations) g(P_n) for bounded continuous F, g.
* `perron_gaussian`: P_n converges in law to N(0,1/(d-1)).

For fixed k the limit is a mixture over a pair (P,S) with E|P-S|² ≤ d⁻ᵏ/(d-1) by `walk_limit`. Replace the growth rate
by the Perron root before the limit (`state_swap`) and S by P after it (`mixture_swap`), and let k → ∞. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron
open Walks MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The limit law: P ~ N(0,1/(d-1)) and, given P, independent configurations with the laws L(P-w_r,d/(d-1)). -/
def perronLimit {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) (w : Γ → ℝ) : ProbabilityMeasure (State Γ) :=
  mixtureOf w (fun r => symmetry_kind (v r)) (ratio_pos hd) (doubled d : Measure (ℝ × ℝ))

variable {d : ℝ≥0} {v : Γ → ℂ} {w : Γ → ℝ} {z : Γ → ℕ → ℂ}

/-- The mean of a Lipschitz function with the growth rate is close to its mean under the limit law. -/
lemma walk_near [Nonempty Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (w r))) {k : ℕ} (hk : 1 ≤ k) (Φ : State Γ →ᵇ ℝ) {L : ℝ}
    (lip : ∀ c x y, |Φ (c, x)-Φ (c, y)| ≤ L*|x-y|) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |∫ A, Φ (walkState d scale z k n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)-
      ∫ y, Φ y ∂(perronLimit hd v w : Measure (State Γ))| ≤ L*√((1/d)^k/((d:ℝ)-1))+ε := by
  by_contra bad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 bad)
  obtain ⟨ν, ψ, hψ, conv⟩ := walk_subseq hd z v hv converges distinct real lim hk hφ
  obtain ⟨μ, fst, int, gap, rfl⟩ := walk_limit (φ := fun i => φ (ψ i)) hd z v real lim hk
    (walk_inputs hd z hv converges distinct lim k) (hφ.comp hψ) conv
  have s0 : 0 < (1/(d:ℝ))^k/((d:ℝ)-1) := div_pos (by positivity) (by linarith)
  have close := mixture_swap (o := w) (fun r => symmetry_kind (v r)) (ratio_pos hd) Φ lip fst int (Real.sqrt_pos.2 s0)
    (gap.trans_eq (Real.sq_sqrt s0.le).symm)
  have c := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 conv Φ).sub_const
    (∫ y, Φ y ∂(perronLimit hd v w : Measure (State Γ)))).abs
  have := (ge_of_tendsto' (b := L*√((1/d)^k/((d:ℝ)-1))+ε) c fun i => ?_).trans close
  · linarith
  · rw [show ∫ y, Φ y ∂(sparseLaw d (φ (ψ i)) (walkState d scale z k (φ (ψ i))) : Measure (State Γ)) =
      ∫ A, Φ (walkState d scale z k (φ (ψ i)) A) ∂bernoulliMatrix (φ (ψ i)) (edgeProb (d:ℝ).toNNReal (φ (ψ i))) from
        integral_map Measurable.of_discrete.aemeasurable Φ.continuous.aestronglyMeasurable]
    exact (not_le.1 (hbad (ψ i))).le

/-- **The configurations and the Perron root converge jointly in law.** Let z_{r,n} → v_r be shifts with
√n(|z_{r,n}|²-1) → w_r, for finitely many distinct points v_r of the unit circle, no two conjugate, with real z_{r,n} at
real v_r. The limit of the last coordinate is the random edge P which governs the configurations. -/
theorem perron_process [Nonempty Γ] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) :
    Tendsto (fun n => sparseLaw d n (perronState d z n)) atTop (𝓝 (perronLimit hd v w)) := by
  refine tendsto_of_tests fun J _ _ η F g hg => ?_
  obtain ⟨Φ, hΦ⟩ := hg.exists_eq
  obtain ⟨L, L0, hL⟩ := flat_lipschitz hg.flat
  choose B hB using fun r => (hg.supp r).exists_bound_of_continuous (hg.smooth r).continuous
  have lip (c x y) : |Φ (c, x)-Φ (c, y)| ≤ (L*∏ r, B r)*|x-y| := by
    rw [hΦ, test, test, ← sub_mul, abs_mul, abs_prod, mul_right_comm]
    exact mul_le_mul (hL _ _) (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hB r _)
      (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have small : Tendsto (fun k : ℕ => (L*∏ r, B r)*√((1/(d:ℝ))^k/((d:ℝ)-1))) atTop (𝓝 0) := by
    have p := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/(d:ℝ)) (by positivity)
      ((div_lt_one (by linarith)).2 hd)).div_const ((d:ℝ)-1)).sqrt.const_mul (L*∏ r, B r)
    simpa using p
  simp only [sparseLaw_test _ hg]
  rw [← hΦ]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k₀, h₀⟩ := state_swap hd z lip Φ.norm_coe_le_norm (show 0 < ε/4 by positivity)
  obtain ⟨k, a, b, c⟩ := ((small.eventually_le_const (show 0 < ε/4 by positivity)).and
    ((eventually_ge_atTop k₀).and (eventually_ge_atTop 1))).exists
  filter_upwards [h₀ k b, walk_near hd hv converges distinct real lim c Φ lip (show 0 < ε/4 by positivity)] with n h1 h2
  rw [Real.dist_eq]
  have := abs_sub_le (∫ A, Φ (perronState d z n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n))
    (∫ A, Φ (walkState d scale z k n A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n))
    (∫ y, Φ y ∂(perronLimit hd v w : Measure (State Γ)))
  linarith

/-- The mean of F g under the limit law. -/
lemma perronLimit_mean (hd : 1 < (d:ℝ)) (F : (Γ → Cloud) →ᵇ ℝ) (g : ℝ →ᵇ ℝ) :
    ∫ y, F y.1*g y.2 ∂(perronLimit hd v w : Measure (State Γ)) =
      ∫ x, (∫ y, F y ∂Measure.pi fun r => (gaussLaw (symmetry (v r)) (x-w r) (d/(d-1)) : Measure Cloud))*g x
        ∂radiusLaw d := by
  let Φ : State Γ →ᵇ ℝ := F.compContinuous ⟨Prod.fst, continuous_fst⟩*g.compContinuous ⟨Prod.snd, continuous_snd⟩
  have cm := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).comp
    (piece_continuous w (fun r => symmetry_kind (v r)) (ratio_pos hd))
  refine (mixtureOf_integral w _ (ratio_pos hd) _ Φ).trans ((doubled_integral _ cm).trans ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine (piece_integral Φ (x, x)).trans ?_
  exact integral_mul_const (g x) fun y => F y

/-- **Means of products**: for bounded continuous F and g the mean of F(configurations) g(P_n) converges to the mean over
P of g(P) times the mean of F under the independent laws L(P-w_r,d/(d-1)). -/
theorem perron_mean [Nonempty Γ] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r)))
    (F : (Γ → Cloud) →ᵇ ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (fun r => cloud (scaled d scale z n r A))*g (perron d A)
        ∂bernoulliMatrix n (edgeProb d n)) atTop
      (𝓝 (∫ x, (∫ y, F y ∂Measure.pi fun r => (gaussLaw (symmetry (v r)) (x-w r) (d/(d-1)) : Measure Cloud))*g x
        ∂radiusLaw d)) := by
  let Φ : State Γ →ᵇ ℝ := F.compContinuous ⟨Prod.fst, continuous_fst⟩*g.compContinuous ⟨Prod.snd, continuous_snd⟩
  rw [← perronLimit_mean hd F g]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (perron_process hd z hv converges distinct real lim) Φ).congr fun n => ?_
  refine (integral_map Measurable.of_discrete.aemeasurable Φ.continuous.aestronglyMeasurable).trans ?_
  rw [Real.toNNReal_coe]; rfl

/-- **The joint limit at the shifts (1+p/√n)^(1/2) v_r**, the form that `walk_joint` has for finite k. -/
theorem perron_joint [Nonempty Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) (p : ℝ) (F : (Γ → Cloud) →ᵇ ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (perronState d (shiftAt v p) n A).1*g (perron d A) ∂bernoulliMatrix n (edgeProb d n)) atTop
      (𝓝 (∫ x, productMean (fun r => symmetry (v r)) (d/(d-1)) F (x-p)*g x ∂radiusLaw d)) :=
  perron_mean hd (shiftAt v p) hv (shiftAt_tendsto v p) distinct (shiftAt_real v p) (shiftAt_offset hv p) F g

/-! ### The normalization of the random edge -/

/-- The configurations {c^(-1/4) n^(3/4) s_j(A/√d-z_{r,n} I)} together with the Perron root. -/
def perronEdge (d : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) : State Γ :=
  (fun r => cloud (edgeMatrix d (z r n) A), perron d A)

omit [Fintype Γ] [DecidableEq Γ] in
lemma rescale_perronState (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) :
    rescale d (perronState d z n A) = perronEdge d z n A :=
  Prod.ext (show (rescale d (walkState d scale z 0 n A)).1 = (edgeState d z 0 n A).1 by rw [rescale_walkState hd]) rfl

/-- **The random edge is the largest eigenvalue**. In the setting of `walk_edge`
the configurations and P_n = √n(ρ(A)/d-1) converge jointly in law. The limit is (configurations, P) with P ~ N(0,1/(d-1))
and, given P, independent configurations with the Ginibre edge laws of parameters (P-w_r)/√c. -/
theorem perron_edge [Nonempty Γ] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) :
    Tendsto (fun n => sparseLaw d n (perronEdge d z n)) atTop
      (𝓝 (randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ)))) := by
  rw [← mixtureOf_rescale hd]
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (perron_process hd z hv converges distinct real lim) (continuous_rescale d)).congr fun n => ?_
  refine Subtype.ext ((Measure.map_map (continuous_rescale d).measurable .of_discrete).trans ?_)
  simp only [Function.comp_def, rescale_perronState hd]; rfl

/-- The same as means of products: the mean of F(configurations) g(P_n) converges to the mean over P of g(P) times the
mean of F under independent Ginibre edge laws of parameters (P-w_r)/√c. -/
theorem perron_edge_mean [Nonempty Γ] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r)))
    (F : (Γ → Cloud) →ᵇ ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (fun r => cloud (edgeMatrix d (z r n) A))*g (perron d A) ∂bernoulliMatrix n (edgeProb d n))
      atTop (𝓝 (∫ x, (∫ y, F y ∂Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x-w r)/√(d/(d-1))) : Measure Cloud))*
        g x ∂radiusLaw d)) := by
  have m := Cloud.continuous_dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ))
  let D : C(Γ → Cloud, Γ → Cloud) := ⟨fun y r => (y r).dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ)),
    continuous_pi fun r => m.comp (continuous_apply r)⟩
  have h := perron_mean hd z hv converges distinct real lim (F.compContinuous D) g
  have e (x : ℝ) : ∫ y, F (D y) ∂(Measure.pi fun r => (gaussLaw (symmetry (v r)) (x-w r) (d/(d-1)) : Measure Cloud)) =
      ∫ y, F y ∂Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x-w r)/√(d/(d-1))) : Measure Cloud) := by
    rw [← integral_map D.continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    refine congrArg (fun μ => ∫ y, F y ∂μ) ((Measure.pi_map_pi fun _ => m.measurable.aemeasurable).trans ?_)
    exact congrArg Measure.pi (funext fun r => congrArg Subtype.val (gaussLaw_ginibre (v r) (x-w r) (ratio_pos hd)))
  simp only [BoundedContinuousFunction.compContinuous_apply, e] at h
  refine h.congr fun n => integral_congr_ae (.of_forall fun A => ?_)
  have := congrArg Prod.fst (rescale_perronState hd z n A)
  exact congrArg (fun y => F y*g (perron d A)) this

/-- The limit for moving shifts, in the same normalization. -/
theorem walk_edge_mean [Nonempty Γ] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r)))
    (F : (Γ → Cloud) →ᵇ ℝ) (g : ℝ →ᵇ ℝ) {L : ℝ}
    (lip : ∀ x y, |g x-g y| ≤ L*|x-y|) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |∫ A, F (edgeState d z k n A).1*g (growth d k A) ∂bernoulliMatrix n (edgeProb d n)-
      ∫ y, F y.1*g y.2 ∂(randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ)) : Measure (State Γ))| ≤
        ‖F‖*L*√((1/d)^k/((d:ℝ)-1))+ε := by
  let Φ : State Γ →ᵇ ℝ := F.compContinuous ⟨Prod.fst, continuous_fst⟩*g.compContinuous ⟨Prod.snd, continuous_snd⟩
  let Ψ := Φ.compContinuous (⟨rescale d, continuous_rescale d⟩ : C(State Γ, State Γ))
  have bound (c x y) : |Ψ (c,x)-Ψ (c,y)| ≤ ‖F‖*L*|x-y| := by
    let a := (rescale d (c,x)).1
    change |F a*g x-F a*g y| ≤ _
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (F.norm_coe_le_norm a) (lip x y) (abs_nonneg _) (norm_nonneg _)
  have h := walk_near hd hv converges distinct real lim hk Ψ bound hε
  rw [← mixtureOf_rescale hd]
  change ∀ᶠ n in atTop, |_ - ∫ y, Φ y ∂((perronLimit hd v w : Measure (State Γ)).map (rescale d))| ≤ _
  rw [integral_map (continuous_rescale d).measurable.aemeasurable Φ.continuous.aestronglyMeasurable]
  have eq (n : ℕ) (A : Sample n) : Ψ (walkState d scale z k n A) = F (edgeState d z k n A).1*g (growth d k A) := by
    change Φ (rescale d _) = _
    rw [rescale_walkState hd]; rfl
  simp only [eq, Real.toNNReal_coe] at h
  exact h

/-- **The Perron root is asymptotically Gaussian**: √n(ρ(A)/d-1) converges in law to N(0,1/(d-1)). -/
theorem perron_gaussian (hd : 1 < (d:ℝ)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, g (perron d A) ∂bernoulliMatrix n (edgeProb d n)) atTop
      (𝓝 (∫ x, g x ∂gaussianReal 0 (1/((d:ℝ)-1)).toNNReal)) := by
  have h := perron_joint (Γ := Unit) (v := fun _ => 1) hd (by simp) (fun r l h => (h (Subsingleton.elim r l)).elim) 0 1 g
  simpa [productMean, -one_div] using h

end SparseEdge.Perron
