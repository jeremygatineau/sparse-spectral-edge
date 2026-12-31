module

public import SparseEdge.Walks.Limit
public import SparseEdge.Walks.RecenteringCuts

@[expose] public section


/-! # The configurations at one deterministic shift, jointly with the growth rate

First step of the recentering theorem. `ownRadius` is the radius of a graph, R² = 1+[P]_δ/√n with the growth rate P of
its number of walks, rounded to a multiple of δ, and `recentered` are the configurations at the shifts R·v_r. If P is
rounded to p, these are the configurations at the deterministic shifts `shiftAt v p` (`recentered_eq`).

At such shifts `walk_limit` gives the joint law with the growth rate. `walk_joint` replaces its limit S by P. For a test
with Lipschitz constant L the cost is L E|P-S| ≤ L (d⁻ᵏ/(d-1))^(1/2). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ]

/-! ### The limit laws -/

/-- Independent configurations with the laws L(x,c). -/
def productLaw (Z : Γ → Noise) (x c : ℝ) : ProbabilityMeasure (Γ → Cloud) :=
  ⟨Measure.pi fun r => (gaussLaw (Z r) x c : Measure Cloud), inferInstance⟩

/-- **The law of the recentered configurations**: independent, with the laws L(0,d/(d-1)), real at ±1. -/
def recenteredLaw (d : ℝ) (v : Γ → ℂ) : ProbabilityMeasure (Γ → Cloud) :=
  productLaw (fun r => symmetry (v r)) 0 (d/(d-1))

variable {Z : Γ → Noise} {ϑ : Γ → ℝ} {c : ℝ}

/-- The pieces of a mixture with equal offsets p. -/
lemma piece_product (p : ℝ) (x : ℝ × ℝ) : (piece Z (fun _ => p) c x : Measure (State Γ)) =
    (productLaw Z (x.1-p) c : Measure (Γ → Cloud)).prod (Measure.dirac x.2) := rfl

lemma productLaw_continuous (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) : Continuous fun x => productLaw Z x c := by
  classical
  have e (x : ℝ) : productLaw Z x c = (piece Z (fun _ => 0) c (x, 0)).map Prod.fst := by
    refine Subtype.ext (Eq.symm ?_)
    change Measure.map Prod.fst (piece Z (fun _ => 0) c (x, 0) : Measure (State Γ)) = _
    rw [piece_product, Measure.map_fst_prod]
    simp
  simp only [e]
  exact (ProbabilityMeasure.continuous_map continuous_fst).comp
    ((piece_continuous _ h hc).comp (continuous_id.prodMk continuous_const))

/-- The mean of F under independent laws L(x,c). -/
def productMean (Z : Γ → Noise) (c : ℝ) (F : (Γ → Cloud) →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ w, F w ∂(productLaw Z x c : Measure (Γ → Cloud))

lemma productMean_continuous (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (F : (Γ → Cloud) →ᵇ ℝ) :
    Continuous (productMean Z c F) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (productLaw_continuous h hc)

lemma productMean_bound (F : (Γ → Cloud) →ᵇ ℝ) (x : ℝ) : |productMean Z c F x| ≤ ‖F‖ := F.norm_integral_le_norm _

/-! ### The shifts -/

/-- The shift in the direction v_r with the deterministic offset p, z = (1+p/√n)^(1/2) v_r. -/
def shiftAt (v : Γ → ℂ) (p : ℝ) (r : Γ) (n : ℕ) : ℂ := (√(1+p/√n) : ℝ)*v r

/-- The radius of a graph from its number of walks, R² = 1+[P]_δ/√n. It is 0 if the right side is negative. -/
def ownRadius (d δ : ℝ) (k : ℕ) {n : ℕ} (A : Sample n) : ℝ := √(1+rounded δ (growth d k A)/√n)

/-- The configurations at the shifts R·v_r, measured from the graph's own radius. -/
def recentered (d : ℝ) (v : Γ → ℂ) (δ : ℝ) (k n : ℕ) (A : Sample n) : Γ → Cloud :=
  fun r => cloud (((scale n : ℂ)⁻¹) • shifted d (ownRadius d δ k A*v r) A)

omit [Fintype Γ] in
/-- On the graphs with the rounded statistic δm the shifts are deterministic. -/
lemma recentered_eq {d δ : ℝ} {v : Γ → ℂ} {k n : ℕ} {A : Sample n} {m : ℤ} (h : round (growth d k A/δ) = m) :
    recentered d v δ k n A = (walkState d scale (shiftAt v (δ*m)) k n A).1 := by
  funext r
  simp only [recentered, ownRadius, rounded, h]; rfl

omit [Fintype Γ] in
/-- The offset of `shiftAt` tends to p. -/
lemma shiftAt_offset {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1) (p : ℝ) (r : Γ) :
    Tendsto (offset (shiftAt v p) r) atTop (𝓝 p) := by
  have big : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => 1+p/√(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := p)).div_atTop big |>.const_add 1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually_const_lt one_pos, big.eventually_gt_atTop 0] with n h s
  rw [offset, shiftAt, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h.le]
  field_simp
  ring

omit [Fintype Γ] in
lemma shiftAt_real (v : Γ → ℂ) (p : ℝ) (r : Γ) (h : (v r).im = 0) (n : ℕ) : (shiftAt v p r n).im = 0 := by
  simp [shiftAt, h]

omit [Fintype Γ] in
lemma shiftAt_tendsto (v : Γ → ℂ) (p : ℝ) (r : Γ) : Tendsto (shiftAt v p r) atTop (𝓝 (v r)) := by
  have big : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => √(1+p/√(n:ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := p)).div_atTop big |>.const_add 1).sqrt
  have := ((Complex.continuous_ofReal.tendsto _).comp lim).mul_const (v r)
  rw [Complex.ofReal_one, one_mul] at this
  exact this

/-! ### One deterministic shift -/
variable [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ} {k : ℕ}

/-- The law of P, the Gaussian with variance 1/(d-1). -/
abbrev radiusLaw (d : ℝ) : Measure ℝ := gaussianReal 0 (1/(d-1)).toNNReal

/-- **The joint limit with P in place of the growth rate**, up to the distance of P and S. This is the display after
-/
theorem walk_joint (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) (hk : 1 ≤ k) {p : ℝ}
    (inp : WalkInputs d k (shiftAt v p) fun r => symmetry (v r)) (F : (Γ → Cloud) →ᵇ ℝ)
    {g : ℝ → ℝ} (cg : Continuous g) (g1 : ∀ x, |g x| ≤ 1) {L : ℝ} (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, |∫ A, F (walkState d scale (shiftAt v p) k n A).1*g (growth d k A)
        ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)-
      ∫ x, productMean (fun r => symmetry (v r)) (d/(d-1)) F (x-p)*g x ∂radiusLaw d| ≤
        ‖F‖*(L*√((1/d)^k/((d:ℝ)-1)))+ε := by
  by_contra bad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 bad)
  obtain ⟨ν, ψ, hψ, conv⟩ := walk_subseq (k := k) hd (shiftAt v p) v hv (shiftAt_tendsto v p) distinct
    (shiftAt_real v p) (shiftAt_offset hv p) hk hφ
  obtain ⟨μ, fst, int, gap, rfl⟩ := walk_limit (k := k) (φ := fun i => φ (ψ i)) hd (shiftAt v p) v (shiftAt_real v p)
    (shiftAt_offset hv p) hk inp (hφ.comp hψ) conv
  let M := productMean (fun r => symmetry (v r)) (d/(d-1)) F
  have cM : Continuous M := productMean_continuous (fun r => symmetry_kind (v r)) (ratio_pos hd) F
  have bM (x) : |M x| ≤ ‖F‖ := productMean_bound F x
  let G : ℝ →ᵇ ℝ := .ofNormedAddCommGroup g cg 1 g1
  let Φ : State Γ →ᵇ ℝ := F.compContinuous ⟨Prod.fst, continuous_fst⟩*G.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hΦ (y : State Γ) : Φ y = F y.1*g y.2 := rfl
  have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 conv Φ
  have value : ∫ y, Φ y ∂(mixtureOf (fun _ => p) (fun r => symmetry_kind (v r)) (ratio_pos hd) (μ : Measure (ℝ × ℝ)) :
      Measure (State Γ)) = ∫ x, M (x.1-p)*g x.2 ∂(μ : Measure (ℝ × ℝ)) := by
    rw [mixtureOf_integral]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hΦ, piece_product]
    rw [integral_prod_mul (fun w => F w) g, integral_dirac]
    rfl
  have target : ∫ x, M (x-p)*g x ∂radiusLaw d = ∫ x, M (x.1-p)*g x.1 ∂(μ : Measure (ℝ × ℝ)) := by
    rw [radiusLaw, ← fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have bdd {f : ℝ × ℝ → ℝ} (cf : Continuous f) (bf : ∀ x, |f x| ≤ 1) :
      Integrable (fun x => M (x.1-p)*f x) (μ : Measure (ℝ × ℝ)) := by
    refine .of_bound (by fun_prop) (‖F‖*1) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (bM _) (bf x) (norm_nonneg _) (norm_nonneg _)
  -- the distance of P and S
  let s := √((1/d)^k/((d:ℝ)-1))
  have s0 : 0 < s := Real.sqrt_pos.2 (div_pos (by positivity) (by linarith))
  have ss : s^2 = (1/d)^k/((d:ℝ)-1) := Real.sq_sqrt (Real.sqrt_pos.1 s0).le
  have young (x : ℝ × ℝ) : |x.1-x.2| ≤ ((x.1-x.2)^2/s+s)/2 := by
    rw [← sq_abs (x.1-x.2), le_div_iff₀ two_pos, div_add' _ _ _ s0.ne', le_div_iff₀ s0]
    nlinarith [sq_nonneg (|x.1-x.2|-s)]
  have iy : Integrable (fun x : ℝ × ℝ => ((x.1-x.2)^2/s+s)/2) (μ : Measure (ℝ × ℝ)) :=
    ((int.div_const s).add (integrable_const s)).div_const 2
  have ia : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ : Measure (ℝ × ℝ)) :=
    iy.mono' (by fun_prop) (.of_forall fun x => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact young x)
  have dist : ∫ x, |x.1-x.2| ∂(μ : Measure (ℝ × ℝ)) ≤ s := by
    refine (integral_mono ia iy young).trans ?_
    rw [integral_div, integral_add (int.div_const s) (integrable_const s), integral_div, integral_const,
      probReal_univ, one_smul]
    rw [← ss] at gap
    have := div_le_div_of_nonneg_right gap s0.le
    rw [pow_two, mul_div_cancel_right₀ _ s0.ne'] at this
    linarith
  have L0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 1 0)
  have close : |∫ x, M (x.1-p)*g x.2 ∂(μ : Measure (ℝ × ℝ))-∫ x, M (x-p)*g x ∂radiusLaw d| ≤ ‖F‖*(L*s) := by
    rw [target, ← integral_sub (bdd (by fun_prop) fun x => g1 _) (bdd (by fun_prop) fun x => g1 _),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun x : ℝ × ℝ => ‖F‖*(L*|x.1-x.2|)) ((ia.const_mul L).const_mul ‖F‖)
      (.of_forall fun x => ?_)).trans ?_
    · rw [← mul_sub, norm_mul]
      refine mul_le_mul (bM _) ?_ (norm_nonneg _) (norm_nonneg _)
      rw [abs_sub_comm x.1]; exact hL _ _
    · rw [integral_const_mul, integral_const_mul]; gcongr
  rw [value] at lim
  have : ‖F‖*(L*s)+ε ≤ ‖F‖*(L*s) := by
    refine le_trans (ge_of_tendsto' ((lim.sub_const (∫ x, M (x-p)*g x ∂radiusLaw d)).abs) fun i => ?_) close
    have e : ∫ y, Φ y ∂(sparseLaw d (φ (ψ i)) (walkState d scale (shiftAt v p) k (φ (ψ i))) : Measure (State Γ)) =
        ∫ A, F (walkState d scale (shiftAt v p) k (φ (ψ i)) A).1*g (growth d k A)
          ∂bernoulliMatrix (φ (ψ i)) (edgeProb (d:ℝ).toNNReal (φ (ψ i))) :=
      integral_map Measurable.of_discrete.aemeasurable Φ.continuous.aestronglyMeasurable
    rw [e]
    exact (not_le.1 (hbad (ψ i))).le
  linarith

/-- The law of the growth rate is close to that of P. -/
theorem growth_joint (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) (hk : 1 ≤ k) {p : ℝ}
    (inp : WalkInputs d k (shiftAt v p) fun r => symmetry (v r))
    {g : ℝ → ℝ} (cg : Continuous g) (g1 : ∀ x, |g x| ≤ 1) {L : ℝ} (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, |∫ A, g (growth d k A) ∂bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)-∫ x, g x ∂radiusLaw d| ≤
      L*√((1/d)^k/((d:ℝ)-1))+ε := by
  have e (x) : productMean (fun r => symmetry (v r)) (d/(d-1)) 1 x = 1 := by simp [productMean]
  have := walk_joint hd hv distinct hk inp 1 cg g1 hL hε
  simpa only [e, FunLike.coe_one, Pi.one_apply, one_mul, norm_one] using this

end SparseEdge.Walks
