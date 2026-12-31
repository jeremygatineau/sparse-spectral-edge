module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import SparseEdge.Eigen.Laws
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # From waves times smooth tests to all bounded continuous tests

Let (H_n, X_n) and (H'_n, X'_n) be tight sequences of random vectors in ℝ × ℝ^J. If
E exp(iτH_n) F(X_n) - E exp(iτH'_n) F(X'_n) → 0 for all real τ and all smooth F with compact support, then
E G(H_n, X_n) - E G(H'_n, X'_n) → 0 for all bounded continuous G (`joint_tests`). The laws need not converge. By
tightness it is enough that two limits along one ultrafilter agree, and they have the same characteristic function. -/

open MeasureTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen

variable {J : Type*} [Fintype J] {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]

/-- A law on ℝ^(1+J) is determined by waves in the first coordinate times smooth tests of the others. -/
lemma law_eq_of_waves {ρ ρ' : Measure (Option J → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (h : ∀ F : (J → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → ∀ τ : ℝ,
      ∫ x, Complex.exp (τ*x none*Complex.I)*F (fun j => x (some j)) ∂ρ =
        ∫ x, Complex.exp (τ*x none*Complex.I)*F (fun j => x (some j)) ∂ρ') : ρ = ρ' := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  let b : (J → ℝ) → ℝ := fun y => ∑ j, y j*L (Pi.single (some j) 1)
  have cb : ContDiff ℝ (⊤ : ℕ∞) b := ContDiff.sum fun j _ => ContDiff.mul (by fun_prop) contDiff_const
  let χ (M : ℕ) : ContDiffBump (0 : J → ℝ) := ⟨M+1, M+2, by positivity, by linarith⟩
  let φ (M : ℕ) (x : Option J → ℝ) : ℂ := Complex.exp (L x*Complex.I)*(χ M fun j => x (some j) : ℝ)
  have eL (x : Option J → ℝ) : L x = L (Pi.single none 1)*x none+b fun j => x (some j) := by
    have := LinearMap.pi_apply_eq_sum_univ (L : (Option J → ℝ) →ₗ[ℝ] ℝ) x
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul, Fintype.sum_option] at this
    have s (i : Option J) : (fun j => if i = j then (1:ℝ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    simp only [s] at this
    rw [this, mul_comm]
  have cφ (M) : Continuous (φ M) := by
    have := (χ M).continuous
    have := L.continuous
    fun_prop
  have bφ (M x) : ‖φ M x‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (χ M).nonneg]
    exact (χ M).le_one
  have eq (M) : ∫ x, φ M x ∂ρ = ∫ x, φ M x ∂ρ' := by
    let F (g : ℝ → ℝ) (y : J → ℝ) := g (b y)*χ M y
    have part (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) := h (F g) ((hg.comp cb).mul (χ M).contDiff)
      ((χ M).hasCompactSupport.mul_left) (L (Pi.single none 1))
    have i (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hb : ∀ x, |g x| ≤ 1) (ρ : Measure (Option J → ℝ))
        [IsProbabilityMeasure ρ] : Integrable (fun x : Option J → ℝ =>
          Complex.exp (L (Pi.single none 1)*x none*Complex.I)*(F g fun j => x (some j) : ℝ)) ρ := by
      refine Integrable.of_bound (C := 1) ?_ (.of_forall fun x => ?_)
      · have := (χ M).continuous
        have := cb.continuous
        have := hg.continuous
        refine Continuous.aestronglyMeasurable ?_
        simp only [F]
        fun_prop
      · rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (χ M).nonneg]
        exact (mul_le_mul (hb _) (χ M).le_one (χ M).nonneg zero_le_one).trans_eq (one_mul 1)
    have e (x : Option J → ℝ) : φ M x = Complex.exp (L (Pi.single none 1)*x none*Complex.I)*
        (F Real.cos fun j => x (some j) : ℝ)+Complex.exp (L (Pi.single none 1)*x none*Complex.I)*
          (F Real.sin fun j => x (some j) : ℝ)*Complex.I := by
      simp only [φ, F]
      rw [eL x]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_mul_I (b _ : ℂ)]
      ring
    simp only [e]
    rw [integral_add (i _ Real.contDiff_cos Real.abs_cos_le_one ρ)
        ((i _ Real.contDiff_sin Real.abs_sin_le_one ρ).mul_const _),
      integral_add (i _ Real.contDiff_cos Real.abs_cos_le_one ρ')
        ((i _ Real.contDiff_sin Real.abs_sin_le_one ρ').mul_const _), integral_mul_const, integral_mul_const,
      part _ Real.contDiff_cos, part _ Real.contDiff_sin]
  have lim (ρ : Measure (Option J → ℝ)) [IsProbabilityMeasure ρ] :
      Tendsto (fun M => ∫ x, φ M x ∂ρ) atTop (𝓝 (∫ x, Complex.exp (L x*Complex.I) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun M => (cφ M).aestronglyMeasurable)
      (integrable_const _) (fun M => .of_forall (bφ M)) (.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖fun j => x (some j)‖⌉₊] with M hM
    have : χ M (fun j => x (some j)) = 1 := (χ M).one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (((Nat.le_ceil _).trans (Nat.cast_le.2 hM)).trans (by simp [χ])))
    simp [φ, this]
  exact tendsto_nhds_unique (lim ρ) ((lim ρ').congr fun M => (eq M).symm)

/-- **Waves times smooth tests are enough.** -/
theorem joint_tests {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}
    (mH : ∀ n, Measurable (H n)) (mH' : ∀ n, Measurable (H' n)) (mX : ∀ n, Measurable (X n))
    (mX' : ∀ n, Measurable (X' n)) (tH : BoundedInLaw P H) (tH' : BoundedInLaw P' H')
    (tX : ∀ j, BoundedInLaw P fun n ω => X n ω j) (tX' : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
    (h : ∀ F : (J → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → ∀ τ : ℝ, Tendsto (fun n =>
      ∫ ω, Complex.exp (τ*H n ω*Complex.I)*F (X n ω) ∂P n-
        ∫ ω, Complex.exp (τ*H' n ω*Complex.I)*F (X' n ω) ∂P' n) atTop (𝓝 0)) (G : ℝ × (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (H n ω, X n ω) ∂P n-∫ ω, G (H' n ω, X' n ω) ∂P' n) atTop (𝓝 0) := by
  let V (n) (ω : Ω n) (i : Option J) : ℝ := i.elim (H n ω) (X n ω)
  let V' (n) (ω : Ω' n) (i : Option J) : ℝ := i.elim (H' n ω) (X' n ω)
  have mV (n) : Measurable (V n) := Measurable.of_eval fun i => by
    cases i; exacts [mH n, (measurable_pi_apply _).comp (mX n)]
  have mV' (n) : Measurable (V' n) := Measurable.of_eval fun i => by
    cases i; exacts [mH' n, (measurable_pi_apply _).comp (mX' n)]
  have t := tight_pi mV fun i => by cases i; exacts [tH, tX _]
  have t' := tight_pi mV' fun i => by cases i; exacts [tH', tX' _]
  let law (n) : ProbabilityMeasure (Option J → ℝ) :=
    ⟨(P n).map (V n), inferInstance⟩
  let law' (n) : ProbabilityMeasure (Option J → ℝ) :=
    ⟨(P' n).map (V' n), inferInstance⟩
  have t : IsTightMeasureSet {((μ : ProbabilityMeasure (Option J → ℝ)) : Measure (Option J → ℝ)) | μ ∈ range law} :=
    t.subset (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩)
  have t' : IsTightMeasureSet {((μ : ProbabilityMeasure (Option J → ℝ)) : Measure (Option J → ℝ)) | μ ∈ range law'} :=
    t'.subset (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩)
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨ρ, -, hρ⟩ := (isCompact_closure_of_isTightMeasureSet t).ultrafilter_le_nhds (U.map law)
    (le_principal_iff.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩ : law ⁻¹' closure (range law) ∈ U))
  obtain ⟨ρ', -, hρ'⟩ := (isCompact_closure_of_isTightMeasureSet t').ultrafilter_le_nhds (U.map law')
    (le_principal_iff.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩ : law' ⁻¹' closure (range law') ∈ U))
  have hρ : Tendsto law U (𝓝 ρ) := hρ
  have hρ' : Tendsto law' U (𝓝 ρ') := hρ'
  have eq : (ρ : Measure (Option J → ℝ)) = ρ' := law_eq_of_waves fun F sF cF τ => by
    obtain ⟨B, hB⟩ := cF.exists_bound_of_continuous sF.continuous
    let T : (Option J → ℝ) →ᵇ ℂ := .ofNormedAddCommGroup
      (fun x => Complex.exp (τ*x none*Complex.I)*F fun j => x (some j))
      (by have := sF.continuous; fun_prop) B fun x => by
        rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]; exact hB _
    have a := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hρ T
    have a' := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hρ' T
    have m := tendsto_nhds_unique ((a.sub a').congr fun n => ?_) ((h F sF cF τ).mono_left hU)
    · exact sub_eq_zero.1 m
    · exact congr_arg₂ (· - ·)
        (integral_map (mV n).aemeasurable T.continuous.aestronglyMeasurable)
        (integral_map (mV' n).aemeasurable T.continuous.aestronglyMeasurable)
  let G' : (Option J → ℝ) →ᵇ ℝ := G.compContinuous ⟨fun x => (x none, fun j => x (some j)), by fun_prop⟩
  have l := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ G').sub
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ' G')
  rw [eq, sub_self] at l
  exact l.congr fun n => congr_arg₂ (· - ·)
    (integral_map (mV n).aemeasurable G'.continuous.aestronglyMeasurable)
    (integral_map (mV' n).aemeasurable G'.continuous.aestronglyMeasurable)

end SparseEdge.Eigen
