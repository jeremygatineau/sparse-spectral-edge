module

public import SparseEdge.Process.Parts
public import SparseEdge.Tools.Mean
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-! # A Gaussian law from one identity, with a rate

Let U be a random variable, X a complex weight with |X| ≤ 1, and suppose that E X U f(U) = v E X f'(U) up to M ε for
every test f which is bounded by M together with its first two derivatives. For the weight 1 this is Stein's
characterization of the law N(0,v). Then E X h(U) is close to E X · E h(√v g) with a standard Gaussian g.

`gauss_path` proves this for smooth h: along the path sin(φ) U + cos(φ) √v g the derivative of the mean is an instance of
the identity. No equation has to be solved. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SparseEdge.MicroLaw.Rate

/-- Integration by parts for a function of an affine image of a standard Gaussian. -/
lemma affine_parts {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') {A : ℝ}
    (hA : ∀ x, |f x| ≤ A) (hA' : ∀ x, |f' x| ≤ A) (a b : ℝ) :
    Integrable (fun g => g*f (a+b*g)) (gaussianReal 0 1) ∧
      ∫ g, g*f (a+b*g) ∂gaussianReal 0 1 = b*∫ g, f' (a+b*g) ∂gaussianReal 0 1 := by
  have c : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have i0 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have i1 : Integrable (fun g => g*f (a+b*g)) (gaussianReal 0 1) :=
    i0.mul_bdd (c.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun x => hA _)
  have i2 : Integrable (fun g => b*f' (a+b*g)) (gaussianReal 0 1) :=
    (Integrable.of_bound (hc.comp (by fun_prop)).aestronglyMeasurable A (.of_forall fun x => hA' _)).const_mul b
  refine ⟨i1, ?_⟩
  have := Process.gauss_parts (h := fun g => f (a+b*g)) (h' := fun g => b*f' (a+b*g)) (fun x => ?_)
    (.of_bound (c.comp (by fun_prop)).aestronglyMeasurable A (.of_forall fun x => hA _)) (i1.sub i2)
  · rw [integral_sub i1 i2, integral_const_mul] at this
    linarith
  · have := (hd (a+b*x)).comp x (((hasDerivAt_id x).const_mul b).const_add a)
    simpa [mul_comm, Function.comp_def] using this

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℂ} {U : Ω → ℝ} {v ε : ℝ}

/-- One sample of the path from √v g to u. -/
lemma path_deriv (hv : 0 ≤ v) {h h' h'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt h (h' x) x)
    (h2 : ∀ x, HasDerivAt h' (h'' x) x) (hc : Continuous h'') {A : ℝ} (b0 : ∀ x, |h x| ≤ A) (b1 : ∀ x, |h' x| ≤ A)
    (b2 : ∀ x, |h'' x| ≤ A) (u φ : ℝ) :
    HasDerivAt (fun φ => ∫ g, h (Real.sin φ*u+Real.cos φ*√v*g) ∂gaussianReal 0 1)
      (∫ g, Real.cos φ*(u*h' (Real.sin φ*u+Real.cos φ*√v*g)-v*(Real.sin φ*h'' (Real.sin φ*u+Real.cos φ*√v*g)))
        ∂gaussianReal 0 1) φ := by
  have A0 := (abs_nonneg _).trans (b0 0)
  have c0 : Continuous h := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have c1 : Continuous h' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have i0 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  let x φ g := Real.sin φ*u+Real.cos φ*√v*g
  have dx (φ g) : HasDerivAt (fun φ => x φ g) (Real.cos φ*u-Real.sin φ*√v*g) φ :=
    (((Real.hasDerivAt_sin φ).mul_const u).add (((Real.hasDerivAt_cos φ).mul_const √v).mul_const g)).congr_deriv
      (by ring)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := φ) (s := univ)
    (F := fun φ g => h (x φ g)) (F' := fun φ g => h' (x φ g)*(Real.cos φ*u-Real.sin φ*√v*g))
    (bound := fun g => A*(|u|+√v*|g|)) univ_mem (.of_forall fun φ => (c0.comp (by fun_prop)).aestronglyMeasurable)
    (.of_bound (c0.comp (by fun_prop)).aestronglyMeasurable A (.of_forall fun g => b0 _))
    ((c1.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun g φ _ => ?_) (((integrable_const _).add (i0.abs.const_mul _)).const_mul _)
    (.of_forall fun g φ _ => (h1 _).comp φ (dx φ g))).2
  · refine key.congr_deriv ?_
    obtain ⟨i1, e1⟩ := affine_parts h2 hc b1 b2 (Real.sin φ*u) (Real.cos φ*√v)
    have i2 : Integrable (fun g => h' (x φ g)) (gaussianReal 0 1) :=
      .of_bound (c1.comp (by fun_prop)).aestronglyMeasurable A (.of_forall fun g => b1 _)
    have i3 : Integrable (fun g => h'' (x φ g)) (gaussianReal 0 1) :=
      .of_bound (hc.comp (by fun_prop)).aestronglyMeasurable A (.of_forall fun g => b2 _)
    calc _ = ∫ g, (Real.cos φ*u*h' (x φ g)-Real.sin φ*√v*(g*h' (x φ g))) ∂gaussianReal 0 1 := by
          congr 1; funext g; ring
      _ = Real.cos φ*(u*∫ g, h' (x φ g) ∂gaussianReal 0 1-v*(Real.sin φ*∫ g, h'' (x φ g) ∂gaussianReal 0 1)) := by
          rw [integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, e1]
          linear_combination (-Real.sin φ*Real.cos φ*∫ g, h'' (x φ g) ∂gaussianReal 0 1)*Real.mul_self_sqrt hv
      _ = _ := by
          rw [integral_const_mul, integral_sub (i2.const_mul _) ((i3.const_mul _).const_mul _), integral_const_mul,
            integral_const_mul, integral_const_mul]
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (b1 _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) A0
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

omit [IsProbabilityMeasure P] in
/-- The mean over the Gaussian variable and the mean over the sample may be exchanged. -/
lemma mean_swap [IsFiniteMeasure P] {γ : Measure ℝ} (X : Ω → ℂ) {k : Ω → ℝ → ℝ} (hk : ∀ w, Integrable (k w) γ) :
    ∫ w, X w*((∫ g, k w g ∂γ : ℝ) : ℂ) ∂P = ∫ g, ∫ w, X w*(k w g : ℂ) ∂P ∂γ := by
  have := Fintype.ofFinite Ω
  simp only [integral_fintype Integrable.of_finite]
  have i (w : Ω) : Integrable (fun g => P.real {w} • (X w*(k w g : ℂ))) γ :=
    (((hk w).ofReal).const_mul (X w)).smul (P.real {w})
  refine .trans (Finset.sum_congr rfl fun w _ => ?_) (integral_finsetSum _ fun w _ => i w).symm
  rw [integral_smul, integral_const_mul, integral_complex_ofReal]

/-- **The Gaussian path.** -/
theorem gauss_path (hv : 0 ≤ v) {h h' h'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt h (h' x) x)
    (h2 : ∀ x, HasDerivAt h' (h'' x) x) (hc : Continuous h'') {A : ℝ} (b0 : ∀ x, |h x| ≤ A) (b1 : ∀ x, |h' x| ≤ A)
    (b2 : ∀ x, |h'' x| ≤ A)
    (eq : ∀ m, ∀ θ ∈ Icc (0:ℝ) 1,
      ‖∫ w, X w*((U w*h' (θ*U w+m)-v*(θ*h'' (θ*U w+m)) : ℝ) : ℂ) ∂P‖ ≤ ε) :
    ‖∫ w, X w*(h (U w) : ℂ) ∂P-(∫ w, X w ∂P)*(∫ g, h (√v*g) ∂gaussianReal 0 1 : ℝ)‖ ≤ 2*ε := by
  have := Fintype.ofFinite Ω
  let x (φ : ℝ) (w : Ω) (g : ℝ) := Real.sin φ*U w+Real.cos φ*√v*g
  let H (φ : ℝ) := ∫ w, X w*((∫ g, h (x φ w g) ∂gaussianReal 0 1 : ℝ) : ℂ) ∂P
  let k (φ : ℝ) (w : Ω) (g : ℝ) := Real.cos φ*(U w*h' (x φ w g)-v*(Real.sin φ*h'' (x φ w g)))
  have dH (φ) : HasDerivAt H (∫ w, X w*((∫ g, k φ w g ∂gaussianReal 0 1 : ℝ) : ℂ) ∂P) φ := by
    simp only [H, integral_fintype Integrable.of_finite]
    exact .fun_sum fun w _ => (((path_deriv hv h1 h2 hc b0 b1 b2 (U w) φ).ofReal_comp).const_mul (X w)).const_smul _
  have c1 : Continuous h' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have ik (φ w) : Integrable (k φ w) (gaussianReal 0 1) := by
    have ck : Continuous (k φ w) := by simp only [k, x]; fun_prop
    refine .of_bound ck.aestronglyMeasurable (1*(|U w| *A+v*(1*A))) (.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (Real.abs_cos_le_one _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) zero_le_one
    · rw [abs_mul]; gcongr; exact b1 _
    · rw [abs_mul, abs_mul, abs_of_nonneg hv]; gcongr; exacts [Real.abs_sin_le_one _, b2 _]
  have bH (φ) (hφ : φ ∈ Ico 0 (Real.pi/2)) : ‖∫ w, X w*((∫ g, k φ w g ∂gaussianReal 0 1 : ℝ) : ℂ) ∂P‖ ≤ ε := by
    rw [mean_swap X (ik φ)]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)).trans_eq (by simp : ε*_ = ε)
    have s0 := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have q := eq (Real.cos φ*√v*g) (Real.sin φ) ⟨s0, Real.sin_le_one φ⟩
    have : ∫ w, X w*(k φ w g : ℂ) ∂P = Real.cos φ*∫ w, X w*((U w*h' (x φ w g)-v*(Real.sin φ*h'' (x φ w g)) : ℝ) : ℂ) ∂P := by
      rw [← integral_const_mul]; congr 1; funext w; simp only [k]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans q
  have m := norm_image_sub_le_of_norm_deriv_le_segment' (f := H) (a := 0) (b := Real.pi/2)
    (fun φ _ => (dH φ).hasDerivWithinAt) bH (Real.pi/2) ⟨by positivity, le_rfl⟩
  have e1 : H (Real.pi/2) = ∫ w, X w*(h (U w) : ℂ) ∂P := by simp [H, x]
  have e0 : H 0 = (∫ w, X w ∂P)*(∫ g, h (√v*g) ∂gaussianReal 0 1 : ℝ) := by simp [H, x, integral_mul_const]
  rw [e1, e0, sub_zero] at m
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (eq 0 0 (by simp))
  exact m.trans (by nlinarith [Real.pi_le_four])

end SparseEdge.MicroLaw.Rate
