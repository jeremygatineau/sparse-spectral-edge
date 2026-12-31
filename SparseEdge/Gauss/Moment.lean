module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic
public import SparseEdge.Tools.Positivity

@[expose] public section


/-! # Gaussian matrices and moments of linear forms

`Noise` is the law of one entry: a real or a circular complex Gaussian variable, written through independent real
standard variables. `Noise.mat` is the matrix with independent entries of this law. `Bd μ f B` says that f is measurable
with ∫|f| ≤ B; the bound of a product measure can be taken in one coordinate after the other (`Bd.prod`). The only
estimate for Gaussian variables is `bd_square`: the moments of Σ|ℓⱼ(g)|² for linear forms ℓⱼ are at most those of g₁²
times the powers of the sum of the variances. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
namespace SparseEdge.MicroLaw

/-- Independent standard variables. -/
abbrev std (I : Type*) [Fintype I] : Measure (I → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- An entry law Σ g_a e_a with independent standard g_a. The last identity says that a product
of two independent entries has the covariance of one entry. It holds for real noise and for
circular complex noise. -/
structure Noise where
  c : ℕ
  e : Fin c → ℂ
  unit : ∑ a, ‖e a‖^2 = 1
  iso : ∀ B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ,
    ∑ a, ∑ b, B (e a*e b) (e a*e b) = ∑ a, B (e a) (e a)

/-- Real standard Gaussian entries. -/
def realNoise : Noise := ⟨1, fun _ => 1, by simp, fun B => by simp⟩

/-- Circular complex Gaussian entries with E|g|² = 1. -/
def complexNoise : Noise where
  c := 2
  e := ![((√2)⁻¹ : ℝ), ((√2)⁻¹ : ℝ)*Complex.I]
  unit := by
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  iso B := by
    have r : (√2)⁻¹^2 = (1/2 : ℝ) := by rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    have e0 : (((√2)⁻¹ : ℝ) : ℂ) = (√2)⁻¹ • 1 := by simp
    have e1 : (((√2)⁻¹ : ℝ) : ℂ)*Complex.I = (√2)⁻¹ • Complex.I := by simp
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, e1]
    simp only [e0, smul_mul_smul_comm, mul_one, one_mul, Complex.I_mul_I, map_smul, map_neg, LinearMap.smul_apply,
      LinearMap.neg_apply, smul_eq_mul]
    linear_combination 2*(√2)⁻¹^2*(B 1 1+B Complex.I Complex.I)*r

/-- The matrix with entries of the given noise. -/
def Noise.mat (N : Noise) {ι κ : Type*} (g : ι × κ × Fin N.c → ℝ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => ∑ a, (g (i, j, a) : ℂ)*N.e a

/-! ### Bounded first moments, with Tonelli -/

section bounds
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}

/-- A measurable function whose absolute value has integral at most B. -/
def Bd (μ : Measure Ω) (f : Ω → ℝ) (B : ℝ) : Prop :=
  Measurable f ∧ 0 ≤ B ∧ ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ENNReal.ofReal B

/-- Such a function is integrable. -/
lemma Bd.integrable {f : Ω → ℝ} {B : ℝ} (h : Bd μ f B) : Integrable f μ :=
  ⟨h.1.aestronglyMeasurable, h.2.2.trans_lt ENNReal.ofReal_lt_top⟩

/-- The bound as an inequality of integrals. -/
lemma Bd.le {f : Ω → ℝ} {B : ℝ} (h : Bd μ f B) : ∫ ω, |f ω| ∂μ ≤ B := by
  have := h.2.2
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h.integrable] at this
  exact (ENNReal.ofReal_le_ofReal_iff h.2.1).1 this

/-- A function with smaller absolute value has the same bound. -/
lemma Bd.mono {f g : Ω → ℝ} {B : ℝ} (h : Bd μ g B) (mf : Measurable f) (le : ∀ ω, |f ω| ≤ |g ω|) :
    Bd μ f B :=
  ⟨mf, h.2.1, (lintegral_mono fun ω => by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le ω)).trans h.2.2⟩

/-- The bound can be increased. -/
lemma Bd.weaken {f : Ω → ℝ} {B C : ℝ} (h : Bd μ f B) (le : B ≤ C) : Bd μ f C :=
  ⟨h.1, h.2.1.trans le, h.2.2.trans (ENNReal.ofReal_le_ofReal le)⟩

/-- The bound of a sum of two functions. -/
lemma Bd.add {f g : Ω → ℝ} {A B : ℝ} (h : Bd μ f A) (h' : Bd μ g B) :
    Bd μ (fun ω => f ω+g ω) (A+B) := by
  refine ⟨h.1.add h'.1, add_nonneg h.2.1 h'.2.1, ?_⟩
  rw [ENNReal.ofReal_add h.2.1 h'.2.1]
  calc ∫⁻ ω, ‖f ω+g ω‖ₑ ∂μ ≤ ∫⁻ ω, (‖f ω‖ₑ+‖g ω‖ₑ) ∂μ := lintegral_mono fun ω => eNorm_add_le _ _
    _ = _ := lintegral_add_left h.1.eNorm _
    _ ≤ _ := add_le_add h.2.2 h'.2.2

/-- The bound of a finite sum. -/
lemma Bd.sum {I : Type*} (s : Finset I) {f : I → Ω → ℝ} {B : I → ℝ} (h : ∀ i ∈ s, Bd μ (f i) (B i)) :
    Bd μ (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [measurable_const], by simp, by simp⟩
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The bound of a multiple. -/
lemma Bd.const_mul {f : Ω → ℝ} {B : ℝ} (h : Bd μ f B) (c : ℝ) : Bd μ (fun ω => c*f ω) (|c| * B) := by
  refine ⟨h.1.const_mul c, mul_nonneg (abs_nonneg _) h.2.1, ?_⟩
  simp only [eNorm_mul]
  rw [lintegral_const_mul _ h.1.eNorm, ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  gcongr; exact h.2.2

/-- The bound of a constant. -/
lemma bd_const [IsProbabilityMeasure μ] (c : ℝ) : Bd μ (fun _ => c) |c| :=
  ⟨measurable_const, abs_nonneg _, by simp [Real.eNorm_eq_ofReal_abs]⟩

/-- Tonelli: a bound conditional on the second coordinate. -/
lemma Bd.prod [SFinite μ] [SFinite ν] {f : Ω × Ω' → ℝ} {h : Ω' → ℝ} {c B : ℝ} (mf : Measurable f)
    (c0 : 0 ≤ c) (inner : ∀ y, Bd μ (fun x => f (x, y)) (c*|h y|)) (outer : Bd ν h B) :
    Bd (μ.prod ν) f (c*B) := by
  refine ⟨mf, mul_nonneg c0 outer.2.1, ?_⟩
  rw [lintegral_prod_symm _ mf.eNorm.aemeasurable]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal c*‖h y‖ₑ ∂ν := lintegral_mono fun y => by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul c0]; exact (inner y).2.2
    _ = ENNReal.ofReal c*∫⁻ y, ‖h y‖ₑ ∂ν := lintegral_const_mul _ outer.1.eNorm
    _ ≤ _ := by rw [ENNReal.ofReal_mul c0]; gcongr; exact outer.2.2

/-- The bound does not change under a measure preserving map. -/
lemma Bd.comp {f : Ω → ℝ} {B : ℝ} (h : Bd μ f B) {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) :
    Bd ν (fun ω => f (φ ω)) B :=
  ⟨h.1.comp hφ.measurable, h.2.1, by rw [hφ.lintegral_comp h.1.eNorm]; exact h.2.2⟩

end bounds

/-! ### Linear forms -/

section linear
variable {I : Type*} [Fintype I]

lemma std_linear (a : I → ℝ) :
    (std I).map (fun g => ∑ i, a i*g i) = gaussianReal 0 (∑ i, a i^2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ I)) (innerSL ℝ (WithLp.toLp 2 a))
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at h
  rw [← h]; congr 1; ext g; simp [PiLp.inner_apply, mul_comm]

lemma eLpNorm_linear (a : I → ℝ) (p : ℝ≥0∞) : eLpNorm (fun g => (∑ i, a i*g i)^2) p (std I)
    = ENNReal.ofReal (∑ i, a i^2)*eLpNorm (fun x => x^2) p (gaussianReal 0 1) := by
  have s0 : 0 ≤ ∑ i, a i^2 := by positivity
  have law : (std I).map (fun g => ∑ i, a i*g i) = (gaussianReal 0 1).map (fun x => √(∑ i, a i^2)*x) := by
    rw [std_linear, gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt s0, Real.coe_toNNReal _ s0]
  have m : ∀ μ : Measure ℝ, AEStronglyMeasurable (fun x : ℝ => x^2) μ := fun μ => by fun_prop
  have ma : Measurable fun g : I → ℝ => ∑ i, a i*g i := by fun_prop
  calc _ = eLpNorm (fun x => x^2) p ((std I).map (fun g => ∑ i, a i*g i)) :=
        (eLpNorm_map_measure (m _) ma.aemeasurable).symm
    _ = eLpNorm ((∑ i, a i^2) • fun x : ℝ => x^2) p (gaussianReal 0 1) := by
        rw [law, eLpNorm_map_measure (m _) (by fun_prop)]
        congr 1; ext x; simp [mul_pow, Real.sq_sqrt s0]
    _ = _ := by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal s0]

lemma eLpNorm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    ∫⁻ ω, ‖f ω^(k+1)‖ₑ ∂μ = eLpNorm f (k+1 : ℕ) μ^(k+1) := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := (k+1 : ℕ)) (by positivity) hf.aestronglyMeasurable (μ := μ)
  simpa only [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.coe_natCast, eNorm_pow] using this.symm

/-- The moments of the square of a standard variable. -/
def momC (k : ℕ) : ℝ := ∫ x : ℝ, (x^2)^k ∂(gaussianReal 0 1)

/-- The moments are nonnegative. -/
lemma momC_nonneg (k : ℕ) : 0 ≤ momC k := integral_nonneg fun _ => by positivity

lemma eLpNorm_gauss (k : ℕ) :
    eLpNorm (fun x => x^2) (k+1 : ℕ) (gaussianReal 0 1)^(k+1) = ENNReal.ofReal (momC (k+1)) := by
  have m := (memLp_id_gaussianReal (μ := 0) (v := 1) ((2*(k+1) : ℕ) : ℝ≥0)).integrable_norm_pow'
  rw [← eLpNorm_pow (by fun_prop), momC, ofReal_integral_eq_lintegral_ofReal
    (m.congr (.of_forall fun x => by simp [pow_mul, sq_abs])) (.of_forall fun x => by positivity)]
  exact lintegral_congr fun x => Real.eNorm_eq_ofReal (by positivity)

/-- Moments of a sum of squared linear forms, by Minkowski's inequality. -/
lemma bd_square {J : Type*} [Fintype J] (v : J → I → ℂ) (k : ℕ) :
    Bd (std I) (fun g => (∑ j, ‖∑ i, (g i : ℂ)*v j i‖^2)^(k+1))
      (momC (k+1)*(∑ j, ∑ i, ‖v j i‖^2)^(k+1)) := by
  let a : J × Bool → I → ℝ := fun q i => if q.2 then (v q.1 i).re else (v q.1 i).im
  have e : ∀ g : I → ℝ, ∑ j, ‖∑ i, (g i : ℂ)*v j i‖^2 = ∑ q, (∑ i, a q i*g i)^2 := fun g => by
    simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Fintype.sum_prod_type, Fintype.sum_bool, a,
      sum_add_distrib]
    simp [Complex.re_sum, Complex.im_sum, mul_comm]
  have e' : ∑ j, ∑ i, ‖v j i‖^2 = ∑ q, ∑ i, a q i^2 := by
    simp [a, Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply, sum_add_distrib, ← sq]
  refine ⟨by fun_prop, mul_nonneg (momC_nonneg _) (by positivity), ?_⟩
  simp only [e, e']
  rw [eLpNorm_pow (by fun_prop), mul_comm, ENNReal.ofReal_mul (by positivity), ← eLpNorm_gauss,
    ENNReal.ofReal_pow (by positivity), ← mul_pow]
  gcongr
  calc _ = eLpNorm (∑ q, fun g : I → ℝ => (∑ i, a q i*g i)^2) (k+1 : ℕ) (std I) := by congr 1; ext g; simp
    _ ≤ ∑ q, eLpNorm (fun g : I → ℝ => (∑ i, a q i*g i)^2) (k+1 : ℕ) (std I) :=
        eLpNorm_sum_le (by exact_mod_cast Nat.succ_pos k)
    _ = _ := by
        simp only [eLpNorm_linear, ← sum_mul]
        rw [ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity]

end linear
end SparseEdge.MicroLaw
