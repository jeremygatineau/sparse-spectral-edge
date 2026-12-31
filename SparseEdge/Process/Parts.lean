module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Gauss.Moment
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # Gaussian integration by parts for matrix fields

Let G be a matrix with independent real or circular complex standard Gaussian entries. For a bounded field V with
bounded derivative dV, `field_parts` states

    E Re Tr G*V(M+sG) = s E div V(M+sG),    div V = Σ_p Re Tr E_p* dV(E_p),

where E_p runs over the unit directions of the noise. The predicate `Smooth V dV` collects the assumptions. It is closed
under sums, products and composition, so the derivative of an explicit field is found along with its bounds.

Derivatives of resolvents consist of the terms X ↦ PXR, X ↦ PX*R and X ↦ Re Tr(X*W) V. Their divergences are
`dive_mid`, `dive_star` and `dive_rank`. They hold for both symmetry classes, with ϑ = 1 for real and ϑ = 0 for complex
noise. The basic fact is `std_parts`, integration by parts in one coordinate of a standard vector. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Function
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Process

/-! ### One coordinate -/

/-- One Gaussian variable: x h - h' is the derivative of -h with respect to the Gaussian density. -/
lemma gauss_parts {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (i : Integrable h (gaussianReal 0 1))
    (i' : Integrable (fun x => x*h x-h' x) (gaussianReal 0 1)) : ∫ x, (x*h x-h' x) ∂gaussianReal 0 1 = 0 := by
  have density {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
      Integrable fun x => gaussianPDFReal 0 1 x • f x := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
    simpa [toReal_gaussianPDF] using (integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable (.of_forall fun x => gaussianPDF_lt_top)).1 hf
  have pdf (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
    have := ((((hasDerivAt_id x).fun_pow 2).fun_neg.div_const 2).exp).const_mul (√(2*Real.pi))⁻¹
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, id] at this ⊢
    exact this.congr_deriv (by push_cast; ring)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) (density i') (density i).neg
  exact ((pdf x).fun_smul (hd x)).neg.congr_deriv (by simp only [smul_eq_mul]; ring)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Resampling one coordinate. -/
lemma resample (k : I) : MeasurePreserving (fun p : ℝ × (I → ℝ) => update p.2 k p.1)
    ((gaussianReal 0 1).prod (std I)) (std I) := by
  have m : Measurable fun p : ℝ × (I → ℝ) => update p.2 k p.1 := measurable_update'.comp measurable_swap
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  have box : (fun p : ℝ × (I → ℝ) => update p.2 k p.1) ⁻¹' Set.univ.pi s =
      s k ×ˢ Set.univ.pi (update s k Set.univ) := by
    ext ⟨x, g⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, update_apply]
    grind
  rw [Measure.map_apply m (.univ_pi hs), box, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ k),
    ← mul_prod_erase _ (fun i => gaussianReal 0 1 (s i)) (mem_univ k), update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]

/-- **Integration by parts in one coordinate of a standard vector.** -/
theorem std_parts (k : I) {f f' : (I → ℝ) → ℝ} (cf : Continuous f) (cf' : Continuous f') {A B : ℝ}
    (hA : ∀ g, |f g| ≤ A) (hB : ∀ g, |f' g| ≤ B) (hd : ∀ g, HasDerivAt (fun x => f (update g k x)) (f' g) (g k)) :
    Integrable (fun g => g k*f g) (std I) ∧ ∫ g, g k*f g ∂(std I) = ∫ g, f' g ∂(std I) := by
  have mp := resample k
  have i0 : Integrable (fun g : I → ℝ => g k) (std I) := ((memLp_id_gaussianReal 1).comp_measurePreserving
    (measurePreserving_eval (fun _ : I => gaussianReal 0 1) k)).integrable le_rfl
  have i1 : Integrable (fun g => g k*f g) (std I) := i0.mul_bdd cf.aestronglyMeasurable (.of_forall hA)
  have i2 : Integrable f' (std I) := .of_bound cf'.aestronglyMeasurable B (.of_forall hB)
  refine ⟨i1, sub_eq_zero.1 ?_⟩
  have i3 := mp.integrable_comp_of_integrable (i1.sub i2)
  rw [← integral_sub i1 i2, ← mp.map_eq, integral_map mp.measurable.aemeasurable
    (by rw [mp.map_eq]; exact (i1.sub i2).aestronglyMeasurable)]
  refine (integral_prod_symm _ i3).trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [i3.prod_left_ae] with g hg
  simp only [comp_def, Pi.sub_apply, update_self] at hg ⊢
  refine gauss_parts (h := fun x => f (update g k x)) (fun x => by simpa using hd (update g k x)) ?_ hg
  exact .of_bound (cf.comp (continuous_const.update k continuous_id)).aestronglyMeasurable A (.of_forall fun x => hA _)

/-! ### Bounded continuous functions -/

/-- Continuous and bounded. -/
def Nice {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C

section nice
variable {X Y R : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedRing R]

lemma nice_const (y : Y) : Nice fun _ : X => y := ⟨continuous_const, ‖y‖, fun _ => le_rfl⟩

lemma Nice.add {f g : X → Y} (hf : Nice f) (hg : Nice g) : Nice fun x => f x+g x := by
  obtain ⟨⟨c, C, hC⟩, d, D, hD⟩ := hf, hg
  exact ⟨c.add d, C+D, fun x => norm_add_le_of_le (hC x) (hD x)⟩

lemma Nice.neg {f : X → Y} (hf : Nice f) : Nice fun x => -f x :=
  ⟨hf.1.neg, hf.2.imp fun _ h x => (norm_neg _).trans_le (h x)⟩

lemma Nice.mul {f g : X → R} (hf : Nice f) (hg : Nice g) : Nice fun x => f x*g x := by
  obtain ⟨⟨c, C, hC⟩, d, D, hD⟩ := hf, hg
  exact ⟨c.mul d, C*D, fun x => norm_mul_le_of_le (hC x) (hD x)⟩

lemma Nice.smul [NormedSpace ℝ Y] {f : X → ℝ} {g : X → Y} (hf : Nice f) (hg : Nice g) : Nice fun x => f x • g x := by
  obtain ⟨⟨c, C, hC⟩, d, D, hD⟩ := hf, hg
  exact ⟨c.smul d, C*D, fun x => (norm_smul_le _ _).trans
    (mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩

lemma Nice.comp {Z : Type*} [TopologicalSpace Z] {f : X → Y} (hf : Nice f) {g : Z → X} (hg : Continuous g) :
    Nice fun z => f (g z) := ⟨hf.1.comp hg, hf.2.imp fun _ h z => h (g z)⟩

lemma Nice.clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Y] [NormedSpace ℝ Z] {f : X → Y} (hf : Nice f)
    (L : Y →L[ℝ] Z) : Nice fun x => L (f x) := by
  obtain ⟨c, C, hC⟩ := hf
  exact ⟨L.continuous.comp c, ‖L‖*C, fun x => L.le_opNorm_of_le (hC x)⟩

lemma Nice.integrable [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Nice f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨c, C, hC⟩ := hf
  exact .of_bound c.aestronglyMeasurable C (.of_forall hC)

/-- A continuous function of a bounded function. -/
lemma Nice.post {Z : Type*} [NormedAddCommGroup Z] [ProperSpace Y] {f : X → Y} (hf : Nice f) {H : Y → Z}
    (hH : Continuous H) : Nice fun x => H (f x) := by
  obtain ⟨c, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0:Y) C).exists_bound_of_continuousOn hH.continuousOn
  exact ⟨hH.comp c, D, fun x => hD _ (by simpa using hC x)⟩

end nice

/-! ### Fields with bounded derivative -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A bounded function V of a matrix with bounded derivative dV, both continuous. -/
structure Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Matrix n n ℂ → E)
    (dV : Matrix n n ℂ → Matrix n n ℂ → E) : Prop where
  nice : Nice V
  slope : ∀ X, Nice fun Q => dV Q X
  deriv : ∀ Q X, HasDerivAt (fun s : ℝ => V (Q+s • X)) (dV Q X) 0

namespace Smooth
variable {E F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing R] [NormedAlgebra ℝ R] {V W : Matrix n n ℂ → E} {dV dW : Matrix n n ℂ → Matrix n n ℂ → E}

lemma congr (hV : Smooth V dV) (e : ∀ Q, V Q = W Q) (e' : ∀ Q X, dV Q X = dW Q X) : Smooth W dW :=
  funext e ▸ funext₂ e' ▸ hV

lemma add (hV : Smooth V dV) (hW : Smooth W dW) : Smooth (fun Q => V Q+W Q) fun Q X => dV Q X+dW Q X :=
  ⟨hV.nice.add hW.nice, fun X => (hV.slope X).add (hW.slope X), fun Q X => (hV.deriv Q X).fun_add (hW.deriv Q X)⟩

lemma clm (hV : Smooth V dV) (L : E →L[ℝ] F) : Smooth (fun Q => L (V Q)) fun Q X => L (dV Q X) :=
  ⟨hV.nice.clm L, fun X => (hV.slope X).clm L, fun Q X => L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hV.deriv Q X)⟩

lemma smul {f : Matrix n n ℂ → ℝ} {df : Matrix n n ℂ → Matrix n n ℂ → ℝ} (hf : Smooth f df) (hV : Smooth V dV) :
    Smooth (fun Q => f Q • V Q) fun Q X => f Q • dV Q X+df Q X • V Q :=
  ⟨hf.nice.smul hV.nice, fun X => (hf.nice.smul (hV.slope X)).add ((hf.slope X).smul hV.nice),
    fun Q X => by simpa using (hf.deriv Q X).fun_smul (hV.deriv Q X)⟩

lemma mul {V W : Matrix n n ℂ → R} {dV dW : Matrix n n ℂ → Matrix n n ℂ → R} (hV : Smooth V dV) (hW : Smooth W dW) :
    Smooth (fun Q => V Q*W Q) fun Q X => dV Q X*W Q+V Q*dW Q X :=
  ⟨hV.nice.mul hW.nice, fun X => ((hV.slope X).mul hW.nice).add (hV.nice.mul (hW.slope X)),
    fun Q X => by simpa using (hV.deriv Q X).fun_mul (hW.deriv Q X)⟩

lemma post {f : Matrix n n ℂ → ℝ} {df : Matrix n n ℂ → Matrix n n ℂ → ℝ} (hf : Smooth f df) {H H' : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (H' x) x) (cH' : Continuous H') : Smooth (fun Q => H (f Q)) fun Q X => H' (f Q)*df Q X :=
  ⟨hf.nice.post (continuous_iff_continuousAt.2 fun x => (hH x).continuousAt),
    fun X => (hf.nice.post cH').mul (hf.slope X),
    fun Q X => HasDerivAt.comp_of_eq (h₂ := H) (0:ℝ) (hH (f Q)) (hf.deriv Q X) (by simp)⟩

end Smooth

/-! ### The noise and its contractions -/

/-- The two symmetry classes. -/
def Kind (N : Noise) (ϑ : ℝ) : Prop :=
  (ϑ = 0 ∧ ∑ a, N.e a^2 = 0) ∨ (ϑ = 1 ∧ ∑ a, N.e a^2 = 1 ∧ ∀ a, conj (N.e a) = N.e a)

lemma kind_complex : Kind complexNoise 0 := by
  refine .inl ⟨rfl, ?_⟩
  change ∑ a : Fin 2, _ = _
  simp only [complexNoise, Fin.sum_univ_two, cons_val_zero, cons_val_one]
  linear_combination (((√2)⁻¹ : ℝ) : ℂ)^2*Complex.I_mul_I

lemma kind_real : Kind realNoise 1 := by
  refine .inr ⟨rfl, ?_, fun a => by simp [realNoise]⟩
  change ∑ a : Fin 1, _ = _
  simp [realNoise]

/-- Entries are real when the noise is real. -/
def Fits (ϑ : ℝ) (P : Matrix n n ℂ) : Prop := ϑ = 1 → Pᴴ = Pᵀ

variable {N : Noise} {ϑ : ℝ}

/-- The unit directions of the noise. -/
def unitDir (N : Noise) (p : n × n × Fin N.c) : Matrix n n ℂ := single p.1 p.2.1 (N.e p.2.2)

/-- The noise matrix in the unit directions. -/
lemma mat_sum (g : n × n × Fin N.c → ℝ) : N.mat g = ∑ p, g p • unitDir N p := by
  ext i j
  simp [Noise.mat, unitDir, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and]

/-- The divergence of a field with derivative T. -/
def dive (N : Noise) (T : Matrix n n ℂ → Matrix n n ℂ) : ℝ := ∑ p, ((unitDir N p)ᴴ*T (unitDir N p)).trace.re

lemma dive_eq (T : Matrix n n ℂ → Matrix n n ℂ) :
    dive N T = ∑ p : n × n × Fin N.c, (conj (N.e p.2.2)*T (unitDir N p) p.1 p.2.1).re := by
  simp [dive, unitDir, conjTranspose_single, trace_single_mul]

lemma dive_add (T T' : Matrix n n ℂ → Matrix n n ℂ) : dive N (fun X => T X+T' X) = dive N T+dive N T' := by
  simp [dive, mul_add, sum_add_distrib]

lemma dive_smul (c : ℝ) (T : Matrix n n ℂ → Matrix n n ℂ) : dive N (fun X => c • T X) = c*dive N T := by
  simp [dive, mul_sum]

lemma dive_neg (T : Matrix n n ℂ → Matrix n n ℂ) : dive N (fun X => -T X) = -dive N T := by
  simp [dive]

lemma unit_sum (N : Noise) : ∑ a, conj (N.e a)*N.e a = 1 := by
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast N.unit

/-- The divergence of X ↦ PXR. -/
lemma dive_mid (P R : Matrix n n ℂ) : dive N (fun X => P*X*R) = (P.trace*R.trace).re := by
  have entry (p : n × n × Fin N.c) : conj (N.e p.2.2)*(P*unitDir N p*R) p.1 p.2.1
      = (conj (N.e p.2.2)*N.e p.2.2)*(P p.1 p.1*R p.2.1 p.2.1) := by
    simp only [unitDir, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_zero, ite_and, sum_ite_eq, mem_univ,
      ite_true, ite_mul, zero_mul]
    ring
  rw [dive_eq, ← Complex.re_sum, sum_congr rfl fun p _ => entry p]
  simp only [Fintype.sum_prod_type, ← sum_mul, unit_sum, one_mul, trace, Matrix.diag, sum_mul_sum]

/-- The contraction of two unit directions without conjugation. -/
lemma twist (h : Kind N ϑ) (P : Matrix n n ℂ) {R : Matrix n n ℂ} (hR : Fits ϑ R) :
    (∑ p : n × n × Fin N.c, conj (N.e p.2.2^2)*(P p.1 p.2.1*R p.1 p.2.1)).re = ϑ*(P*Rᴴ).trace.re := by
  have square : ∑ a, conj (N.e a^2) = (ϑ:ℂ) := by
    rw [← map_sum]; rcases h with ⟨rfl, h⟩ | ⟨rfl, h, -⟩ <;> simp [h]
  have swap : (ϑ:ℂ)*(P*Rᵀ).trace = ϑ*(P*Rᴴ).trace := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp
    · rw [hR rfl]
  rw [← Complex.re_ofReal_mul, ← swap]
  simp only [Fintype.sum_prod_type, ← sum_mul, square, trace, Matrix.diag, Matrix.mul_apply, transpose_apply, mul_sum]

/-- The divergence of X ↦ PX*R. -/
lemma dive_star (h : Kind N ϑ) (P : Matrix n n ℂ) {R : Matrix n n ℂ} (hR : Fits ϑ R) :
    dive N (fun X => P*Xᴴ*R) = ϑ*(P*Rᴴ).trace.re := by
  rw [← twist h P hR, dive_eq, ← Complex.re_sum]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  simp only [unitDir, conjTranspose_single, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_zero, ite_and,
    sum_ite_eq, mem_univ, ite_true, ite_mul, zero_mul, map_pow]
  change _*(_*conj (N.e p.2.2)*_) = _
  ring

/-- The divergence of X ↦ Re Tr(X*W) V. -/
lemma dive_rank (h : Kind N ϑ) (V : Matrix n n ℂ) {W : Matrix n n ℂ} (hW : Fits ϑ W) :
    dive N (fun X => (Xᴴ*W).trace.re • V) = (1+ϑ)/2*(V*Wᴴ).trace.re := by
  have entry (p : n × n × Fin N.c) : (conj (N.e p.2.2)*(((unitDir N p)ᴴ*W).trace.re • V) p.1 p.2.1).re
      = (((conj (N.e p.2.2)*N.e p.2.2)*(V p.1 p.2.1*conj (W p.1 p.2.1))).re
        +(conj (N.e p.2.2^2)*(V p.1 p.2.1*W p.1 p.2.1)).re)/2 := by
    simp [unitDir, conjTranspose_single, trace_single_mul, pow_two]; ring
  have same : ∑ p : n × n × Fin N.c, conj (N.e p.2.2)*N.e p.2.2*(V p.1 p.2.1*conj (W p.1 p.2.1)) = (V*Wᴴ).trace := by
    simp only [Fintype.sum_prod_type, ← sum_mul, unit_sum, one_mul]; rfl
  rw [dive_eq, sum_congr rfl fun p _ => entry p, ← sum_div, sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, same,
    twist h V hW]
  ring

/-- **Integration by parts for a matrix field.** -/
theorem field_parts (N : Noise) (M : Matrix n n ℂ) (s : ℝ) {V : Matrix n n ℂ → Matrix n n ℂ}
    {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ} (h : Smooth V dV) :
    ∫ g, (((N.mat g)ᴴ*V (M+s • N.mat g)).trace.re-s*dive N (dV (M+s • N.mat g))) ∂(std (n × n × Fin N.c)) = 0 := by
  have cm : Continuous fun g : n × n × Fin N.c → ℝ => M+s • N.mat g := by
    simp only [mat_sum]; fun_prop
  let entry (p) : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ (Matrix.traceLinearMap n ℝ ℂ) ∘ₗ LinearMap.mulLeft ℝ (unitDir N p)ᴴ)
  have move (g : n × n × Fin N.c → ℝ) (p x) :
      M+s • N.mat (update g p x) = (M+s • N.mat g)+(s*(x-g p)) • unitDir N p := by
    have term (q) : update g p x q • unitDir N q = g q • unitDir N q+if q = p then (x-g p) • unitDir N p else 0 := by
      by_cases e : q = p
      · subst e; simp [← add_smul]
      · simp [e]
    simp only [mat_sum, term, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    module
  have one (p) := (h.nice.comp cm).clm (entry p)
  have two (p) := (nice_const s).mul (((h.slope (unitDir N p)).comp cm).clm (entry p))
  have parts (p) := std_parts p (one p).1 (two p).1 (one p).2.choose_spec (two p).2.choose_spec fun g => by
    have a : HasDerivAt (fun x : ℝ => s*(x-g p)) s (g p) := by
      simpa using ((hasDerivAt_id (g p)).sub_const (g p)).const_mul s
    have b := HasDerivAt.scomp_of_eq (g p) (h.deriv (M+s • N.mat g) (unitDir N p)) a (by simp)
    simp only [move]
    exact ((entry p).hasFDerivAt.comp_hasDerivAt (g p) b).congr_deriv ((entry p).map_smul s _)
  have expand (g : n × n × Fin N.c → ℝ) : ((N.mat g)ᴴ*V (M+s • N.mat g)).trace.re-s*dive N (dV (M+s • N.mat g))
      = ∑ p, (g p*entry p (V (M+s • N.mat g))-s*entry p (dV (M+s • N.mat g) (unitDir N p))) := by
    rw [sum_sub_distrib, ← mul_sum]
    congr 1
    nth_rw 1 [mat_sum]
    simp [conjTranspose_sum, Finset.sum_mul, trace_sum, entry]
  simp only [expand]
  refine (integral_finsetSum _ fun p _ => (parts p).1.sub ((two p).integrable _)).trans (sum_eq_zero ?_)
  exact fun p _ => (integral_sub (parts p).1 ((two p).integrable _)).trans (sub_eq_zero.2 (parts p).2)

end SparseEdge.MicroLaw.Process
