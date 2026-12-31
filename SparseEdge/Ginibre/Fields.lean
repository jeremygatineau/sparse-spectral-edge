module

public import SparseEdge.Process.Loop
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # Integration by parts at a complex shift

Let Q = ζ + √u N with a complex number ζ and an m×m matrix N of independent standard Gaussian entries, real (ϑ = 1) or
circular (ϑ = 0), and let K = (Q*Q+1)⁻¹, K' = (QQ*+1)⁻¹, A = QK and y = Tr K. For a bounded field V with bounded
derivative

    E [Re Tr Q*V - Re(ζ̄ Tr V) - u div V] = 0                                                      (`field_identity`).

For real noise and nonreal ζ the transpose of Q is not its adjoint. So the divergences of `Process/Parts` are stated
here with transposes (`dive_flip`, `dive_pair`). Words with two factors have Frobenius norms at most √y, which bounds
the traces in the divergences (`norm_AA`, `norm_KK`, `norm_AK`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise} {ϑ : ℝ}

/-- The coordinates of the noise matrix. -/
abbrev Coord (N : Noise) (n : Type*) : Type _ := n × n × Fin N.c

/-- The matrix Q = ζ + √u N. -/
def shifted (N : Noise) (ζ : ℂ) (u : ℝ) (g : Coord N n → ℝ) : Matrix n n ℂ := ζ • (1 : Matrix n n ℂ)+√u • N.mat g

lemma shifted_continuous (N : Noise) (ζ : ℂ) (u : ℝ) : Continuous (shifted N ζ u : (Coord N n → ℝ) → Matrix n n ℂ) := by
  unfold shifted; simp only [mat_sum]; fun_prop

/-- Bounded continuous functions of Q are integrable. -/
lemma nice_integrable {f : Matrix n n ℂ → ℝ} (h : Nice f) (N : Noise) (ζ : ℂ) (u : ℝ) :
    Integrable (fun g => f (shifted N ζ u g)) (std (Coord N n)) := (h.comp (shifted_continuous N ζ u)).integrable _

/-- The mean of a function of Q = ζ + √u N. -/
def expect (N : Noise) (ζ : ℂ) (u : ℝ) (f : Matrix n n ℂ → ℝ) : ℝ := ∫ g, f (shifted N ζ u g) ∂(std (Coord N n))

/-- The general identity for one field. -/
lemma field_identity (N : Noise) (ζ : ℂ) {u : ℝ} (hu : 0 ≤ u) {V : Matrix n n ℂ → Matrix n n ℂ}
    {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ} (h : Smooth V dV) :
    ∫ g, (((shifted N ζ u g)ᴴ*V (shifted N ζ u g)).trace.re-(conj ζ*(V (shifted N ζ u g)).trace).re
      -u*dive N (dV (shifted N ζ u g))) ∂(std (Coord N n)) = 0 := by
  have parts := field_parts N (ζ • (1 : Matrix n n ℂ)) √u h
  rw [← mul_zero √u, ← parts, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have left (P : Matrix n n ℂ) : √u*((N.mat g)ᴴ*P).trace.re = ((shifted N ζ u g)ᴴ*P).trace.re-(conj ζ*P.trace).re := by
    simp [shifted, conjTranspose_smul, add_mul]
  change _ = √u*(((N.mat g)ᴴ*V (shifted N ζ u g)).trace.re-√u*dive N (dV (shifted N ζ u g)))
  rw [mul_sub, left, ← mul_assoc, Real.mul_self_sqrt hu]

lemma nice_re {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ} (hf : Nice f) : Nice fun x => (f x).trace.re :=
  hf.clm (LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ Matrix.traceLinearMap n ℝ ℂ))

lemma nice_sum {X J : Type*} [TopologicalSpace X] (s : Finset J) {f : J → X → ℝ} (hf : ∀ j, Nice (f j)) :
    Nice fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nice_const (0:ℝ)
  | insert a s ha ih => simpa only [sum_insert ha] using (hf a).add ih

/-- A Gaussian matrix times a bounded field is integrable. -/
lemma noise_integrable (N : Noise) {V : (Coord N n → ℝ) → Matrix n n ℂ} (hV : Nice V) :
    Integrable (fun g => ((N.mat g)ᴴ*V g).trace.re) (std (Coord N n)) := by
  have e (g : Coord N n → ℝ) : ((N.mat g)ᴴ*V g).trace.re = ∑ p, g p*((unitDir N p)ᴴ*V g).trace.re := by
    nth_rw 1 [mat_sum]
    simp [conjTranspose_sum, Finset.sum_mul, trace_sum]
  simp only [e]
  refine integrable_finsetSum _ fun p _ => ?_
  have i0 : Integrable (fun g : Coord N n → ℝ => g p) (std _) :=
    ((memLp_id_gaussianReal 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : Coord N n => gaussianReal 0 1) p)).integrable le_rfl
  obtain ⟨c, C, hC⟩ := nice_re ((nice_const (unitDir N p)ᴴ).mul hV)
  exact i0.mul_bdd c.aestronglyMeasurable (.of_forall hC)

/-- The integrand of `field_identity` is integrable. -/
lemma field_integrable (N : Noise) (ζ : ℂ) (u : ℝ) {V : Matrix n n ℂ → Matrix n n ℂ}
    {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ} (h : Smooth V dV) :
    Integrable (fun g => ((shifted N ζ u g)ᴴ*V (shifted N ζ u g)).trace.re-(conj ζ*(V (shifted N ζ u g)).trace).re
      -u*dive N (dV (shifted N ζ u g))) (std (Coord N n)) := by
  have left (g : Coord N n → ℝ) :
      ((shifted N ζ u g)ᴴ*V (shifted N ζ u g)).trace.re-(conj ζ*(V (shifted N ζ u g)).trace).re
      = √u*((N.mat g)ᴴ*V (shifted N ζ u g)).trace.re := by simp [shifted, conjTranspose_smul, add_mul]
  have d : Nice fun Q => dive N (dV Q) :=
    nice_sum _ fun p => nice_re ((nice_const (unitDir N p)ᴴ).mul (h.slope (unitDir N p)))
  simp only [left]
  exact ((noise_integrable N (h.nice.comp (shifted_continuous N ζ u))).const_mul _).sub
    ((nice_integrable d N ζ u).const_mul _)

/-- Integration by parts as an inequality: a pointwise upper bound for the integrand has a nonnegative mean. -/
theorem field_bound (N : Noise) (ζ : ℂ) {u : ℝ} (hu : 0 ≤ u) {V : Matrix n n ℂ → Matrix n n ℂ}
    {dV : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ} (h : Smooth V dV) {G : Matrix n n ℂ → ℝ} (hG : Nice G)
    (le : ∀ Q, (Qᴴ*V Q).trace.re-(conj ζ*(V Q).trace).re-u*dive N (dV Q) ≤ G Q) :
    0 ≤ expect N ζ u G :=
  (field_identity N ζ hu h).symm.trans_le
    (integral_mono (field_integrable N ζ u h) (nice_integrable hG N ζ u) fun _ => le _)

/-! ### Divergences with transposes -/

lemma twist_flip (h : Kind N ϑ) (P R : Matrix n n ℂ) :
    (∑ p : n × n × Fin N.c, conj (N.e p.2.2^2)*(P p.1 p.2.1*R p.1 p.2.1)).re = ϑ*(P*Rᵀ).trace.re := by
  have square : ∑ a, conj (N.e a^2) = (ϑ:ℂ) := by
    rw [← map_sum]; rcases h with ⟨rfl, h⟩ | ⟨rfl, h, -⟩ <;> simp [h]
  rw [← Complex.re_ofReal_mul]
  simp only [Fintype.sum_prod_type, ← sum_mul, square, trace, Matrix.diag, Matrix.mul_apply, transpose_apply, mul_sum]

/-- The divergence of X ↦ PX*R. -/
lemma dive_flip (h : Kind N ϑ) (P R : Matrix n n ℂ) : dive N (fun X => P*Xᴴ*R) = ϑ*(P*Rᵀ).trace.re := by
  rw [← twist_flip h P R, dive_eq, ← Complex.re_sum]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  simp only [unitDir, conjTranspose_single, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_zero, ite_and,
    sum_ite_eq, mem_univ, ite_true, ite_mul, zero_mul, map_pow]
  change _*(_*conj (N.e p.2.2)*_) = _
  ring

/-- The divergence of X ↦ Re Tr(X*W) V. -/
lemma dive_pair (h : Kind N ϑ) (V W : Matrix n n ℂ) :
    dive N (fun X => (Xᴴ*W).trace.re • V) = ((V*Wᴴ).trace.re+ϑ*(V*Wᵀ).trace.re)/2 := by
  have entry (p : n × n × Fin N.c) : (conj (N.e p.2.2)*(((unitDir N p)ᴴ*W).trace.re • V) p.1 p.2.1).re
      = (((conj (N.e p.2.2)*N.e p.2.2)*(V p.1 p.2.1*conj (W p.1 p.2.1))).re
        +(conj (N.e p.2.2^2)*(V p.1 p.2.1*W p.1 p.2.1)).re)/2 := by
    simp [unitDir, conjTranspose_single, trace_single_mul, pow_two]; ring
  have same : ∑ p : n × n × Fin N.c, conj (N.e p.2.2)*N.e p.2.2*(V p.1 p.2.1*conj (W p.1 p.2.1)) = (V*Wᴴ).trace := by
    simp only [Fintype.sum_prod_type, ← sum_mul, unit_sum, one_mul]; rfl
  rw [dive_eq, sum_congr rfl fun p _ => entry p, ← sum_div, sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, same,
    twist_flip h V W]

lemma kind_mem (h : Kind N ϑ) : 0 ≤ ϑ ∧ ϑ ≤ 1 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

/-- The Cauchy–Schwarz inequality for a trace. -/
lemma trace_mul_le (X Y : Matrix n n ℂ) : ‖(X*Y).trace‖ ≤ ‖X‖*‖Y‖ := by
  have := pair_le X Yᵀ
  rw [Matrix.frobenius_norm_transpose] at this
  exact this

lemma trace_flip_le (X Y : Matrix n n ℂ) : ‖(X*Yᵀ).trace‖ ≤ ‖X‖*‖Y‖ := by
  simpa [Matrix.frobenius_norm_transpose] using trace_mul_le X Yᵀ

lemma trace_star_le (X Y : Matrix n n ℂ) : ‖(X*Yᴴ).trace‖ ≤ ‖X‖*‖Y‖ := by
  simpa [frobenius_norm_conjTranspose] using trace_mul_le X Yᴴ

/-- The divergence of a field of rank one is at most the product of the norms. -/
lemma dive_pair_le (h : Kind N ϑ) (V W : Matrix n n ℂ) : |dive N (fun X => (Xᴴ*W).trace.re • V)| ≤ ‖V‖*‖W‖ := by
  have a := (Complex.abs_re_le_norm _).trans (trace_star_le V W)
  have b := (Complex.abs_re_le_norm _).trans (trace_flip_le V W)
  rw [dive_pair h, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (kind_mem h).1]
  nlinarith [(kind_mem h).1, (kind_mem h).2, abs_nonneg (V*Wᵀ).trace.re]

/-! ### Norms -/

variable (Q : Matrix n n ℂ)

lemma trace_K' : (KK Qᴴ).trace = (kk Q 1 : ℂ) := by rw [trace_K_star one_pos, ← kk_trace, pow_one]
lemma trace_K : (KK Q).trace = (kk Q 1 : ℂ) := by rw [← kk_trace, pow_one]

lemma norm_split : ‖KK Q‖^2+‖AA Q‖^2 = kk Q 1 := by
  have cross := cross_trace Q 0 0
  rw [trace_mul_comm] at cross
  simp only [pow_zero, mul_one, zero_add] at cross
  rw [trace_frobenius, trace_frobenius, cross, KK_star, ← pow_two]
  change kk Q 2+_ = _; ring

lemma y_nonneg : 0 ≤ kk Q 1 := by rw [← norm_split]; positivity
lemma norm_KK : ‖KK Q‖^2 ≤ kk Q 1 := by linarith [norm_split Q, sq_nonneg ‖AA Q‖]
lemma norm_AA : ‖AA Q‖^2 ≤ kk Q 1 := by linarith [norm_split Q, sq_nonneg ‖KK Q‖]
lemma kk_star : kk Qᴴ 1 = kk Q 1 := by rw [kk, kk, pow_one, pow_one, trace_K_star one_pos]
lemma norm_KK' : ‖KK Qᴴ‖^2 ≤ kk Q 1 := by rw [← kk_star]; exact norm_KK Qᴴ

/-- The gradient AK of Tr K is not longer than A. -/
lemma norm_AK : ‖AA Q*KK Q‖^2 ≤ kk Q 1 := by
  have c := cross_trace Q 1 1
  rw [trace_mul_comm, pow_one] at c
  rw [trace_frobenius, c]
  have e (j) : kk Q j = ∑ i, ((isHermitian_conjTranspose_mul_self Q).eigenvalues i+1^2)⁻¹^j := by
    rw [kk, K_trace_pow one_pos, Complex.ofReal_re]
  simp only [e, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have := eigenvalues_conjTranspose_mul_self_nonneg Q i
  have r0 : 0 ≤ ((isHermitian_conjTranspose_mul_self Q).eigenvalues i+1^2)⁻¹ := by positivity
  have r1 : ((isHermitian_conjTranspose_mul_self Q).eigenvalues i+1^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (sub_le_self _ (pow_nonneg r0 _)).trans (pow_le_pow_of_le_one r0 r1 (by norm_num))

end SparseEdge.Ginibre
