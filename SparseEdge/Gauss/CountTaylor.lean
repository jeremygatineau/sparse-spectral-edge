module

public import Mathlib.Tactic
public import SparseEdge.Gauss.Series
public import SparseEdge.Resolvent.Frobenius
public import SparseEdge.Tools.Size
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # Second-order expansion of the regularized count in the matrix

By the resolvent identity `res_add` the count changes by the traces of the words RHR', RHRHR' and RHRHRHR', where H is
the Hermitization of the perturbation X and R' the resolvent at Q+X (`reg_first`, `reg_second`, `reg_third`). The terms
`d₁` and `d₂` of first and second order are linear and bilinear in X. `reg_bounds` collects the estimates, whose
constant depends on the size of the matrix, and `reg_smooth` says that the count is smooth. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {η : ℝ}

/-- The first derivative of the count. -/
def d₁ (η : ℝ) (Q X : Matrix n n ℂ) : ℝ := -(η/2)*((res η Q*herm X*res η Q).trace).im

/-- Half of the second derivative of the count. -/
def d₂ (η : ℝ) (Q X Y : Matrix n n ℂ) : ℝ := η/2*((res η Q*herm X*res η Q*herm Y*res η Q).trace).im

section expansion
variable (he : 0 < η) (Q X : Matrix n n ℂ)
include he

/-- The increment of the count. -/
lemma reg_first : reg η (Q+X)-reg η Q = -(η/2)*((res η Q*herm X*res η (Q+X)).trace).im := by
  have t := congrArg (fun M => (Matrix.trace M).im) (res_add he Q X)
  simp only [trace_sub, Complex.sub_im] at t
  rw [reg, reg, t]; ring

/-- One more step of the resolvent identity in a word which begins with A. -/
lemma word_step (A : Matrix (n ⊕ n) (n ⊕ n) ℂ) : ((A*res η (Q+X)).trace).im
    = ((A*res η Q).trace).im-((A*res η Q*herm X*res η (Q+X)).trace).im := by
  conv_lhs => rw [res_add he Q X]
  rw [mul_sub, trace_sub, Complex.sub_im]; simp only [mul_assoc]

/-- The increment of the count without its linear term. -/
lemma reg_second : reg η (Q+X)-reg η Q-d₁ η Q X
    = η/2*((res η Q*herm X*res η Q*herm X*res η (Q+X)).trace).im := by
  rw [reg_first he, word_step he, d₁]; ring

lemma reg_third : reg η (Q+X)-reg η Q-d₁ η Q X-d₂ η Q X X
    = -(η/2)*((res η Q*herm X*res η Q*herm X*res η Q*herm X*res η (Q+X)).trace).im := by
  rw [reg_second he, word_step he, d₂]; ring

end expansion

section linear

/-- The first derivative as a linear map. -/
def d₁L (η : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun := d₁ η Q
  map_add' X Y := by simp [d₁, herm_add, mul_add, add_mul]
  map_smul' t X := by simp [d₁, herm_smul, Matrix.trace_smul]; ring

/-- The second derivative as a bilinear map. -/
def d₂L (η : ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (d₂ η Q)
    (fun X X' Y => by simp [d₂, herm_add, mul_add, add_mul])
    (fun t X Y => by simp [d₂, herm_smul, Matrix.trace_smul]; ring)
    (fun X Y Y' => by simp [d₂, herm_add, mul_add, add_mul])
    (fun t X Y => by simp [d₂, herm_smul, Matrix.trace_smul]; ring)

end linear

/-- All bounds which are allowed to depend on the size of the matrix. -/
lemma reg_bounds (he : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X : Matrix n n ℂ,
    |d₁ η Q X| ≤ C*‖X‖ ∧ |d₂ η Q X X| ≤ C*‖X‖^2 ∧ |reg η (Q+X)-reg η Q| ≤ C*‖X‖ ∧
    |reg η (Q+X)-reg η Q-d₁ η Q X| ≤ C*‖X‖^2 ∧
    |reg η (Q+X)-reg η Q-d₁ η Q X-d₂ η Q X X| ≤ C*‖X‖^3 := by
  obtain ⟨p, p0, tr⟩ : ∃ p : ℝ, 0 ≤ p ∧ ∀ (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) (B : ℝ), ‖M‖ ≤ B →
      |M.trace.im| ≤ p*B := ⟨Fintype.card (n ⊕ n), Nat.cast_nonneg _, fun M B h => (trace_le_norm M).trans (by gcongr)⟩
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ Q : Matrix n n ℂ, ‖res η Q‖ ≤ r := ⟨_, by positivity, res_norm he⟩
  refine ⟨η/2*(p*(2*r^2+4*r^3+8*r^4)), by positivity, fun Q X => ?_⟩
  have x0 := norm_nonneg X
  have a := hr Q; have b := hr (Q+X); have h := herm_norm X
  have w : ∀ S : Matrix (n ⊕ n) (n ⊕ n) ℂ, ‖S‖ ≤ r → |((res η Q*herm X*S).trace).im| ≤ p*(r*(2*‖X‖)*r) ∧
      |((res η Q*herm X*res η Q*herm X*S).trace).im| ≤ p*(r*(2*‖X‖)*r*(2*‖X‖)*r) ∧
      |((res η Q*herm X*res η Q*herm X*res η Q*herm X*S).trace).im| ≤ p*(r*(2*‖X‖)*r*(2*‖X‖)*r*(2*‖X‖)*r) :=
    fun S hS => ⟨tr _ _ (by size; exact le_rfl), tr _ _ (by size; exact le_rfl), tr _ _ (by size; exact le_rfl)⟩
  obtain ⟨u1, u2, -⟩ := w _ a
  obtain ⟨v1, v2, v3⟩ := w _ b
  rw [reg_third he, reg_second he, reg_first he, d₁, d₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> size <;> termwise

/-- The count is smooth in the matrix. -/
lemma reg_smooth (he : 0 < η) : ContDiff ℝ ∞ (reg η : Matrix n n ℂ → ℝ) := contDiff_iff_contDiffAt.2 fun Q => by
  have h : ContDiff ℝ ∞ (herm : Matrix n n ℂ → _) := (hermL (n := n)).toContinuousLinearMap.contDiff
  exact (smooth_inverse η (h.contDiffAt.sub contDiffAt_const) (contDiffAt_const (c := (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)))
    ((Matrix.isUnit_iff_isUnit_det _).2 (shift_unit (herm_isHermitian Q) he))).congr_of_eventuallyEq
    (Eventually.of_forall fun Q => by simp [reg, res, G, shift])

/-- A second-order expansion identifies the derivative. -/
lemma fderiv_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {C : ℝ} {Q : E}
    {l : E →ₗ[ℝ] ℝ} {q : E → ℝ} (C0 : 0 ≤ C) (h1 : ∀ X, |l X| ≤ C*‖X‖)
    (h2 : ∀ X, |q X| ≤ C*‖X‖^2) (h3 : ∀ X, |f (Q+X)-f Q-l X-q X| ≤ C*‖X‖^3) :
    (∀ X, fderiv ℝ f Q X = l X) ∧ ‖fderiv ℝ f Q‖ ≤ C := by
  let L : E →L[ℝ] ℝ := l.mkContinuous C h1
  have h : HasFDerivAt f L Q := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_
    have o : (fun X : E => ‖X‖^2) =o[𝓝 0] fun X => X := Asymptotics.isLittleO_norm_pow_id one_lt_two
    refine (Asymptotics.IsBigO.of_bound (2*C) ?_).trans_isLittleO o
    filter_upwards [Metric.ball_mem_nhds (0:E) one_pos] with X hX
    have x1 : ‖X‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hX).le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    change |f (Q+X)-f Q-l X| ≤ _
    have t := abs_add_le (f (Q+X)-f Q-l X-q X) (q X)
    rw [sub_add_cancel] at t
    have p : C*‖X‖^3 ≤ C*‖X‖^2 := by
      have := pow_le_pow_of_le_one (norm_nonneg X) x1 (by norm_num : 2 ≤ 3)
      gcongr
    linarith [h2 X, h3 X]
  rw [h.fderiv]
  exact ⟨fun X => rfl, l.mkContinuous_norm_le C0 h1⟩

end SparseEdge.MicroLaw
