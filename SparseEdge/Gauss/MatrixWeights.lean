module

public import SparseEdge.Gauss.Weights
public import SparseEdge.Matrix.Model
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The list of a matrix

For a square matrix Q with singular values s_j, a scale a and a time T, the entrance law concerns
the weights b_j = (Ta/s_j)² (`inverseList`). What can be computed are the resolvent traces V_k = ∑
(Ta)²/(s_j²+k(Ta)²) - T (`matrixTest`), which are defined for singular matrices too. The second
difference V₁-2V₂+V₃ (`matrixBend`) is a sum of nonnegative terms. A weight of size θ ≤ 1
contributes at least θ³/12, a zero singular value contributes 1/3. So a small second difference
controls everything: `list_of_bend` shows that then all weights are small, their sum is T+V₁+c and
the sum of their squares is c, up to the defect V₂-V₁+c and a multiple of the second difference. -/
open Matrix
noncomputable section
namespace SparseEdge.MicroLaw
open SingularValues

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a T : ℝ}

/-- The weights (Ta/s_j)². A zero singular value gives the weight zero, since x/0 = 0 in Lean. -/
def inverseList (a T : ℝ) (j : Fin n) := (T*a)^2/singularValues Q j^2

/-- The normalized resolvent trace at the width √k T a. -/
def matrixHeight (a T k : ℝ) := a*∑ j, (√k*T*a)/(singularValues Q j^2+(√k*T*a)^2)

/-- The centered resolvent trace V_k. -/
def matrixTest (a T k : ℝ) := T*(matrixHeight Q a T k/√k-1)

/-- The second difference V₁-2V₂+V₃. -/
def matrixBend (a T : ℝ) : ℝ := matrixTest Q a T 1-2*matrixTest Q a T 2+matrixTest Q a T 3

/-- A trace test is the sum of the regularized inverse squares, minus T. -/
lemma matrixTest_eq (a T : ℝ) {k : ℝ} (hk : 0 < k) :
    matrixTest Q a T k = ∑ j, (T*a)^2/(singularValues Q j^2+k*(T*a)^2)-T := by
  have e : (√k*T*a)^2 = k*(T*a)^2 := by rw [mul_assoc, mul_pow, Real.sq_sqrt hk.le]
  rw [matrixTest, matrixHeight, mul_sub, mul_one, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  field_simp

/-- The contribution of the singular value √y to the second difference, with x = (Ta)². -/
def bendAt (x y : ℝ) : ℝ := 2*x^3/((y+x)*(y+2*x)*(y+3*x))

lemma bendAt_div (x : ℝ) {y : ℝ} (hy : 0 < y) :
    bendAt x y = 2*(x/y)^3/((1+x/y)*(1+2*(x/y))*(1+3*(x/y))) := by unfold bendAt; field_simp

lemma bendAt_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ bendAt x y := by unfold bendAt; positivity

variable (ha : 0 < a) (hT : 0 < T)
include ha hT

/-- The second difference is a sum of nonnegative contributions. -/
lemma matrixBend_sum : matrixBend Q a T = ∑ j, bendAt ((T*a)^2) (singularValues Q j^2) := by
  have hx : 0 < (T*a)^2 := by positivity
  have e (j) : bendAt ((T*a)^2) (singularValues Q j^2) = (T*a)^2/(singularValues Q j^2+1*(T*a)^2)
      -2*((T*a)^2/(singularValues Q j^2+2*(T*a)^2))+(T*a)^2/(singularValues Q j^2+3*(T*a)^2) := by
    unfold bendAt; field_simp; ring
  simp only [matrixBend, matrixTest_eq Q a T one_pos, matrixTest_eq Q a T two_pos,
    matrixTest_eq Q a T three_pos, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma matrixBend_nonneg : 0 ≤ matrixBend Q a T := by
  rw [matrixBend_sum Q ha hT]
  exact Finset.sum_nonneg fun i _ => bendAt_nonneg (by positivity) (sq_nonneg _)

lemma bendAt_le (j : Fin n) : bendAt ((T*a)^2) (singularValues Q j^2) ≤ matrixBend Q a T := by
  rw [matrixBend_sum Q ha hT]
  exact Finset.single_le_sum (f := fun j => bendAt ((T*a)^2) (singularValues Q j^2))
    (fun i _ => bendAt_nonneg (by positivity) (sq_nonneg _)) (Finset.mem_univ j)

/-- A vanishing singular value contributes at least 1/12. -/
lemma matrixBend_zero {j : Fin n} (h : inverseList Q a T j = 0) : 1/12 ≤ matrixBend Q a T := by
  have hx : 0 < (T*a)^2 := by positivity
  have z : singularValues Q j^2 = 0 := (div_eq_zero_iff.1 h).resolve_left hx.ne'
  refine le_trans ?_ (bendAt_le Q ha hT j)
  rw [z, bendAt, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [pow_pos hx 3]

/-- Small second differences: the weights are positive, and all errors in V_k = excess - k·square are at most a multiple
of the second difference. -/
theorem list_sums (h : 12*matrixBend Q a T < 1) :
    (∀ j, 0 < inverseList Q a T j) ∧ ∑ j, inverseList Q a T j^3 ≤ 12*matrixBend Q a T ∧
      |excess (inverseList Q a T) T-(2*matrixTest Q a T 1-matrixTest Q a T 2)| ≤ 48*matrixBend Q a T ∧
      |square (inverseList Q a T)-(matrixTest Q a T 1-matrixTest Q a T 2)| ≤ 48*matrixBend Q a T := by
  set b := inverseList Q a T with hb
  have b0 (j) : 0 < b j := (show 0 ≤ b j by rw [hb, inverseList]; positivity).lt_of_ne fun z => by
    linarith [matrixBend_zero Q ha hT z.symm]
  have s0 (j) : 0 < singularValues Q j^2 := (sq_nonneg _).lt_of_ne fun z => by
    have := b0 j; rw [hb, inverseList, ← z, div_zero] at this; exact this.false
  have e (j) : bendAt ((T*a)^2) (singularValues Q j^2) = 2*b j^3/((1+b j)*(1+2*b j)*(1+3*b j)) :=
    bendAt_div _ (s0 j)
  have b1 (j) : b j < 1 := by
    have q := (e j).symm.le.trans (bendAt_le Q ha hT j)
    have := b0 j
    by_contra! k
    rw [div_le_iff₀ (by positivity)] at q
    have : (1+b j)*(1+2*b j)*(1+3*b j) ≤ (2*b j)*(3*b j)*(4*b j) := by gcongr <;> linarith
    nlinarith [pow_pos (b0 j) 3, matrixBend_nonneg Q ha hT]
  have cube : ∑ j, b j^3 ≤ 12*matrixBend Q a T := by
    rw [matrixBend_sum Q ha hT, Finset.mul_sum]
    gcongr with j
    rw [e, ← mul_div_assoc, le_div_iff₀ (by have := b0 j; positivity)]
    have : (1+b j)*(1+2*b j)*(1+3*b j) ≤ 2*3*4 := by have := b0 j; have := b1 j; gcongr <;> linarith
    nlinarith [pow_pos (b0 j) 3]
  have t {k : ℝ} (hk : 0 < k) : trace b T k = matrixTest Q a T k := by
    rw [matrixTest_eq Q a T hk, trace]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb, inverseList]
    have hy := s0 j
    generalize singularValues Q j^2 = y at hy
    field_simp
  have v {k : ℝ} (hk : 0 < k) : 0 ≤ matrixTest Q a T k-excess b T+k*square b ∧
      matrixTest Q a T k-excess b T+k*square b ≤ k^2*(12*matrixBend Q a T) := by
    rw [← t hk, trace_expand (fun j => (b0 j).le) hk.le]
    refine ⟨Finset.sum_nonneg fun j _ => by have := b0 j; positivity,
      le_trans ?_ (mul_le_mul_of_nonneg_left cube (sq_nonneg k))⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := b0 j
    calc _ ≤ k^2*b j*b j^2 := by gcongr; exact div_le_self this.le (by linarith [mul_pos hk this])
      _ = _ := by ring
  have v1 := v one_pos
  have v2 := v two_pos
  refine ⟨b0, cube, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- **The list from its traces.** -/
theorem list_of_bend (c : ℝ) {θ : ℝ} (θ1 : θ ≤ 1) (h : 12*matrixBend Q a T < θ^3) (θ0 : 0 ≤ θ) :
    let r := |matrixTest Q a T 2-matrixTest Q a T 1+c|+48*matrixBend Q a T
    (∀ j, 0 < inverseList Q a T j ∧ inverseList Q a T j < θ) ∧
      |excess (inverseList Q a T) T-(matrixTest Q a T 1+c)| ≤ r ∧ |square (inverseList Q a T)-c| ≤ r := by
  intro r
  obtain ⟨b0, cube, e1, e2⟩ := list_sums Q ha hT (h.trans_le (pow_le_one₀ θ0 θ1))
  refine ⟨fun j => ⟨b0 j, ?_⟩, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 3 θ0 (((Finset.single_le_sum (f := fun j => inverseList Q a T j^3) (fun i _ => by
      have := b0 i; positivity) (Finset.mem_univ j)).trans cube).trans_lt h)
  all_goals
    have := matrixBend_nonneg Q ha hT
    have := abs_le.1 (le_refl |matrixTest Q a T 2-matrixTest Q a T 1+c|)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> simp only [r] <;> linarith

end SparseEdge.MicroLaw
