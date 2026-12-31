module

public import SparseEdge.Pencil.Step

@[expose] public section


/-! # Bounds for the scalars and the words

A good scalar contains a test function of the counts. Where it is not zero, all counts are bounded, and so are the
Frobenius norms of the resolvents and the sums of the absolute values of their diagonals. A word of positive degree then
has a bounded Frobenius norm and a bounded trace. For degree one the trace is the sum of part of the diagonal. The
constants do not depend on the matrices or their size (`term_bound`, `flat_bound`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Norms of words -/

/-- The trace of a product. -/
lemma pair_trace (A B : Big n) : ‖(A*B).trace‖ ≤ ‖A‖*‖B‖ := by
  have := pair_le A Bᵀ
  rwa [frobenius_norm_transpose] at this

/-- A diagonal matrix with entries of size at most one is a contraction. -/
lemma diagonal_norm {d : n ⊕ n → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) (X : Big n) :
    ‖diagonal d*X‖ ≤ ‖X‖ ∧ ‖X*diagonal d‖ ≤ ‖X‖ := by
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2 <;> rw [frobenius_sq, frobenius_sq] <;>
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  · rw [diagonal_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hd i)
  · rw [mul_diagonal, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hd j)

/-- A word of projections is a diagonal matrix with entries of size at most one. -/
lemma ev_flat (A : ι → Big n) {w : Word ι} (h : deg w = 0) :
    ∃ d : n ⊕ n → ℂ, (∀ i, ‖d i‖ ≤ 1) ∧ ev A w = diagonal d := by
  induction w with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons l w ih =>
    cases l with
    | M q => simp at h
    | P b =>
      obtain ⟨d, hd, e⟩ := ih h
      refine ⟨fun i => (if i.isRight = b then 1 else 0)*d i, fun i => ?_, by rw [ev_P, e, half, diagonal_mul_diagonal]⟩
      dsimp only
      split_ifs <;> simp [hd i]

/-- The first resolvent of a word. -/
lemma first_M {w : Word ι} (h : 0 < deg w) : ∃ u q v, w = u++.M q :: v ∧ deg u = 0 := by
  induction w with
  | nil => simp at h
  | cons l w ih =>
    cases l with
    | M q => exact ⟨[], q, w, rfl, rfl⟩
    | P b => obtain ⟨u, q, v, rfl, hu⟩ := ih h; exact ⟨.P b :: u, q, v, rfl, hu⟩

section words
variable {A : ι → Big n} {ρ : ℝ} (h1 : 1 ≤ ρ) (hA : ∀ q, ‖A q‖ ≤ ρ)
include h1 hA

/-- The norm of a word of positive degree. -/
lemma norm_ev {w : Word ι} (h : 0 < deg w) : ‖ev A w‖ ≤ ρ^deg w := by
  induction w with
  | nil => simp at h
  | cons l w ih =>
    cases l with
    | M q =>
      rcases Nat.eq_zero_or_pos (deg w) with h0 | h0
      · obtain ⟨d, hd, e⟩ := ev_flat A h0
        rw [ev_M, e, deg_M, h0, zero_add, pow_one]
        exact (diagonal_norm hd _).2.trans (hA q)
      · rw [ev_M, deg_M, pow_succ']
        exact (norm_mul_le _ _).trans (mul_le_mul (hA q) (ih h0) (norm_nonneg _) (by linarith))
    | P b =>
      obtain ⟨d, hd, e⟩ := ev_flat A (w := [.P b]) rfl
      have : half n b = diagonal d := by simpa using e
      rw [ev_P, this]
      exact (diagonal_norm hd _).1.trans (ih h)

/-- The trace of a word of positive degree. -/
lemma trace_ev (hD : ∀ q, ∑ i, ‖A q i i‖ ≤ ρ) {w : Word ι} (h : 0 < deg w) : ‖(ev A w).trace‖ ≤ ρ^deg w := by
  obtain ⟨u, q, v, rfl, hu⟩ := first_M h
  obtain ⟨d, hd, e⟩ := ev_flat A hu
  rw [ev_append, ev_M, e, deg_append, hu, zero_add, deg_M]
  rcases Nat.eq_zero_or_pos (deg v) with h0 | h0
  · obtain ⟨d', hd', e'⟩ := ev_flat A h0
    rw [e', h0, zero_add, pow_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans (hD q))
    rw [Matrix.diag, diagonal_mul, mul_diagonal, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hd i)).trans (mul_le_of_le_one_right (norm_nonneg _) (hd' i))
  · rw [← Matrix.mul_assoc, pow_succ']
    exact (pair_trace _ _).trans (mul_le_mul ((diagonal_norm hd _).1.trans (hA q)) (norm_ev h1 hA h0) (norm_nonneg _)
      (by linarith))

end words

/-! ### Scalars -/

/-- All resolvents have bounded norm and diagonal. -/
def Tame (ρ : ℝ) (A : ι → Big n) : Prop := (∀ q, ‖A q‖ ≤ ρ) ∧ ∀ q, ∑ i, ‖A q i i‖ ≤ ρ

/-- Bounded counts give bounded resolvents. -/
lemma tame_green {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (r : ℝ) : ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n]
    (Δ : ι → Matrix n n ℂ) (Q : Matrix n n ℂ), (∀ q, count κ (green κ Δ Q) q ≤ r) → Tame ρ (green κ Δ Q) := by
  have p (q : ι) : 0 ≤ 2*|r|/κ q^2+2*|r|/κ q := by have := hκ q; positivity
  refine ⟨1+∑ q, (2*|r|/κ q^2+2*|r|/κ q), by linarith [sum_nonneg fun q (_ : q ∈ univ) => p q],
    fun n _ _ Δ Q h => ?_⟩
  have le (q : ι) := single_le_sum (fun q _ => p q) (mem_univ q)
  have R (q : ι) : reg (κ q) (Δ q+Q) ≤ |r| := (h q).trans (le_abs_self r)
  constructor <;> intro q <;> have k := hκ q <;> refine le_trans ?_ (add_le_add_right (le q) 1)
  · have a : ‖green κ Δ Q q‖^2 = 2*reg (κ q) (Δ q+Q)/κ q^2 := by rw [frobenius_sq, sum_comm, green, res_sq k]
    have b : 2*reg (κ q) (Δ q+Q)/κ q^2 ≤ 2*|r|/κ q^2 := by gcongr; exact R q
    have c : 0 ≤ 2*|r|/κ q := by positivity
    nlinarith [sq_nonneg (‖green κ Δ Q q‖-1)]
  · have a : ∑ i, ‖green κ Δ Q q i i‖ = 2*reg (κ q) (Δ q+Q)/κ q := by
      rw [reg, trace, Complex.im_sum, eq_div_iff k.ne', mul_comm, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have := diagonal_pos (herm_isHermitian (Δ q+Q)) k i
      rw [green, res_diag k, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by exact this)]
      simp [Matrix.diag]; ring
    have b : 2*reg (κ q) (Δ q+Q)/κ q ≤ 2*|r|/κ q := by gcongr; exact R q
    have c : 0 ≤ 2*|r|/κ q^2 := by positivity
    rw [a]; linarith

/-- A good scalar is bounded, and the resolvents are tame where it does not vanish. -/
lemma scal_bound {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {s : Scal ι} (hs : s.Good) : ∃ ρ C : ℝ, 1 ≤ ρ ∧ 0 ≤ C ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ) (Q : Matrix n n ℂ),
      ‖s.ev κ (green κ Δ Q)‖ ≤ C ∧ (s.ev κ (green κ Δ Q) ≠ 0 → Tame ρ (green κ Δ Q)) := by
  induction s with
  | test G =>
    obtain ⟨C, hC⟩ := hs.2.exists_bound_of_continuous hs.1.continuous
    obtain ⟨r, hr⟩ := hs.2.isBounded.exists_norm_le
    obtain ⟨ρ, h1, hρ⟩ := tame_green hκ r
    refine ⟨ρ, C, h1, (norm_nonneg _).trans (hC 0), fun n _ _ Δ Q => ⟨hC _, fun h => hρ n Δ Q fun q => ?_⟩⟩
    exact (le_abs_self _).trans ((norm_le_pi_norm (count κ (green κ Δ Q)) q).trans
      (hr _ (subset_tsupport _ (mem_support.2 h))))
  | tr s w ih =>
    obtain ⟨ρ, C, h1, C0, h⟩ := ih hs.1
    refine ⟨ρ, C*ρ^deg w, h1, by positivity, fun n _ _ Δ Q => ⟨?_, fun h0 => (h n Δ Q).2 (left_ne_zero_of_mul h0)⟩⟩
    rw [Scal.ev, norm_mul]
    by_cases z : s.ev κ (green κ Δ Q) = 0
    · rw [z, norm_zero, zero_mul]; positivity
    · have t := (h n Δ Q).2 z
      exact mul_le_mul (h n Δ Q).1 (trace_ev h1 t.1 t.2 hs.2) (norm_nonneg _) C0

/-! ### Means -/

variable (N : Noise) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {s : Scal ι} (hs : s.Good)
include hκ hs

/-- The mean of a term with a word of positive degree is bounded by the Frobenius norm of the fixed matrix. -/
lemma term_bound {w : Word ι} (hw : 0 < deg w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n]
    (Δ : ι → Matrix n n ℂ) (T : ℝ) (B : Big n), ‖av N κ Δ T s B w‖ ≤ C*‖B‖ := by
  obtain ⟨ρ, C, h1, C0, h⟩ := scal_bound hκ hs
  refine ⟨C*ρ^deg w, by positivity, fun n _ _ Δ T B => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := C*ρ^deg w*‖B‖) (.of_forall fun g => ?_)).trans (by simp)
  rw [norm_mul]
  by_cases z : s.ev κ (green κ Δ (√T • N.mat g)) = 0
  · rw [z, norm_zero, zero_mul]; positivity
  · have t := (h n Δ (√T • N.mat g)).2 z
    calc _ ≤ C*(‖B‖*ρ^deg w) := mul_le_mul (h n Δ _).1 ((pair_trace _ _).trans
          (mul_le_mul_of_nonneg_left (norm_ev h1 t.1 hw) (norm_nonneg _))) (norm_nonneg _) C0
      _ = _ := by ring

/-- A term with a word of projections. -/
lemma flat_bound {w : Word ι} (hw : deg w = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n]
    (Δ : ι → Matrix n n ℂ) (T : ℝ) (B : Big n) (J : ι → Big n), ‖av N κ Δ T s B w‖ ≤ C*‖(B*ev J w).trace‖ := by
  obtain ⟨ρ, C, h1, C0, h⟩ := scal_bound hκ hs
  refine ⟨C, C0, fun n _ _ Δ T B J => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := C*‖(B*ev J w).trace‖) (.of_forall fun g => ?_)).trans (by simp)
  rw [norm_mul, ev_deg_zero _ J hw]
  exact mul_le_mul_of_nonneg_right (h n Δ _).1 (norm_nonneg _)

end SparseEdge.Pencil
