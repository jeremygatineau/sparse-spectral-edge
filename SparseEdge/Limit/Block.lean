module

public import SparseEdge.Pencil.Induction

@[expose] public section


/-! # A block that is a multiple of the identity

Suppose that a set S of indices carries the same matrix a·1 in all matrices Δ_q of a pencil: the rows and columns of
Δ_q in S are those of a·1. Let D_b be the projection to the indices in S in one half of the Hermitization (`corner`), and
Z_b = D_b (herm 1) (`cross`). Then D_b = a⁻¹ Z_b (herm Δ_q) and Z_b = a⁻¹ D_b (herm Δ_q) for every q. So one integration
by parts gains a factor a⁻¹ and exchanges D_b and Z_b (`corner_herm`, `cross_herm`).

The means with D_b are bounded for words of positive degree, those with Z_b for words of degree at least two
(`corner_bound`, `cross_bound`). The constants do not depend on S or on the matrices. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

/-- The index without its half. -/
def base : n ⊕ n → n := Sum.elim id id

/-- The projection to the indices in S in one half. -/
def corner (S : Finset n) (b : Bool) : Big n := diagonal fun i => if i.isRight = b ∧ base i ∈ S then 1 else 0

/-- The part of herm 1 with rows in S in one half and columns in S in the other half. -/
def cross (S : Finset n) (b : Bool) : Big n := corner S b*herm 1

/-- The matrices Δ_q have the block a·1 at the indices in S. -/
def Flat (S : Finset n) (a : ℝ) (Δ : ι → Matrix n n ℂ) : Prop :=
  ∀ q i j, i ∈ S ∨ j ∈ S → Δ q i j = if i = j then (a:ℂ) else 0

variable {S : Finset n} {b : Bool} {a : ℝ} {Δ : ι → Matrix n n ℂ}

lemma corner_half (c : Bool) : corner S b*half n c = if c = b then corner S b else 0 := by
  rw [corner, half, diagonal_mul_diagonal]
  split_ifs with h
  · subst h; congr 1; ext i; split_ifs <;> simp_all
  · ext i j; by_cases e : i = j
    · subst e; simp only [diagonal_apply_eq, Matrix.zero_apply]; split_ifs <;> simp_all
    · simp [e]

lemma cross_half (c : Bool) : cross S b*half n c = if c = b then 0 else cross S b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> cases b <;> cases c <;>
    simp [cross, corner, half, herm, diagonal_mul, mul_diagonal, base]

/-- In the rows of the block herm Δ_q is a multiple of herm 1. -/
lemma herm_row (h : Flat S a Δ) (q : ι) {i : n ⊕ n} (hi : base i ∈ S) (j : n ⊕ n) :
    herm (Δ q) i j = a*herm (1 : Matrix n n ℂ) i j := by
  rcases i with i | i <;> rcases j with j | j
  · simp [herm]
  · by_cases e : i = j
    · subst e; simp [herm, h q i i (.inl hi)]
    · simp [herm, h q i j (.inl hi), e]
  · by_cases e : i = j
    · subst e; simp [herm, h q i i (.inl hi)]
    · simp [herm, h q j i (.inr hi), e, Ne.symm e]
  · simp [herm]

lemma corner_herm (h : Flat S a Δ) (q : ι) : corner S b*herm (Δ q) = (a:ℂ) • cross S b := by
  ext i j
  rw [Matrix.smul_apply, cross, corner, diagonal_mul, diagonal_mul]
  split_ifs with c
  · rw [herm_row h q c.2, smul_eq_mul]; ring
  · simp

/-- The columns of `cross` are in the block. -/
lemma cross_swap : cross S b = herm 1*corner S (!b) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> cases b <;> by_cases e : i = j <;>
    simp [cross, corner, herm, diagonal_mul, mul_diagonal, base, e]

lemma cross_herm (h : Flat S a Δ) (q : ι) : cross S b*herm (Δ q) = (a:ℂ) • corner S b := by
  have e : (herm (1 : Matrix n n ℂ))*herm (1 : Matrix n n ℂ) = 1 := by simp [herm, fromBlocks_multiply]
  have t : cross S (!b) = herm 1*corner S b := by simpa using cross_swap (S := S) (b := !b)
  rw [cross_swap, Matrix.mul_assoc, corner_herm h, Matrix.mul_smul, t, ← Matrix.mul_assoc, e, one_mul]

/-- The number of indices in the block. -/
lemma corner_trace : (corner S b).trace = S.card := by
  rw [corner, trace_diagonal, Fintype.sum_sum_type]; cases b <;> simp [base]

/-! ### Bounds -/

lemma corner_diag : ∀ i : n ⊕ n, ‖(if i.isRight = b ∧ base i ∈ S then (1:ℂ) else 0)‖ ≤ 1 := fun i => by
  split_ifs <;> simp

lemma corner_norm (X : Big n) : ‖corner S b*X‖ ≤ ‖X‖ := (diagonal_norm corner_diag X).1

lemma cross_norm (X : Big n) : ‖cross S b*X‖ ≤ ‖X‖ := by
  have h : ‖herm (1 : Matrix n n ℂ)*X‖ = ‖X‖ := by
    have : ‖herm (1 : Matrix n n ℂ)*X‖^2 = ‖X‖^2 := by
      rw [frobenius_sq, frobenius_sq, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
      simp [Matrix.mul_apply, herm, Matrix.one_apply]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rw [cross, Matrix.mul_assoc]
  exact (corner_norm _).trans h.le

variable (N : Noise) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {s : Scal ι} (hs : s.Good)
include hκ hs

/-- The means with D_b are bounded. -/
lemma corner_bound {w : Word ι} (hw : 0 < deg w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n]
    (Δ : ι → Matrix n n ℂ) (T : ℝ) (S : Finset n) (b : Bool), ‖av N κ Δ T s (corner S b) w‖ ≤ C := by
  obtain ⟨ρ, C, h1, C0, h⟩ := scal_bound hκ hs
  refine ⟨C*ρ^deg w, by positivity, fun n _ _ Δ T S b => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := C*ρ^deg w) (.of_forall fun g => ?_)).trans (by simp)
  rw [norm_mul]
  by_cases z : s.ev κ (green κ Δ (√T • N.mat g)) = 0
  · rw [z, norm_zero, zero_mul]; positivity
  have t := (h n Δ (√T • N.mat g)).2 z
  refine mul_le_mul (h n Δ _).1 ?_ (norm_nonneg _) C0
  obtain ⟨u, q, v, rfl, hu⟩ := first_M hw
  obtain ⟨d, hd, e⟩ := ev_flat (green κ Δ (√T • N.mat g)) hu
  rw [ev_append, ev_M, e, deg_append, hu, zero_add, deg_M]
  rcases Nat.eq_zero_or_pos (deg v) with h0 | h0
  · obtain ⟨d', hd', e'⟩ := ev_flat (green κ Δ (√T • N.mat g)) h0
    rw [e', h0, zero_add, pow_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans (t.2 q))
    rw [Matrix.diag, corner, diagonal_mul, diagonal_mul, mul_diagonal, norm_mul, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (corner_diag i)).trans ((mul_le_of_le_one_left (by positivity)
      (hd i)).trans (mul_le_of_le_one_right (norm_nonneg _) (hd' i)))
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pow_succ', Matrix.mul_assoc _ (diagonal d)]
    exact (pair_trace _ _).trans (mul_le_mul ((corner_norm _).trans ((diagonal_norm hd _).1.trans (t.1 q)))
      (norm_ev h1 t.1 h0) (norm_nonneg _) (by linarith))

/-- The means with Z_b are bounded if the word has degree at least two. -/
lemma cross_bound {w : Word ι} (hw : 1 < deg w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n]
    (Δ : ι → Matrix n n ℂ) (T : ℝ) (S : Finset n) (b : Bool), ‖av N κ Δ T s (cross S b) w‖ ≤ C := by
  obtain ⟨ρ, C, h1, C0, h⟩ := scal_bound hκ hs
  refine ⟨C*ρ^deg w, by positivity, fun n _ _ Δ T S b => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := C*ρ^deg w) (.of_forall fun g => ?_)).trans (by simp)
  rw [norm_mul]
  by_cases z : s.ev κ (green κ Δ (√T • N.mat g)) = 0
  · rw [z, norm_zero, zero_mul]; positivity
  have t := (h n Δ (√T • N.mat g)).2 z
  refine mul_le_mul (h n Δ _).1 ?_ (norm_nonneg _) C0
  obtain ⟨u, q, v, rfl, hu⟩ := first_M (zero_lt_one.trans hw)
  obtain ⟨d, hd, e⟩ := ev_flat (green κ Δ (√T • N.mat g)) hu
  have h0 : 0 < deg v := by rw [deg_append, hu, deg_M] at hw; omega
  rw [ev_append, ev_M, e, deg_append, hu, zero_add, deg_M, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pow_succ',
    Matrix.mul_assoc _ (diagonal d)]
  exact (pair_trace _ _).trans (mul_le_mul ((cross_norm _).trans ((diagonal_norm hd _).1.trans (t.1 q)))
    (norm_ev h1 t.1 h0) (norm_nonneg _) (by linarith))

end SparseEdge.Limit
