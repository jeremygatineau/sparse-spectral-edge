module

public import SparseEdge.Resolvent.Frobenius
public import SparseEdge.Resolvent.Rank

@[expose] public section


/-! # The resolvent when one entry of the matrix changes

Let M be the resolvent of the Hermitization of P at the width κ, and M' the one of P + δ E_ij with δ real. With
m = M₂₁(j,i), x = Im M₂₂(j,j), y = Im M₁₁(i,i) and q = |1+δm|²+δ²xy the change is exact,

    m' = (m + δ(xy+|m|²))/q,   y' = y/q,   x' = x/q     (`entry_solve`).

If δ|m| is small, then m' = m + δ(xy-m²) and y' = y up to small multiples (`entry_near`, `diag_near`). -/
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.First
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {κ δ θ : ℝ}

/-- The entry (j,i) of the lower left block of the resolvent. -/
def cell (κ : ℝ) (P : Matrix n n ℂ) (i j : n) : ℂ := res κ P (.inr j) (.inl i)
/-- The diagonal of the lower block. -/
def lo (κ : ℝ) (P : Matrix n n ℂ) (j : n) : ℝ := (res κ P (.inr j) (.inr j)).im
/-- The diagonal of the upper block. -/
def hi (κ : ℝ) (P : Matrix n n ℂ) (i : n) : ℝ := (res κ P (.inl i) (.inl i)).im
/-- The matrix with δ added to the entry (i,j). -/
def bump (P : Matrix n n ℂ) (i j : n) (δ : ℝ) : Matrix n n ℂ := P+Matrix.single i j (δ:ℂ)

lemma bump_zero (P : Matrix n n ℂ) (i j : n) : bump P i j 0 = P := by simp [bump]

section
variable (hk : 0 < κ) (P : Matrix n n ℂ) (i j : n)
include hk

lemma lo_pos : 0 < lo κ P j := diagonal_pos (herm_isHermitian P) hk _
lemma hi_pos : 0 < hi κ P i := diagonal_pos (herm_isHermitian P) hk _

lemma lo_eq : res κ P (.inr j) (.inr j) = (lo κ P j:ℂ)*Complex.I := res_diag hk P _
lemma hi_eq : res κ P (.inl i) (.inl i) = (hi κ P i:ℂ)*Complex.I := res_diag hk P _

/-- The upper right block is the adjoint of the lower left block. -/
lemma cell_conj : res κ P (.inl i) (.inr j) = conj (cell κ P i j) := by
  have := res_conj hk P (.inr j) (.inl i)
  rw [cell]
  exact (this.trans (by simp)).symm

/-- The resolvent identity for the change of one entry. -/
lemma bump_res (a b : n ⊕ n) : res κ (bump P i j δ) a b = res κ P a b-δ*(res κ P a (.inl i)*res κ (bump P i j δ) (.inr j) b
    +res κ P a (.inr j)*res κ (bump P i j δ) (.inl i) b) := by
  have h := congrFun (congrFun (res_add hk P (Matrix.single i j (δ:ℂ))) a) b
  rw [← bump, Matrix.sub_apply] at h
  rw [h]; congr 1
  have e (c : n ⊕ n) : (res κ P*herm (Matrix.single i j (δ:ℂ))) a c =
      δ*((if c = .inr j then res κ P a (.inl i) else 0)+if c = .inl i then res κ P a (.inr j) else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases c with c | c <;> simp [herm, Matrix.single_apply, eq_comm, ite_and, mul_comm]
  rw [Matrix.mul_apply]
  simp only [e, mul_assoc, add_mul, ite_mul, zero_mul, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
end

/-- The two linear equations for the changed entries. -/
private lemma solve {m w X Y m' Y' : ℂ} {δ : ℂ} (h : m' = m-δ*(m*m'+X*Y')) (k : Y' = Y-δ*(Y*m'+w*Y')) (hY : Y ≠ 0) :
    Y'*((1+δ*m)*(1+δ*w)-δ^2*X*Y) = Y ∧ (1-δ*m')*((1+δ*m)*(1+δ*w)-δ^2*X*Y) = 1+δ*w := by
  have a : Y'*((1+δ*m)*(1+δ*w)-δ^2*X*Y) = Y := by linear_combination (1+δ*m)*k-δ*Y*h
  exact ⟨a, mul_left_cancel₀ hY (by linear_combination (-((1+δ*m)*(1+δ*w)-δ^2*X*Y))*k+(1+δ*w)*a)⟩

/-- The denominator of all changed entries. -/
def den (κ : ℝ) (P : Matrix n n ℂ) (i j : n) (δ : ℝ) : ℝ := ‖1+δ*cell κ P i j‖^2+δ^2*(lo κ P j*hi κ P i)

section
variable (hk : 0 < κ) (P : Matrix n n ℂ) (i j : n)
include hk

lemma den_eq : (1+δ*cell κ P i j)*(1+δ*conj (cell κ P i j))-(δ:ℂ)^2*((lo κ P j:ℂ)*Complex.I)*((hi κ P i:ℂ)*Complex.I) =
    (den κ P i j δ : ℂ) := by
  have e : (1+δ*conj (cell κ P i j) : ℂ) = conj (1+δ*cell κ P i j) := by simp
  rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, den]
  push_cast; linear_combination -(δ:ℂ)^2*lo κ P j*hi κ P i*Complex.I_mul_I

lemma den_pos : 0 < den κ P i j δ := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  rcases eq_or_ne δ 0 with rfl | h
  · simp [den]
  · unfold den; positivity

/-- **The exact change** of the diagonal and of 1-δm. -/
theorem entry_solve : hi κ (bump P i j δ) i = hi κ P i/den κ P i j δ ∧ lo κ (bump P i j δ) j = lo κ P j/den κ P i j δ ∧
    (1-δ*cell κ (bump P i j δ) i j)*den κ P i j δ = 1+δ*conj (cell κ P i j) := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  have q := (den_pos (δ := δ) hk P i j).ne'
  have ne {t : ℝ} (h : 0 < t) : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h.ne') Complex.I_ne_zero
  have a := solve (bump_res (δ := δ) hk P i j (.inr j) (.inl i)) (bump_res (δ := δ) hk P i j (.inl i) (.inl i))
    (by rw [hi_eq hk]; exact ne y)
  have b := solve (m := res κ P (.inl i) (.inr j)) (w := res κ P (.inr j) (.inl i)) (X := res κ P (.inl i) (.inl i))
    (Y := res κ P (.inr j) (.inr j)) (δ := δ) ((bump_res (δ := δ) hk P i j (.inl i) (.inr j)).trans (by ring))
    ((bump_res (δ := δ) hk P i j (.inr j) (.inr j)).trans (by ring)) (by rw [lo_eq hk]; exact ne x)
  simp only [hi_eq hk, lo_eq hk, cell_conj hk, ← cell.eq_1] at a b
  rw [den_eq hk] at a
  rw [show (1+δ*conj (cell κ P i j))*(1+δ*cell κ P i j)-(δ:ℂ)^2*((hi κ P i:ℂ)*Complex.I)*((lo κ P j:ℂ)*Complex.I) =
    (den κ P i j δ : ℂ) by rw [← den_eq hk]; ring] at b
  refine ⟨?_, ?_, a.2⟩
  · rw [eq_div_iff q]
    have := mul_right_cancel₀ Complex.I_ne_zero
      (show (hi κ (bump P i j δ) i:ℂ)*den κ P i j δ*Complex.I = hi κ P i*Complex.I by linear_combination a.1)
    exact_mod_cast this
  · rw [eq_div_iff q]
    have := mul_right_cancel₀ Complex.I_ne_zero
      (show (lo κ (bump P i j δ) j:ℂ)*den κ P i j δ*Complex.I = lo κ P j*Complex.I by linear_combination b.1)
    exact_mod_cast this

/-- The changed entry. -/
lemma cell_bump : cell κ (bump P i j δ) i j*den κ P i j δ =
    cell κ P i j+δ*((lo κ P j*hi κ P i+‖cell κ P i j‖^2 : ℝ) : ℂ) := by
  rcases eq_or_ne δ 0 with rfl | h
  · simp [bump_zero, den]
  have h' : (δ:ℂ) ≠ 0 := by exact_mod_cast h
  refine mul_left_cancel₀ h' ?_
  have a := (entry_solve (δ := δ) hk P i j).2.2
  have b := den_eq (δ := δ) hk P i j
  have c : cell κ P i j*conj (cell κ P i j) = ((‖cell κ P i j‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at c ⊢
  linear_combination -a-b-(δ:ℂ)^2*lo κ P j*hi κ P i*Complex.I_mul_I+(δ:ℂ)^2*c

/-! ### Small changes -/

section small
variable (d0 : 0 ≤ δ) (h : δ*‖cell κ P i j‖ ≤ θ) (θ1 : θ ≤ 1/4)
include d0 h θ1

lemma den_near : 1/2 ≤ den κ P i j δ ∧ |den κ P i j δ-1| ≤ 3*(δ*‖cell κ P i j‖)+δ^2*(lo κ P j*hi κ P i) := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  set u := (δ:ℂ)*cell κ P i j with hu
  have nu : ‖u‖ = δ*‖cell κ P i j‖ := by rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg d0]
  rw [← nu] at h ⊢
  have a : 1-‖u‖ ≤ ‖1+u‖ := by have := norm_sub_norm_le (1:ℂ) (-u); simpa using this
  have b : ‖1+u‖ ≤ 1+‖u‖ := (norm_add_le _ _).trans (by simp)
  have u0 := norm_nonneg u
  have p : 0 ≤ δ^2*(lo κ P j*hi κ P i) := by positivity
  unfold den
  rw [← hu]
  refine ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- **The changed entry at a regular place.** -/
theorem entry_near : ‖cell κ (bump P i j δ) i j-cell κ P i j‖ ≤ 4*(δ*(lo κ P j*hi κ P i))+8*(θ*‖cell κ P i j‖) := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  obtain ⟨q, r⟩ := den_near hk P i j d0 h θ1
  have q0 := den_pos (δ := δ) hk P i j
  have e := cell_bump (δ := δ) hk P i j
  set m := cell κ P i j
  set g := lo κ P j*hi κ P i
  have g0 : 0 ≤ g := by positivity
  have m0 := norm_nonneg m
  have k : ‖cell κ (bump P i j δ) i j-m‖*den κ P i j δ ≤ δ*(g+‖m‖^2)+‖m‖*(3*(δ*‖m‖)+δ^2*g) := by
    rw [← Real.norm_of_nonneg q0.le, ← Complex.norm_real, ← norm_mul, sub_mul, e,
      show m+δ*((g+‖m‖^2 : ℝ) : ℂ)-m*den κ P i j δ = ((δ*(g+‖m‖^2) : ℝ) : ℂ)-m*((den κ P i j δ-1 : ℝ) : ℂ) by
        push_cast; ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have s : ‖cell κ (bump P i j δ) i j-m‖*(1/2) ≤ ‖cell κ (bump P i j δ) i j-m‖*den κ P i j δ := by gcongr
  have t1 : δ*‖m‖^2 ≤ θ*‖m‖ := by nlinarith
  have t2 : δ^2*g*‖m‖ ≤ 1/4*(δ*g) := by nlinarith [mul_nonneg d0 g0]
  nlinarith

/-- **The changed diagonal at a regular place.** -/
theorem diag_near : hi κ (bump P i j δ) i ≤ 2*hi κ P i ∧
    |hi κ (bump P i j δ) i-hi κ P i| ≤ 2*hi κ P i*(3*θ+δ^2*(lo κ P j*hi κ P i)) := by
  have y := hi_pos hk P i
  obtain ⟨q, r⟩ := den_near hk P i j d0 h θ1
  have q0 := den_pos (δ := δ) hk P i j
  rw [(entry_solve hk P i j).1]
  constructor
  · rw [div_le_iff₀ q0]; nlinarith
  · rw [show hi κ P i/den κ P i j δ-hi κ P i = -(hi κ P i*(den κ P i j δ-1)/den κ P i j δ) by field_simp; ring, abs_neg,
      abs_div, abs_mul, abs_of_pos y, abs_of_pos q0, div_le_iff₀ q0]
    calc _ ≤ hi κ P i*(3*θ+δ^2*(lo κ P j*hi κ P i)) := by gcongr; linarith
      _ ≤ 2*hi κ P i*(3*θ+δ^2*(lo κ P j*hi κ P i))*(1/2) := le_of_eq (by ring)
      _ ≤ _ := by
        have := lo_pos hk P j
        have : 0 ≤ θ := (by positivity : 0 ≤ δ*‖cell κ P i j‖).trans h
        gcongr
end small
end
end SparseEdge.Nearby.First
