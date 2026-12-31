module

public import SparseEdge.Nearby.FirstEntry
public import SparseEdge.Resolvent.TwoWidths

@[expose] public section


/-! # The count when one entry of the matrix changes

One entry moves the count R at the width κ by at most 1. For most entries the change is much smaller: the sum of its
squares over all n² entries is at most δ²(16R+8R²)/κ² (`count_sum`). At an entry with small δ|m| the change is the
derivative κδ|(M²)₂₁| up to δ²xy, and the squares of all three are summable. The other entries are few. -/
open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.First
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {κ δ : ℝ} (hk : 0 < κ) (P : Matrix n n ℂ) (i j : n)
include hk

/-- The square of the resolvent. -/
local notation "S" => res κ P*res κ P

/-- The resolvent identity with the changed resolvent on the left. -/
lemma bump_left (a b : n ⊕ n) : res κ (bump P i j δ) a b = res κ P a b-δ*(res κ (bump P i j δ) a (.inl i)*res κ P (.inr j) b
    +res κ (bump P i j δ) a (.inr j)*res κ P (.inl i) b) := by
  have h := bump_res (δ := -δ) hk (bump P i j δ) i j a b
  have e : bump (bump P i j δ) i j (-δ) = P := by
    rw [bump, bump, add_assoc, ← Matrix.single_add]; simp
  rw [e] at h; push_cast at h; linear_combination -h

/-- The change of the trace. -/
lemma trace_bump : (res κ (bump P i j δ)).trace-(res κ P).trace =
    -δ*((1-δ*cell κ (bump P i j δ) i j)*S (.inr j) (.inl i)-δ*res κ (bump P i j δ) (.inr j) (.inr j)*S (.inl i) (.inl i)
      +((1-δ*conj (cell κ (bump P i j δ) i j))*S (.inl i) (.inr j)
        -δ*res κ (bump P i j δ) (.inl i) (.inl i)*S (.inr j) (.inr j))) := by
  rw [← cell_conj hk]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := bump_res (δ := δ) hk P i j a a
  have f := bump_left (δ := δ) hk P i j (.inr j) a
  have e := bump_left (δ := δ) hk P i j (.inl i) a
  rw [cell]
  linear_combination h-δ*res κ P a (.inl i)*f-δ*res κ P a (.inr j)*e

/-- The diagonal of the square of the resolvent. -/
lemma square_diag (a : n ⊕ n) : κ*‖S a a‖ ≤ (res κ P a a).im := by
  obtain ⟨c, r⟩ := ward (herm_isHermitian P) hk a
  change κ*(∑ i, ‖res κ P i a‖^2) = _ at c
  change κ*(∑ i, ‖res κ P a i‖^2) = _ at r
  have : ‖S a a‖ ≤ (∑ i, ‖res κ P a i‖^2+∑ i, ‖res κ P i a‖^2)/2 := by
    rw [Matrix.mul_apply, ← sum_add_distrib, sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
    rw [norm_mul]; linarith [two_mul_le_add_sq ‖res κ P a b‖ ‖res κ P b a‖]
  change _ ≤ (G (herm P) κ a a).im
  have := mul_le_mul_of_nonneg_left this hk.le
  linarith

/-- The change of the count at a regular place. -/
lemma count_near (d0 : 0 ≤ δ) (h : δ*‖cell κ P i j‖ ≤ 1/2) : |reg κ (bump P i j δ)-reg κ P| ≤
    κ*δ*(‖S (.inr j) (.inl i)‖+‖S (.inl i) (.inr j)‖)+4*(δ^2*(lo κ P j*hi κ P i)) := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  obtain ⟨y', x', m'⟩ := entry_solve (δ := δ) hk P i j
  have q0 := den_pos (δ := δ) hk P i j
  set r := ‖1+δ*cell κ P i j‖ with hr
  have r2 : 1/2 ≤ r := by
    have := norm_sub_norm_le (1:ℂ) (-(δ*cell κ P i j))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg d0, norm_one, sub_neg_eq_add] at this
    linarith
  have q2 : r^2 ≤ den κ P i j δ := le_add_of_nonneg_right (by positivity)
  have one : ‖1-δ*cell κ (bump P i j δ) i j‖ ≤ 2 := by
    have := congrArg norm m'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le,
      show ‖1+δ*conj (cell κ P i j)‖ = r by rw [hr, ← RCLike.norm_conj]; simp] at this
    by_contra! c
    have a : 2*den κ P i j δ < r := (mul_lt_mul_of_pos_right c q0).trans_eq this
    nlinarith
  have one' : ‖1-δ*conj (cell κ (bump P i j δ) i j)‖ ≤ 2 := by
    rw [← RCLike.norm_conj]; simpa using one
  have q4 : 1/4 ≤ den κ P i j δ := by nlinarith
  have hx : ‖res κ (bump P i j δ) (.inr j) (.inr j)‖ ≤ 4*lo κ P j := by
    rw [lo_eq hk, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (lo_pos hk _ j).le, x',
      div_le_iff₀ q0]; nlinarith
  have hy : ‖res κ (bump P i j δ) (.inl i) (.inl i)‖ ≤ 4*hi κ P i := by
    rw [hi_eq hk, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hi_pos hk _ i).le, y',
      div_le_iff₀ q0]; nlinarith
  have se : κ*‖S (.inl i) (.inl i)‖ ≤ hi κ P i := square_diag hk P _
  have sf : κ*‖S (.inr j) (.inr j)‖ ≤ lo κ P j := square_diag hk P _
  have e : reg κ (bump P i j δ)-reg κ P = κ/2*((res κ (bump P i j δ)).trace-(res κ P).trace).im := by
    rw [Complex.sub_im, reg, reg]; ring
  have nd : ‖(δ:ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg d0]
  have t : ‖(res κ (bump P i j δ)).trace-(res κ P).trace‖ ≤ δ*(2*‖S (.inr j) (.inl i)‖+δ*(4*lo κ P j)*‖S (.inl i) (.inl i)‖
      +(2*‖S (.inl i) (.inr j)‖+δ*(4*hi κ P i)*‖S (.inr j) (.inr j)‖)) := by
    rw [trace_bump hk, norm_mul, norm_neg, nd]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
      ((norm_sub_le _ _).trans ?_))) d0
    all_goals
      simp only [norm_mul, nd]
      gcongr
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ κ/2*(δ*(2*‖S (.inr j) (.inl i)‖+δ*(4*lo κ P j)*‖S (.inl i) (.inl i)‖
      +(2*‖S (.inl i) (.inr j)‖+δ*(4*hi κ P i)*‖S (.inr j) (.inr j)‖))) := by
        gcongr; exact (Complex.abs_im_le_norm _).trans t
    _ = κ*δ*(‖S (.inr j) (.inl i)‖+‖S (.inl i) (.inr j)‖)+2*δ^2*(lo κ P j*(κ*‖S (.inl i) (.inl i)‖))
        +2*δ^2*(hi κ P i*(κ*‖S (.inr j) (.inr j)‖)) := by ring
    _ ≤ κ*δ*(‖S (.inr j) (.inl i)‖+‖S (.inl i) (.inr j)‖)+2*δ^2*(lo κ P j*hi κ P i)+2*δ^2*(hi κ P i*lo κ P j) := by
        gcongr
    _ = _ := by ring

/-- One entry moves the count by at most one. -/
lemma count_one : |reg κ (bump P i j δ)-reg κ P| ≤ 1 :=
  reg_row hk (k := i) fun a ha => by ext b; simp [bump, Ne.symm ha]

/-- **The change of the count for any entry.** -/
theorem count_step (d0 : 0 ≤ δ) : (reg κ (bump P i j δ)-reg κ P)^2 ≤
    4*(δ^2*(κ^2*(‖S (.inr j) (.inl i)‖^2+‖S (.inl i) (.inr j)‖^2)))+8*(δ^2*(lo κ P j*hi κ P i))
      +4*(δ^2*‖cell κ P i j‖^2) := by
  have x := lo_pos hk P j; have y := hi_pos hk P i
  have one : (reg κ (bump P i j δ)-reg κ P)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (count_one hk P i j)
  have g0 : 0 ≤ δ^2*(lo κ P j*hi κ P i) := by positivity
  have s0 : 0 ≤ δ^2*(κ^2*(‖S (.inr j) (.inl i)‖^2+‖S (.inl i) (.inr j)‖^2)) := by positivity
  by_cases h : δ*‖cell κ P i j‖ ≤ 1/2
  · have c0 : 0 ≤ 4*(δ^2*‖cell κ P i j‖^2) := by positivity
    by_cases b : 4*(δ^2*(lo κ P j*hi κ P i)) ≤ 1
    · have n := count_near hk P i j d0 h
      set A := ‖S (.inr j) (.inl i)‖
      set B := ‖S (.inl i) (.inr j)‖
      have sq := pow_le_pow_left₀ (abs_nonneg _) n 2
      rw [sq_abs] at sq
      have : (κ*δ*(A+B))^2 ≤ 2*(δ^2*(κ^2*(A^2+B^2))) := by
        have := mul_nonneg (sq_nonneg (κ*δ)) (sq_nonneg (A-B)); nlinarith
      nlinarith [sq_nonneg (κ*δ*(A+B)-4*(δ^2*(lo κ P j*hi κ P i)))]
    · linarith
  · have : 1/4 ≤ (δ*‖cell κ P i j‖)^2 := by nlinarith [not_le.1 h]
    nlinarith

/-! ### Sums over the entries -/

lemma sum_lo : κ*∑ j, lo κ P j = reg κ P := (reg_diag' hk P).symm
lemma sum_hi : κ*∑ i, hi κ P i = reg κ P := (reg_diag hk P).symm

/-- The norm of the resolvent. -/
lemma norm_res_sq : ‖res κ P‖^2 = 2*reg κ P/κ^2 := by rw [frobenius_sq, sum_comm, res_sq hk]

/-- The resolvent contracts by the factor 1/κ. -/
lemma res_contract {τ : Type*} [Fintype τ] (J : Matrix (n ⊕ n) τ ℂ) : κ*‖res κ P*J‖ ≤ ‖J‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [mul_pow, frobenius_sq, frobenius_sq, sum_comm, mul_sum, sum_comm (f := fun i j => ‖J i j‖^2)]
  exact sum_le_sum fun i _ => Green.Micro.ward_contraction (herm_isHermitian P) hk J i

/-- The two off-diagonal blocks of a matrix. -/
lemma sum_blocks (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    ∑ i, ∑ j, (‖X (.inr j) (.inl i)‖^2+‖X (.inl i) (.inr j)‖^2) ≤ ‖X‖^2 := by
  have a : 0 ≤ ∑ i : n, ∑ j : n, ‖X (.inl i) (.inl j)‖^2 := by positivity
  have b : 0 ≤ ∑ i : n, ∑ j : n, ‖X (.inr i) (.inr j)‖^2 := by positivity
  rw [frobenius_sq]
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  rw [sum_comm (f := fun i j => ‖X (.inr j) (.inl i)‖^2)]
  linarith

lemma sum_cell : ∑ i, ∑ j, ‖cell κ P i j‖^2 ≤ 2*reg κ P/κ^2 := by
  rw [← norm_res_sq hk]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (sum_blocks hk (res κ P))
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The squares of the changes of the count** over all entries. -/
theorem count_sum {δ : n → n → ℝ} {δ₀ : ℝ} (d0 : ∀ i j, 0 ≤ δ i j) (d1 : ∀ i j, δ i j ≤ δ₀) :
    ∑ i, ∑ j, (reg κ (bump P i j (δ i j))-reg κ P)^2 ≤ δ₀^2*(16*reg κ P+8*reg κ P^2)/κ^2 := by
  have sq (i j) : δ i j^2 ≤ δ₀^2 := pow_le_pow_left₀ (d0 i j) (d1 i j) 2
  have S2 : κ^2*‖S‖^2 ≤ 2*reg κ P/κ^2 := by
    rw [← norm_res_sq hk, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (res_contract hk P _) 2
  have xy : ∑ i, ∑ j, lo κ P j*hi κ P i = reg κ P^2/κ^2 := by
    have e : ∑ i, ∑ j, lo κ P j*hi κ P i = (∑ j, lo κ P j)*∑ i, hi κ P i := by
      rw [sum_mul_sum, sum_comm]
    have a := sum_hi hk P; have b := sum_lo hk P
    rw [e, eq_div_iff (by positivity)]; linear_combination (κ*∑ i, lo κ P i)*a+reg κ P*b
  calc _ ≤ ∑ i, ∑ j, δ₀^2*(4*(κ^2*(‖S (.inr j) (.inl i)‖^2+‖S (.inl i) (.inr j)‖^2))+8*(lo κ P j*hi κ P i)
        +4*‖cell κ P i j‖^2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => (count_step hk P i j (d0 i j)).trans ?_
        have x := lo_pos hk P j; have y := hi_pos hk P i
        calc _ = δ i j^2*(4*(κ^2*(‖S (.inr j) (.inl i)‖^2+‖S (.inl i) (.inr j)‖^2))+8*(lo κ P j*hi κ P i)
              +4*‖cell κ P i j‖^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (sq i j) (by positivity)
    _ = δ₀^2*(4*(κ^2*∑ i, ∑ j, (‖S (.inr j) (.inl i)‖^2+‖S (.inl i) (.inr j)‖^2))+8*∑ i, ∑ j, lo κ P j*hi κ P i
        +4*∑ i, ∑ j, ‖cell κ P i j‖^2) := by simp only [mul_sum, sum_add_distrib, mul_add]
    _ ≤ δ₀^2*(4*(2*reg κ P/κ^2)+8*(reg κ P^2/κ^2)+4*(2*reg κ P/κ^2)) := by
        rw [xy]
        gcongr
        · exact (mul_le_mul_of_nonneg_left (sum_blocks hk _) (sq_nonneg κ)).trans S2
        · exact sum_cell hk P
    _ = _ := by ring

end SparseEdge.Nearby.First
