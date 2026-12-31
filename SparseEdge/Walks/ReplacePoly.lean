module

public import SparseEdge.Noise.FlowWeight

@[expose] public section


/-! # Polynomials in centered coins

Every function of independent coins `A k` with success probability `p` is a polynomial `poly c p` in the variables
`A k - p`, in which each variable has degree at most one: the coefficient `c B` belongs to the product over the finite
set `B`. These products are orthogonal, so the mean of the square is `∑ c_B² (p(1-p))^|B|` (`poly_sq`).

The jump of a polynomial across the coin `k` is the polynomial with the coefficients `cut k c`. If `c` vanishes on
sets with more than `K` elements, then the mean of the sum of the squares of all jumps, times `p(1-p)`, is at most `K`
times the mean square of the polynomial (`cut_sq`). If the coefficients are fixed and `p` depends on the time, then
the derivative is a multiple of the sum of all jumps (`poly_deriv`). So such a polynomial has no drift along the
interpolation of `Noise/Flow`. -/
open Finset Function
noncomputable section
namespace SparseEdge.Walks
open MicroLaw.Replace
open Loss (wsum wsum_prod bitWeight)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The product of the centered coins in `B`. -/
def mono (p : ℝ) (B : Finset ι) (A : ι → Bool) : ℝ := ∏ k ∈ B, ((if A k then (1:ℝ) else 0)-p)

/-- The polynomial with coefficients `c` in the centered coins. -/
def poly (c : Finset ι → ℝ) (p : ℝ) (A : ι → Bool) : ℝ := ∑ B, c B*mono p B A

/-- The coefficients of the jump across the coin `k`. -/
def cut (k : ι) (c : Finset ι → ℝ) (B : Finset ι) : ℝ := if k ∈ B then 0 else c (insert k B)

/-- Sum over the sets which contain `k`, by the set without `k`. -/
lemma sum_insert_erase (k : ι) (f : Finset ι → ℝ) :
    ∑ B, (if k ∈ B then 0 else f (insert k B)) = ∑ B, if k ∈ B then f B else 0 := by
  rw [sum_ite, sum_ite, sum_const_zero, sum_const_zero, zero_add, add_zero]
  refine sum_nbij' (insert k) (erase · k) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual

/-- **The products are orthogonal.** -/
lemma mono_orthogonal (B B' : Finset ι) :
    avg p (fun A => mono p B A*mono p B' A) = if B = B' then (p*(1-p))^#B else 0 := by
  have e (A : ι → Bool) : mono p B A*mono p B' A = ∏ k, ((if k ∈ B then (if A k then (1:ℝ) else 0)-p else 1)
      *if k ∈ B' then (if A k then (1:ℝ) else 0)-p else 1) := by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  simp only [e, avg]
  rw [wsum_prod (fun (k : ι) (b : Bool) => (if k ∈ B then (if b then (1:ℝ) else 0)-p else 1)
    *if k ∈ B' then (if b then (1:ℝ) else 0)-p else 1)]
  have one (k : ι) : ∑ b, bitWeight p b*((if k ∈ B then (if b then (1:ℝ) else 0)-p else 1)
      *if k ∈ B' then (if b then (1:ℝ) else 0)-p else 1) =
      if k ∈ B then (if k ∈ B' then p*(1-p) else 0) else if k ∈ B' then 0 else 1 := by
    simp only [Fintype.sum_bool, bitWeight, ite_true, Bool.false_eq_true, ite_false]; split_ifs <;> ring
  simp only [one]
  split_ifs with h
  · subst h
    rw [prod_congr rfl fun k _ => show _ = if k ∈ B then p*(1-p) else 1 by split_ifs <;> rfl, prod_ite_mem,
      univ_inter, prod_const]
  · obtain ⟨k, hk⟩ : ∃ k, ¬(k ∈ B ↔ k ∈ B') := by simpa [Finset.ext_iff] using h
    exact prod_eq_zero (mem_univ k) (by split_ifs <;> tauto)

/-- **The mean square of a polynomial.** -/
theorem poly_sq (c : Finset ι → ℝ) : avg p (fun A => poly c p A^2) = ∑ B, c B^2*(p*(1-p))^#B := by
  have e (A : ι → Bool) : poly c p A^2 = ∑ B, ∑ B', c B*c B'*(mono p B A*mono p B' A) := by
    rw [sq, poly, sum_mul_sum]; exact sum_congr rfl fun B _ => sum_congr rfl fun B' _ => by ring
  simp only [e, avg_sum, avg_mul, mono_orthogonal, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun B _ => by ring

omit [Fintype ι] in
lemma mono_update {k : ι} {B : Finset ι} (h : k ∉ B) (b : Bool) (A : ι → Bool) : mono p B (update A k b) = mono p B A :=
  prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj h)]

/-- **The jump of a polynomial** across one coin. -/
lemma poly_across (c : Finset ι → ℝ) (k : ι) (A : ι → Bool) : across (poly c p) k A = poly (cut k c) p A := by
  have s := sum_insert_erase k fun B => c B*mono p (B.erase k) A
  have one (B : Finset ι) : c B*mono p B (update A k true)-c B*mono p B (update A k false) =
      if k ∈ B then c B*mono p (B.erase k) A else 0 := by
    split_ifs with h
    · have (b : Bool) : mono p B (update A k b) = ((if b then (1:ℝ) else 0)-p)*mono p (B.erase k) A := by
        rw [← mono_update (notMem_erase k B) b A, mono, ← mul_prod_erase B _ h, update_self]; rfl
      rw [this, this]; simp; ring
    · rw [mono_update h, mono_update h, sub_self]
  rw [across, poly, poly, ← sum_sub_distrib, sum_congr rfl fun B _ => one B, ← s, poly]
  exact sum_congr rfl fun B _ => by unfold cut; split_ifs with h <;> simp [h]

/-- **The jumps of a polynomial of degree `K`** are square summable. -/
theorem cut_sq {c : Finset ι → ℝ} {K : ℕ} (hc : ∀ B, K < #B → c B = 0) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p*(1-p)*avg p (fun A => ∑ k, poly (cut k c) p A^2) ≤ K*avg p fun A => poly c p A^2 := by
  have v0 : 0 ≤ p*(1-p) := mul_nonneg h0 (sub_nonneg.2 h1)
  have one (k : ι) : p*(1-p)*∑ B, cut k c B^2*(p*(1-p))^#B = ∑ B, if k ∈ B then c B^2*(p*(1-p))^#B else 0 := by
    rw [← sum_insert_erase k, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    unfold cut
    split_ifs with h
    · simp
    · rw [card_insert_of_notMem h]; ring
  rw [avg_sum, mul_sum, sum_congr rfl fun k _ => by rw [poly_sq, one k], sum_comm, poly_sq, mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases le_or_gt #B K with h | h
  · have : (#B:ℝ) ≤ K := by exact_mod_cast h
    have := pow_nonneg v0 #B
    gcongr
  · simp [hc B h]

/-- **The derivative of a polynomial with fixed coefficients** in the parameter. -/
lemma poly_deriv (c : Finset ι → ℝ) (A : ι → Bool) {P : ℝ → ℝ} {γ s : ℝ} (hP : HasDerivAt P (-γ) s) :
    HasDerivAt (fun s => poly c (P s) A) (γ*∑ k, poly (cut k c) (P s) A) s := by
  have h (B : Finset ι) : HasDerivAt (fun s => mono (P s) B A) (∑ k ∈ B, mono (P s) (B.erase k) A*γ) s := by
    refine (HasDerivAt.fun_finsetProd fun k _ => hP.const_sub (if A k then (1:ℝ) else 0)).congr_deriv ?_
    simp [mono]
  refine (HasDerivAt.fun_sum fun B _ => (h B).const_mul (c B)).congr_deriv ?_
  have one (k : ι) : poly (cut k c) (P s) A = ∑ B, if k ∈ B then c B*mono (P s) (B.erase k) A else 0 := by
    rw [← sum_insert_erase k, poly]
    exact sum_congr rfl fun B _ => by unfold cut; split_ifs with h <;> simp [h]
  simp only [one]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_ite_mem, univ_inter, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- The products of `p(1-p)` increase for `p ≤ 1/2`. So the mean square of a polynomial with fixed coefficients
decreases if the parameter decreases. -/
lemma poly_sq_mono (c : Finset ι → ℝ) {p' : ℝ} (h0 : 0 ≤ p') (h : p' ≤ p) (h1 : p ≤ 1/2) :
    avg p' (fun A => poly c p' A^2) ≤ avg p fun A => poly c p A^2 := by
  rw [poly_sq, poly_sq]
  refine sum_le_sum fun B _ => ?_
  have : 0 ≤ p'*(1-p') := mul_nonneg h0 (by linarith)
  have : p'*(1-p') ≤ p*(1-p) := by nlinarith
  gcongr

end SparseEdge.Walks
