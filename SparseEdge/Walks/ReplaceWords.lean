module

public import SparseEdge.Walks.ReplacePoly
public import SparseEdge.Walks.Statistic

@[expose] public section


/-! # The walk statistic as a polynomial in the centered entries

`walkStat_poly`: the statistic is `poly (coeffs d p k) p`, a polynomial in the centered entries of degree at most `k`
(`coeffs_degree`). A walk may repeat an edge, but on a coin `x = A k - p` satisfies `x² = p(1-p) + (1-2p) x`, which
reduces all powers (`times`).

So the coefficients are sums of products of the factors `1`, `p(1-p)` and `1-2p`, which are nonnegative for `p ≤ 1/2`.
If these factors agree for two values of `p` up to a factor `ρ`, then the coefficients agree up to `ρ^k`
(`coeffs_near`), without any count of walks. `frozen_close` compares the statistic at `p'` with the polynomial that
has the coefficients of `p`. -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Walks
open MicroLaw.Replace SingularValues

section words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The coefficients of the product with the centered coin `k`. -/
def times (p : ℝ) (k : ι) (c : Finset ι → ℝ) (B : Finset ι) : ℝ :=
  if k ∈ B then c (B.erase k)+(1-2*p)*c B else p*(1-p)*c (insert k B)

/-- Multiplication by a centered coin. -/
lemma poly_times (k : ι) (c : Finset ι → ℝ) (A : ι → Bool) :
    poly (times p k c) p A = ((if A k then (1:ℝ) else 0)-p)*poly c p A := by
  have s1 := sum_insert_erase k fun B => c (B.erase k)*mono p B A
  have s2 := sum_insert_erase k fun B => p*(1-p)*c B*mono p (B.erase k) A
  have l (B : Finset ι) : times p k c B*mono p B A = (if k ∈ B then c (B.erase k)*mono p B A else 0)
      +(if k ∈ B then (1-2*p)*c B*mono p B A else 0)
      +if k ∈ B then 0 else p*(1-p)*c (insert k B)*mono p ((insert k B).erase k) A := by
    unfold times
    split_ifs with h
    · ring
    · rw [erase_insert h]; ring
  have r (B : Finset ι) : ((if A k then (1:ℝ) else 0)-p)*(c B*mono p B A) =
      (if k ∈ B then 0 else c ((insert k B).erase k)*mono p (insert k B) A)
      +(if k ∈ B then (1-2*p)*c B*mono p B A else 0)+if k ∈ B then p*(1-p)*c B*mono p (B.erase k) A else 0 := by
    split_ifs with h h' h'
    · have e : mono p B A = (1-p)*mono p (B.erase k) A := by
        rw [mono, ← mul_prod_erase B _ h', ite_eq_left h]; rfl
      rw [e]; ring
    · rw [erase_insert h', show mono p (insert k B) A = (1-p)*mono p B A by
        rw [mono, prod_insert h', ite_eq_left h]; rfl]
      ring
    · have e : mono p B A = (0-p)*mono p (B.erase k) A := by
        rw [mono, ← mul_prod_erase B _ h', ite_eq_right h]; rfl
      rw [e]; ring
    · rw [erase_insert h', show mono p (insert k B) A = (0-p)*mono p B A by
        rw [mono, prod_insert h', ite_eq_right h]; rfl]
      ring
  rw [poly, poly, mul_sum, sum_congr rfl fun B _ => l B, sum_congr rfl fun B _ => r B]
  simp only [sum_add_distrib]
  rw [s1, s2]

omit [DecidableEq ι] in
lemma poly_sum {κ : Type*} (s : Finset κ) (c : κ → Finset ι → ℝ) (A : ι → Bool) :
    poly (fun B => ∑ i ∈ s, c i B) p A = ∑ i ∈ s, poly (c i) p A := by
  simp only [poly, sum_mul]; exact sum_comm

omit [DecidableEq ι] in
lemma poly_mul (a : ℝ) (c : Finset ι → ℝ) (A : ι → Bool) : poly (fun B => a*c B) p A = a*poly c p A := by
  simp only [poly, mul_sum, mul_assoc]

end words

/-! ### Two numbers which agree up to a factor -/

/-- Nonnegative numbers which agree up to the factor `R`. -/
def Near (R x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x ≤ R*y ∧ y ≤ R*x

namespace Near
variable {R S x y x' y' : ℝ}

lemma refl (hR : 1 ≤ R) (hx : 0 ≤ x) : Near R x x :=
  ⟨hx, hx, le_mul_of_one_le_left hx hR, le_mul_of_one_le_left hx hR⟩

lemma mono (h : Near R x y) (hR : R ≤ S) : Near S x y :=
  ⟨h.1, h.2.1, h.2.2.1.trans (mul_le_mul_of_nonneg_right hR h.2.1),
    h.2.2.2.trans (mul_le_mul_of_nonneg_right hR h.1)⟩

lemma add (h : Near R x y) (h' : Near R x' y') : Near R (x+x') (y+y') := by
  obtain ⟨a, b, c, e⟩ := h
  obtain ⟨a', b', c', e'⟩ := h'
  exact ⟨by positivity, by positivity, by linarith, by linarith⟩

lemma sum {κ : Type*} (s : Finset κ) {f g : κ → ℝ} (h : ∀ i ∈ s, Near R (f i) (g i)) :
    Near R (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨sum_nonneg fun i hi => (h i hi).1, sum_nonneg fun i hi => (h i hi).2.1,
    (sum_le_sum fun i hi => (h i hi).2.2.1).trans_eq (mul_sum _ _ _).symm,
    (sum_le_sum fun i hi => (h i hi).2.2.2).trans_eq (mul_sum _ _ _).symm⟩

lemma mul (h : Near R x y) (h' : Near S x' y') : Near (R*S) (x*x') (y*y') := by
  obtain ⟨a, b, c, e⟩ := h
  obtain ⟨a', b', c', e'⟩ := h'
  exact ⟨by positivity, by positivity, (mul_le_mul c c' a' (a.trans c)).trans_eq (by ring),
    (mul_le_mul e e' b' (b.trans e)).trans_eq (by ring)⟩

/-- The difference is small if `R` is close to one. -/
lemma sub_sq (h : Near R x y) (hR : 1 ≤ R) : (x-y)^2 ≤ (R-1)^2*x^2 := by
  obtain ⟨a, b, c, e⟩ := h
  rw [← mul_pow]
  refine sq_le_sq' (by linarith) ?_
  rcases le_total x y with q | q
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 q)]

end Near

variable {n : ℕ} {p p' ρ : ℝ}

/-- The coefficients of the entries of the powers of the centered matrix. -/
def power (p : ℝ) : ℕ → Fin n → Fin n → Finset (Fin n × Fin n) → ℝ
  | 0, i, j => fun B => if i = j ∧ B = ∅ then 1 else 0
  | m+1, i, j => fun B => ∑ l, times p (l, j) (power p m i l) B

lemma power_poly (m : ℕ) (i j : Fin n) (A : Sample n) :
    (centered p A^m) i j = poly (power p m i j) p fun k => A k.1 k.2 := by
  induction m generalizing j with
  | zero => by_cases h : i = j <;> simp [power, poly, mono, h]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, power, poly_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [poly_times, ih, mul_comm]; rfl

lemma power_degree (m : ℕ) (i j : Fin n) (B : Finset (Fin n × Fin n)) (h : m < #B) : power p m i j B = 0 := by
  induction m generalizing j B with
  | zero => simp [power, card_pos.1 h |>.ne_empty]
  | succ m ih =>
    refine sum_eq_zero fun l _ => ?_
    unfold times
    split_ifs with hk
    · rw [ih _ _ (by rw [card_erase_of_mem hk]; lia), ih _ _ (by lia)]; ring
    · rw [ih _ _ (by rw [card_insert_of_notMem hk]; lia), mul_zero]

/-- The factors which occur in the coefficients agree up to `ρ`. -/
structure Factors (ρ p p' : ℝ) : Prop where
  one : 1 ≤ ρ
  square : Near ρ (p*(1-p)) (p'*(1-p'))
  slope : Near ρ (1-2*p) (1-2*p')

lemma power_near (h : Factors ρ p p') (m : ℕ) (i j : Fin n) (B : Finset (Fin n × Fin n)) :
    Near (ρ^m) (power p m i j B) (power p' m i j B) := by
  induction m generalizing j B with
  | zero => simp only [power]; exact .refl (by simp) (by positivity)
  | succ m ih =>
    refine .sum _ fun l _ => ?_
    have up : ρ^m ≤ ρ^(m+1) := pow_le_pow_right₀ h.one m.le_succ
    unfold times
    rw [pow_succ'] at up ⊢
    split_ifs
    · exact ((ih _ _).mono up).add (h.slope.mul (ih _ _))
    · exact h.square.mul (ih _ _)

/-- The coefficients of the walk statistic. -/
def coeffs (d p : ℝ) (k : ℕ) (B : Finset (Fin n × Fin n)) : ℝ :=
  ∑ j ∈ range k, √n/(n*d^(j+1))*∑ i, ∑ l, power p (j+1) i l B

/-- **The walk statistic is a polynomial** in the centered entries. -/
theorem walkStat_poly (d p : ℝ) (k : ℕ) (A : Sample n) :
    walkStat d p k A = poly (coeffs d p k) p fun k => A k.1 k.2 := by
  unfold coeffs walkStat walkMean total
  rw [poly_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [poly_mul, poly_sum]
  simp only [poly_sum, ← power_poly]
  ring

/-- Its degree is at most `k`. -/
lemma coeffs_degree (d p : ℝ) (k : ℕ) (B : Finset (Fin n × Fin n)) (h : k < #B) : coeffs d p k B = 0 :=
  sum_eq_zero fun j hj => mul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun l _ =>
    power_degree _ _ _ _ (by have := mem_range.1 hj; lia))

/-- **The coefficients at two values of `p`** agree up to the factor `ρ^k`. -/
lemma coeffs_near {d : ℝ} (hd : 0 < d) (h : Factors ρ p p') (k : ℕ) (B : Finset (Fin n × Fin n)) :
    Near (ρ^k) (coeffs d p k B) (coeffs d p' k B) := by
  refine .sum _ fun j hj => ?_
  have := (Near.refl (R := 1) le_rfl (show 0 ≤ √(n:ℝ)/(n*d^(j+1)) by positivity)).mul
    (.sum univ fun i _ => .sum univ fun l _ => power_near h (j+1) i l B)
  rw [one_mul] at this
  exact this.mono (pow_le_pow_right₀ h.one (by have := mem_range.1 hj; lia))

/-- **The polynomial with the coefficients of `p`** is close to the walk statistic at `p' ≤ p`. The error is measured by
the second moment at `p`. -/
theorem frozen_close {d : ℝ} (hd : 0 < d) (h : Factors ρ p p') (h0 : 0 ≤ p') (hp : p' ≤ p) (h1 : p ≤ 1/2) (k : ℕ) :
    avg p' (fun A : Fin n × Fin n → Bool => (poly (coeffs d p k) p' A-poly (coeffs d p' k) p' A)^2) ≤
      (ρ^k-1)^2*avg p fun A : Fin n × Fin n → Bool => poly (coeffs d p k) p A^2 := by
  have e (A : Fin n × Fin n → Bool) : poly (coeffs d p k) p' A-poly (coeffs d p' k) p' A =
      poly (fun B => coeffs d p k B-coeffs d p' k B) p' A := by
    simp only [poly, sub_mul, sum_sub_distrib]
  simp only [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (poly_sq_mono _ h0 hp h1) (sq_nonneg _))
  rw [poly_sq, poly_sq, mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((coeffs_near hd h k B).sub_sq (one_le_pow₀ h.one))
    (pow_nonneg (mul_nonneg h0 (by linarith)) _)

end SparseEdge.Walks
