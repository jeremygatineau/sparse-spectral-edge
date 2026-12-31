module

public import SparseEdge.Noise.Hessian
public import SparseEdge.Noise.Jump

@[expose] public section


/-! # The comparison at finite size

`replacement_bound_weight` compares two matrices with the same variance, for a tame test: one has the centered entries of
the sparse matrix, and in the other a part of the variance is replaced by independent Gaussian noise (`Noise/Flow`).
Two quantities depend on the law of the sample:

* `μ` bounds the mean of `skew`, a weighted sum of the norms of products of the lower rows of the resolvents at two
  shifts, and also at one shift if its noise is not real,
* `π` bounds the probability that the counts are below a fixed level, but the sample is not `Regular`.

On `Regular` the diagonal of the resolvents is small, and by `resonant_sum` few entries are resonant: such an
entry is large at a larger width `υ` too, and there the sum of all squares is controlled by the trace. The two
estimates at one sample are `sample_cost` and `sample_hess`. All constants are bounded by `rate`.

The test is multiplied by a weight which depends on the coins (`Noise/FlowTotal`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

/-! ### The weighted correlation -/

/-- The unmatched correlations of the lower rows, with a weight decreasing in the counts. -/
def skew (η : ∀ r, J r → ℝ) (Z : Γ → Noise) (Q : Space Γ n) : ℝ :=
  ∑ a : Σ r, J r, ∑ b : Σ r, J r, ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a b

section skew
variable (he : ∀ r j, 0 < η r j)
include he

lemma weight_le (Q : Space Γ n) (a b : Σ r, J r) :
    0 < ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹ ∧
      ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹ ≤ 1 := by
  have := reg_nonneg (he a.1 a.2) (Q.1 a.1)
  have := reg_nonneg (he b.1 b.2) (Q.1 b.1)
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩

lemma weighted_nonneg (Z : Γ → Noise) (Q : Space Γ n) (a b : Σ r, J r) :
    0 ≤ ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a b :=
  mul_nonneg (weight_le he Q a b).1.le (cross_nonneg Z Q a b)

lemma skew_nonneg (Z : Γ → Noise) (Q : Space Γ n) : 0 ≤ skew η Z Q :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => weighted_nonneg he Z Q a b

lemma res_part (l : Σ r, J r) : Continuous fun Q : Space Γ n => res (η l.1 l.2) (Q.1 l.1) :=
  (res_continuous (he l.1 l.2)).comp ((continuous_apply l.1).comp continuous_fst)

lemma reg_part (l : Σ r, J r) : Continuous fun Q : Space Γ n => reg (η l.1 l.2) (Q.1 l.1) :=
  (reg_smooth (he l.1 l.2)).continuous.comp ((continuous_apply l.1).comp continuous_fst)

/-- The summands of `skew` are continuous. -/
lemma weighted_cont (Z : Γ → Noise) (a b : Σ r, J r) : Continuous fun Q : Space Γ n =>
    ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a b := by
  have W (a : Σ r, J r) : Continuous fun Q : Space Γ n => lower (η a.1 a.2) (Q.1 a.1) :=
    continuous_matrix fun i j => (res_part (n := n) he a).matrix_elem (.inr i) j
  refine (Continuous.inv₀ (((continuous_const.add (reg_part he a)).add (reg_part he b)).pow 6) fun Q =>
    (inv_pos.1 (weight_le he Q a b).1).ne').mul ?_
  unfold cross
  split_ifs
  · exact continuous_const.mul ((W a).matrix_transpose.matrix_mul (W b)).norm
  · exact ((W a).matrix_conjTranspose.matrix_mul (W b)).norm.add ((W a).matrix_transpose.matrix_mul (W b)).norm

/-- A bound at fixed size, used only for integrability. -/
lemma weighted_bound (Z : Γ → Noise) (a b : Σ r, J r) : ∃ B, ∀ Q : Space Γ n,
    |((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a b| ≤ B := by
  let c := fun a : Σ r, J r => (Fintype.card (n ⊕ n) : ℝ)/η a.1 a.2
  have cl (a : Σ r, J r) (Q : Space Γ n) : ‖lower (η a.1 a.2) (Q.1 a.1)‖ ≤ c a := by
    refine le_trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 (res_norm (he a.1 a.2) (Q.1 a.1))
    rw [frobenius_sq, frobenius_sq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨(‖1-twist (Z a.1)‖+2)*(c a*c b), fun Q => ?_⟩
  rw [abs_of_nonneg (weighted_nonneg he Z Q a b)]
  refine (mul_le_of_le_one_left (cross_nonneg Z Q a b) (weight_le he Q a b).2).trans ?_
  have p := mul_le_mul (cl a Q) (cl b Q) (norm_nonneg _) ((norm_nonneg _).trans (cl a Q))
  have t := (frobenius_norm_mul (lower (η a.1 a.2) (Q.1 a.1))ᵀ (lower (η b.1 b.2) (Q.1 b.1)))
  have h := (frobenius_norm_mul (lower (η a.1 a.2) (Q.1 a.1))ᴴ (lower (η b.1 b.2) (Q.1 b.1)))
  rw [frobenius_norm_transpose] at t
  rw [frobenius_norm_conjTranspose] at h
  have k := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans p
  have z := norm_nonneg (1-twist (Z a.1))
  unfold cross
  split_ifs
  · linarith [mul_le_mul_of_nonneg_left (t.trans p) z]
  · linarith [mul_nonneg z k]

end skew

/-! ### The entries at one sample -/

/-- All counts are below K. Only such samples enter, since the test vanishes at large counts. -/
def Low (η : ∀ r, J r → ℝ) (K : ℝ) : Set (Space Γ n) := {Q | ∀ l : Σ r, J r, reg (η l.1 l.2) (Q.1 l.1) < K}

/-- Diagonal bounds at the widths of the test and at υ, and a trace bound at υ. The matrices are
rescaled by a, so ξ and ξ' are a times the bounds of the original resolvents. -/
def Regular (η : ∀ r, J r → ℝ) (υ ξ ξ' R : ℝ) : Set (Space Γ n) :=
  {Q | (∀ (l : Σ r, J r) p, (res (η l.1 l.2) (Q.1 l.1) p p).im ≤ ξ) ∧
    (∀ r p, (res υ (Q.1 r) p p).im ≤ ξ') ∧ ∀ r, reg υ (Q.1 r) ≤ R}

/-- A constant which depends only on the widths and on the level of the counts. -/
def mass (η : ∀ r, J r → ℝ) (ρ : ℝ) : ℝ :=
  1+∑ l : Σ r, J r, ((2*(ρ+2)/η l.1 l.2)^2+2*(ρ+2)/η l.1 l.2^2+4*ρ/η l.1 l.2+128)

/-- The constant of the comparison, independent of the dimension. -/
def rate (η : ∀ r, J r → ℝ) (L ρ : ℝ) : ℝ := 10^9*L*((1+2*ρ)^8*mass η ρ)

section sample
variable {w σ υ ξ ξ' R : ℝ} (he : ∀ r j, 0 < η r j) (hF : Tame F L ρ)
include he

lemma low_open (K : ℝ) : IsOpen (Low η K : Set (Space Γ n)) := by
  simp only [Low, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_lt (reg_part he l) continuous_const

lemma regular_closed (hυ : 0 < υ) : IsClosed (Regular η υ ξ ξ' R : Set (Space Γ n)) := by
  have p (r : Γ) : Continuous fun Q : Space Γ n => Q.1 r := (continuous_apply r).comp continuous_fst
  have c {u : ℝ} (hu : 0 < u) (r : Γ) (i : n ⊕ n) : Continuous fun Q : Space Γ n => (res u (Q.1 r) i i).im :=
    Complex.continuous_im.comp (((res_continuous hu).comp (p r)).matrix_elem i i)
  have a1 : IsClosed {Q : Space Γ n | ∀ (l : Σ r, J r) i, (res (η l.1 l.2) (Q.1 l.1) i i).im ≤ ξ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun i => isClosed_le (c (he l.1 l.2) l.1 i) continuous_const
  have a2 : IsClosed {Q : Space Γ n | ∀ r i, (res υ (Q.1 r) i i).im ≤ ξ'} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun i => isClosed_le (c hυ r i) continuous_const
  have a3 : IsClosed {Q : Space Γ n | ∀ r, reg υ (Q.1 r) ≤ R} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le ((reg_smooth hυ).continuous.comp (p r)) continuous_const
  exact a1.inter (a2.inter a3)

/-- The bounds which the constant contains. -/
lemma mass_le (hρ : 0 ≤ ρ) : 1 ≤ mass η ρ ∧ 128*(Fintype.card (Σ r, J r):ℝ) ≤ mass η ρ ∧
    1+∑ l : Σ r, J r, 2*(2*ρ/η l.1 l.2) ≤ mass η ρ := by
  have p (l : Σ r, J r) : 0 ≤ (2*(ρ+2)/η l.1 l.2)^2+2*(ρ+2)/η l.1 l.2^2 ∧ 0 ≤ 4*ρ/η l.1 l.2 := by
    have := he l.1 l.2; constructor <;> positivity
  unfold mass
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun l _ => by linarith [(p l).1, (p l).2]), ?_,
    add_le_add le_rfl (sum_le_sum fun l _ => ?_)⟩
  · refine le_add_of_nonneg_of_le zero_le_one ?_
    rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun l _ => by linarith [(p l).1, (p l).2]
  · linarith [(p l).1, show 2*(2*ρ/η l.1 l.2) = 4*ρ/η l.1 l.2 by ring]

/-- By Ward's identity the total energy is bounded if the counts are bounded. -/
lemma sum_energy (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hν : σ*Fintype.card n ≤ 1) (Q : Space Γ n)
    (h : ∀ l : Σ r, J r, reg (η l.1 l.2) (Q.1 l.1) ≤ ρ+2) : ∑ k, energy η σ Q k ≤ mass η ρ := by
  unfold energy mass
  rw [sum_add_distrib, sum_comm]
  refine add_le_add ?_ (sum_le_sum fun l _ => ?_)
  · have : 0 ≤ σ*Fintype.card n := by positivity
    simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]; nlinarith
  · have e := he l.1 l.2
    have := reg_nonneg e (Q.1 l.1)
    have := h l
    rw [sum_add_distrib, add_assoc]
    exact (add_le_add ((sum_X (Q.1 l.1) e).trans (by gcongr)) ((sum_T (Q.1 l.1) e).trans (by gcongr))).trans
      (le_add_of_nonneg_right (by positivity))

/-- **Few entries are resonant** on the regular event. -/
theorem resonant_sum (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) {Q : Space Γ n}
    (hQ : Q ∈ Regular η υ ξ ξ' R) :
    ∑ k, (if 1/16 < w^2*energy η σ Q k then (1:ℝ) else 0) ≤ w^2*(128*Fintype.card (Σ r, J r)*(R/υ^2)) := by
  obtain ⟨h1, h2, h3⟩ := hQ
  have one (k : n × n) : (if 1/16 < w^2*energy η σ Q k then (1:ℝ) else 0) ≤
      w^2*∑ l : Σ r, J r, 64*sizeT υ (Q.1 l.1) k.1 k.2^2 := by
    split_ifs with h
    · have e : energy η σ Q k ≤ (σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ'))))
          +∑ l : Σ r, J r, 2*sizeT υ (Q.1 l.1) k.1 k.2^2 := by
        unfold energy
        rw [add_assoc, ← sum_add_distrib]
        refine add_le_add le_rfl (sum_le_sum fun l _ => ?_)
        have e := he l.1 l.2
        have d p := (diag_pos (Q.1 l.1) e p).le
        have d' p := (diag_pos (Q.1 l.1) hυ p).le
        have x0 := (d (.inr k.2)).trans (h1 l _)
        have a : sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2^2 ≤ ξ^2 := by
          rw [sizeX_sq _ _ _ e, pow_two]; exact mul_le_mul (h1 l _) (h1 l _) (d _) x0
        have t := two_width (Q.1 l.1) e (wide l.1 l.2) k.1 k.2
        have := d' (.inl k.1)
        grw [h1 l (.inr k.2), h2 l.1 (.inl k.1)] at t
        linarith
      have := mul_le_mul_of_nonneg_left e (sq_nonneg w)
      simp only [← mul_sum] at this ⊢
      linarith
    · positivity
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [← mul_sum, sum_comm]
  gcongr
  calc _ ≤ ∑ _l : Σ r, J r, 128*(R/υ^2) := sum_le_sum fun l _ => by
        rw [← mul_sum]
        have := (sum_T (Q.1 l.1) hυ).trans (show _ ≤ 2*R/υ^2 by gcongr; exact h3 l.1)
        linarith [mul_div_assoc 2 R (υ^2)]
    _ = _ := by simp; ring

include hF

/-- Beyond the support an entry has no cost, since it changes the counts by at most 2. -/
lemma cost_outside {Q : Space Γ n} (h : ∃ l : Σ r, J r, ρ+2 < reg (η l.1 l.2) (Q.1 l.1)) (k : n × n) (b : Bool) :
    cost (fun Q => F (coords η Q)) (quadJ η F) (dir Γ w (w*σ) k) b Q = 0 := by
  obtain ⟨l, h⟩ := h
  obtain ⟨a, d, q⟩ := hF.vanish (r := coords η Q) (l := l) (by change ρ < reg _ _; linarith)
  have q0 X : quadJ η F Q X X = 0 := by rw [quadJ_apply, d, q, add_zero]
  have r (v ς : ℝ) : rem (fun Q => F (coords η Q)) (quadJ η F) Q (dir Γ v ς k) = 0 := by
    have step : F (coords η (Q+dir Γ v ς k)) = 0 := hF.supp _ l (by
      have := (abs_le.1 (entry_bound (Q.1 l.1) k.1 k.2 (he l.1 l.2) v).1).1
      change ρ < reg (η l.1 l.2) (Q.1 l.1+single k.1 k.2 (v:ℂ)); linarith)
    rw [joint_rem hF he, d, q0, step, a]; ring
  cases b <;> simp [cost, dir_neg, r, q0]

variable (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
include hρ

lemma rate_le {x : ℝ} (h : x ≤ (1+2*ρ)^8*mass η ρ) : 10^9*L*x ≤ rate η L ρ :=
  mul_le_mul_of_nonneg_left h (by have := hF.nonneg; positivity)

include hw hσ

/-- **The total cost at one sample.** -/
theorem sample_cost (hν : σ*Fintype.card n ≤ 1) {ε γ : ℝ} (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε)
    (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) (g0 : 0 ≤ γ) (g1 : γ*w^2 ≤ 1)
    (A : n × n → Bool) (Q : Space Γ n) :
    γ*∑ k, cost (fun Q => F (coords η Q)) (quadJ η F) (dir Γ w (w*σ) k) (A k) Q ≤
      rate η L ρ*(ε+R/υ^2+(Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator (fun _ => 1) Q)
        +rate η L ρ*ε*(γ*∑ k, if A k then 1 else 0) := by
  have L0 := hF.nonneg
  obtain ⟨M1, Mc, -⟩ := mass_le he hρ
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have r0 : 0 ≤ R/υ^2 := by positivity
  have P1 : 1 ≤ (1+2*ρ)^8 := one_le_pow₀ (by linarith)
  have K1 := rate_le he hF hρ (x := mass η ρ) (le_mul_of_one_le_left (by linarith) P1)
  have K2 := rate_le he hF hρ (x := 1) (one_le_mul_of_one_le_of_one_le P1 M1)
  have K0 : 0 ≤ rate η L ρ := le_trans (by positivity) K2
  have s0 : 0 ≤ γ*∑ k, if A k then (1:ℝ) else 0 := mul_nonneg g0 (sum_nonneg fun k _ => by positivity)
  have i0 : 0 ≤ (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator (fun _ => (1:ℝ)) Q :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases out : ∃ l : Σ r, J r, ρ+2 < reg (η l.1 l.2) (Q.1 l.1)
  · rw [sum_congr rfl fun k _ => cost_outside he hF out k (A k), sum_const_zero, mul_zero]; positivity
  simp only [not_exists, not_lt] at out
  have one k := cost_le hF he hw hσ Q k (A k)
  have total : γ*(w^2*∑ k, energy η σ Q k) ≤ mass η ρ := by
    calc _ ≤ γ*(w^2*mass η ρ) := by gcongr; exact sum_energy he hρ hσ hν Q out
      _ = γ*w^2*mass η ρ := by ring
      _ ≤ _ := mul_le_of_le_one_left (by linarith) g1
  by_cases reg : Q ∈ Regular η υ ξ ξ' R
  · have x (l : Σ r, J r) (k : n × n) : sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*w ≤ ε := by
      have d p := (diag_pos (Q.1 l.1) (he l.1 l.2) p).le
      have ξ0 := (d (.inl k.1)).trans (reg.1 l _)
      refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨ξ0, ?_⟩) hw) hξ
      rw [pow_two]; exact mul_le_mul (reg.1 l _) (reg.1 l _) (d _) ξ0
    have few : γ*∑ k, (if 1/16 < w^2*energy η σ Q k then (1:ℝ) else 0) ≤ mass η ρ*(R/υ^2) := by
      calc _ ≤ γ*(w^2*(mass η ρ*(R/υ^2))) := by
            gcongr; exact (resonant_sum he hυ wide off reg).trans (by gcongr)
        _ = γ*w^2*(mass η ρ*(R/υ^2)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) g1
    calc _ ≤ γ*∑ k, 10^8*L*(ε*(w^2*energy η σ Q k)+ε*(if A k then 1 else 0)
            +if 1/16 < w^2*energy η σ Q k then 1 else 0) := by
          gcongr with k; exact ((one k).2 ε hε fun l => x l k).trans_eq (by split_ifs <;> ring)
      _ = 10^8*L*(ε*(γ*(w^2*∑ k, energy η σ Q k))+γ*∑ k, (if 1/16 < w^2*energy η σ Q k then (1:ℝ) else 0))
          +10^8*L*ε*(γ*∑ k, if A k then 1 else 0) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; ring
      _ ≤ 10^8*L*(ε*mass η ρ+mass η ρ*(R/υ^2))+10^8*L*ε*(γ*∑ k, if A k then 1 else 0) := by gcongr
      _ = 10^8*L*mass η ρ*(ε+R/υ^2)+10^8*L*ε*(γ*∑ k, if A k then 1 else 0) := by ring
      _ ≤ _ := by gcongr ?_*?_+?_*_*_ <;> nlinarith
  · have low : Q ∈ Low η (ρ+3) := fun l => (out l).trans_lt (by linarith)
    rw [Set.indicator_of_mem (show Q ∈ Low η (ρ+3) \ Regular η υ ξ ξ' R from ⟨low, reg⟩)]
    calc _ ≤ γ*∑ k, 10^8*L*(w^2*energy η σ Q k) := by gcongr with k; exact (one k).1
      _ = 10^8*L*(γ*(w^2*∑ k, energy η σ Q k)) := by rw [← mul_sum, ← mul_sum]; ring
      _ ≤ 10^8*L*mass η ρ := by gcongr
      _ ≤ rate η L ρ*1 := by nlinarith
      _ ≤ rate η L ρ*(ε+R/υ^2+1) := by gcongr; linarith
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- **The second-order terms at one sample.** -/
theorem sample_hess {ν β γ : ℝ} (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1) (hβ : |1-γ*w^2| ≤ β) (Z : Γ → Noise)
    (Q : Space Γ n) : |∑ p, quadJ η F Q (basis n Z p) (basis n Z p)
        -γ*∑ k, quadJ η F Q (dir Γ w (w*σ) k) (dir Γ w (w*σ) k)| ≤ rate η L ρ*(skew η Z Q+ν+β) := by
  have L0 := hF.nonneg
  obtain ⟨M1, -, Mη⟩ := mass_le he hρ
  have s0 := skew_nonneg he Z Q
  have β0 := (abs_nonneg _).trans hβ
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  have P1 : 1 ≤ (1+2*ρ)^8 := one_le_pow₀ (by linarith)
  have K1 := rate_le he hF hρ (x := mass η ρ) (le_mul_of_one_le_left (by linarith) P1)
  have K2 := rate_le he hF hρ (x := (1+2*ρ)^8) (le_mul_of_one_le_right (by linarith) M1)
  have K0 : 0 ≤ rate η L ρ := le_trans (by positivity) K2
  by_cases out : ∃ l : Σ r, J r, ρ < reg (η l.1 l.2) (Q.1 l.1)
  · obtain ⟨l, h⟩ := out
    obtain ⟨_, d, q⟩ := hF.vanish (r := coords η Q) (l := l) h
    have q0 X : quadJ η F Q X X = 0 := by rw [quadJ_apply, d, q, add_zero]
    simp only [q0, sum_const_zero, mul_zero, sub_zero, abs_zero]; positivity
  simp only [not_exists, not_lt] at out
  have scale k : quadJ η F Q (dir Γ w (w*σ) k) (dir Γ w (w*σ) k) = w^2*quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k) := by
    have : dir Γ w (w*σ) k = w • dir Γ 1 σ k := Prod.ext (funext fun r => by simp [dir, Matrix.smul_single]) rfl
    rw [this]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have size : |∑ k, quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k)| ≤ 10^8*L*mass η ρ := by
    have one k : |quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k)| ≤ 10^8*L*energy η σ Q k := by
      have := (cost_le hF he zero_le_one hσ Q k true).1
      simp only [one_mul, one_pow, cost, ite_true] at this
      linarith [abs_nonneg (rem (fun Q => F (coords η Q)) (quadJ η F) Q (-dir Γ 1 σ k)),
        abs_nonneg (quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k))]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => one k).trans ?_)
    rw [← mul_sum]; gcongr
    exact sum_energy he hρ hσ (hν.trans ν1) Q fun l => (out l).trans (by linarith)
  have corr : ∑ a, ∑ b, cross η Z Q a b ≤ (1+2*ρ)^6*skew η Z Q := by
    unfold skew
    simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (cross_nonneg Z Q a b) ?_
    rw [← div_eq_mul_inv, one_le_div (inv_pos.1 (weight_le he Q a b).1)]
    have := reg_nonneg (he a.1 a.2) (Q.1 a.1); have := reg_nonneg (he b.1 b.2) (Q.1 b.1)
    exact pow_le_pow_left₀ (by positivity) (by linarith [out a, out b]) 6
  have main := hess_contract he hF Z hρ hσ hν ν1 Q out
  rw [sum_congr rfl fun k _ => scale k, ← mul_sum]
  set A := ∑ p, quadJ η F Q (basis n Z p) (basis n Z p)
  set D := ∑ k, quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k)
  rw [show A-γ*(w^2*D) = -(D-A)+(1-γ*w^2)*D by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  calc _ ≤ L*(2*(1+2*ρ)^2*((1+2*ρ)^6*skew η Z Q)+mass η ρ*ν)+β*(10^8*L*mass η ρ) := by
        refine add_le_add (main.trans ?_) (mul_le_mul hβ size (abs_nonneg _) β0)
        gcongr
    _ = 2*(L*(1+2*ρ)^8)*skew η Z Q+L*mass η ρ*ν+10^8*(L*mass η ρ)*β := by ring
    _ ≤ rate η L ρ*skew η Z Q+rate η L ρ*ν+rate η L ρ*β := by
        have : 0 ≤ L*(1+2*ρ)^8 := by positivity
        have : 0 ≤ L*mass η ρ := by positivity
        gcongr <;> linarith
    _ = _ := by ring

omit hw hσ in
/-- The jumps of the test are square summable at each sample. -/
theorem sample_jump (hν : σ*Fintype.card n ≤ 1) (hσ : 0 ≤ σ) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ*w^2 ≤ 1)
    (A : n × n → Bool) (Q : Space Γ n) :
    γ*∑ k, jump (fun Q => F (coords η Q)) (dir Γ w (w*σ) k) (A k) Q^2 ≤ 16*L^2*mass η ρ := by
  have M0 : 0 ≤ mass η ρ := by linarith [(mass_le he hρ).1]
  by_cases out : ∃ l : Σ r, J r, ρ+2 < reg (η l.1 l.2) (Q.1 l.1)
  · rw [sum_eq_zero fun k _ => by rw [jump_outside hF he out k (A k)]; norm_num, mul_zero]; positivity
  simp only [not_exists, not_lt] at out
  calc _ ≤ γ*∑ k, 16*L^2*(w^2*energy η σ Q k) := by gcongr with k; exact jump_sq hF he Q k (A k)
    _ = 16*L^2*(γ*w^2*∑ k, energy η σ Q k) := by rw [← mul_sum, ← mul_sum]; ring
    _ ≤ 16*L^2*(1*mass η ρ) := by gcongr; exact sum_energy he hρ hσ hν Q out
    _ = _ := by ring

/-- **Comparison of coins and Gaussian noise at finite size, with a weight.** -/
theorem replacement_bound_weight {ν ε β π μ T D g G δ : ℝ} {P γ : ℝ → ℝ} {W W' : ℝ → (n × n → Bool) → ℝ}
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Γ n) (hT : 0 < T) (cont : Continuous P)
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s ∧ γ s ≤ g ∧ γ s*w^2 ≤ 1 ∧ |1-γ s*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*P s) ≤ D)
    (typical : ∀ s ∈ Set.Ioo 0 T, ev (basis n Z) (dir Γ w (w*σ)) base (P s) s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, ev (basis n Z) (dir Γ w (w*σ)) base (P s) s (skew η Z) ≤ μ)
    (weight : Weight P γ T G δ W W') :
    |wev (basis n Z) (dir Γ w (w*σ)) base (P 0) 0 (W 0) (fun Q => F (coords η Q))
        -wev (basis n Z) (dir Γ w (w*σ)) base (P T) T (W T) (fun Q => F (coords η Q))| ≤
      T*(G*(rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π))+L*δ+√δ*((16*L^2*mass η ρ+1)/2)) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  set K := rate η L ρ
  obtain ⟨C, hf⟩ := (joint_expansion (n := n) hF he).2
  let b : Space Γ n → ℝ := (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1
  have fb s : Fine (basis n Z) (dir Γ w (w*σ)) base (P s) s b := .open ((low_open he _).sdiff (regular_closed he hυ))
  have fs s : Fine (basis n Z) (dir Γ w (w*σ)) base (P s) s (skew η Z) :=
    .sum _ fun a => .sum _ fun c => .of_cont (weighted_cont he Z a c) (weighted_bound he Z a c).choose_spec
  refine flow_total_weight (basis n Z) (dir Γ w (w*σ)) base hf hT cont.continuousOn deriv
    (fun s hs => ⟨(range s hs).1, (range s hs).2.1, (range s hs).2.2.1⟩) (c := K*ε*g)
    (φ := fun _ Q => K*(ν+β+ε+R/υ^2)+(K*skew η Z Q+K*b Q))
    (fun s => (Fine.const _).add (((fs s).mul K).add ((fb s).mul K))) (fun s hs A Q => ?_) (fun s hs => ?_)
    (fun Q => hF.bound _) weight fun s hs A Q => sample_jump he hF hρ (hν.trans ν1) hσ (range s hs).2.2.1
      (range s hs).2.2.2.2.1 A Q
  · obtain ⟨-, -, g0, g1, gw, hβ, -⟩ := range s hs
    have h1 := sample_hess he hF hρ hw hσ hν ν1 hβ Z Q
    have h2 := sample_cost he hF hρ hw hσ (hν.trans ν1) hε hξ hR hυ wide off g0 gw A Q
    have h3 : K*ε*(γ s*∑ k, if A k then (1:ℝ) else 0) ≤ K*ε*(g*∑ k, if A k then (1:ℝ) else 0) := by
      have : (0:ℝ) ≤ ∑ k, if A k then 1 else 0 := sum_nonneg fun k _ => by positivity
      gcongr
    refine (add_le_add h1 (h2.trans (add_le_add le_rfl h3))).trans_eq ?_
    simp only [b]; ring
  · rw [ev_add (Fine.const _) (((fs s).mul K).add ((fb s).mul K)), ev_add ((fs s).mul K) ((fb s).mul K), ev_const,
      ev_mul, ev_mul]
    have e1 := mul_le_mul_of_nonneg_left (corr s hs) K0
    have e2 := mul_le_mul_of_nonneg_left (typical s hs) K0
    have e3 := mul_le_mul_of_nonneg_left (range s hs).2.2.2.2.2.2 (mul_nonneg K0 ε0)
    change _+(_+K*ev _ _ _ _ _ b)+_ ≤ K*_
    linarith

end sample

end SparseEdge.MicroLaw.Replace
