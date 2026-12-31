module

public import Mathlib.Algebra.Order.Chebyshev
public import SparseEdge.Nearby.FirstSetup
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Products of cutoffs of counts

The weight of the first moment is a product of cutoffs χ(count/M) over finitely many shifts and widths. If one bit of
the matrix is set, the product changes by at most (number of factors)/M (`weight_step`), and the sum of the squares of
all n² changes is at most (number of factors)²·120/v² for widths ≥ v (`weight_sum`). If the weight is not zero before
or after the change, all counts are at most 3M (`weight_tame`). The count at nearby shifts follows from the count at
one shift (`reg_shift`), so a grid of shifts controls a disk. -/
open Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent MicroLaw.Drift SingularValues

/-! ### A small change of the shift -/

section shift
variable {n : Type*} [Fintype n] [DecidableEq n] {v q : ℝ}

/-- A change of the shift which is small against the width changes the count at most by a constant factor. -/
lemma reg_shift (hv : 0 < v) (Q : Matrix n n ℂ) {c : ℂ} (hq : q < 1) (hc : ‖c‖ ≤ q*v) :
    (1-q)^2*reg v (Q+c • 1) ≤ reg v Q := by
  have h := res_add hv Q (c • (1 : Matrix n n ℂ))
  set M := res v (Q+c • 1) with hM
  have J : ‖herm (c • (1 : Matrix n n ℂ))*M‖ ≤ ‖c‖*‖M‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, frobenius_sq, frobenius_sq, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add, mul_sum, mul_sum,
      add_comm]
    refine le_of_eq (congrArg₂ _ ?_ ?_) <;> refine sum_congr rfl fun i _ => ?_
    all_goals
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [← mul_pow, ← norm_mul, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [herm, Matrix.one_apply, apply_ite]
  have a : (1-q)*‖M‖ ≤ ‖res v Q‖ := by
    have b := res_contract hv Q (herm (c • (1 : Matrix n n ℂ))*M)
    have e : ‖res v Q*(herm (c • (1 : Matrix n n ℂ))*M)‖ ≤ q*‖M‖ := by
      refine le_of_mul_le_mul_left (b.trans (J.trans ?_)) hv
      calc _ ≤ q*v*‖M‖ := by gcongr
        _ = _ := by ring
    have t : ‖M‖ ≤ ‖res v Q‖+‖res v Q*(herm (c • (1 : Matrix n n ℂ))*M)‖ := by
      conv_lhs => rw [h, Matrix.mul_assoc]
      exact norm_sub_le _ _
    linarith
  have s := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) a 2
  rw [mul_pow, norm_res_sq hv, norm_res_sq hv, ← mul_div_assoc] at s
  have := (div_le_div_iff_of_pos_right (by positivity : 0 < v^2)).1 s
  linarith
end shift

/-! ### One bit -/

variable {n : ℕ} {d s : ℝ}

/-- The matrix with one bit set. -/
def setBit (A : Sample n) (i j : Fin n) : Sample n := update A i (update (A i) j true)

/-- The step of an entry when its bit is set. -/
def gap (A : Sample n) (i j : Fin n) : ℝ := if A i j then 0 else 1

lemma gap_nonneg (A : Sample n) (i j : Fin n) : 0 ≤ gap A i j := by unfold gap; split_ifs <;> norm_num
lemma gap_le (A : Sample n) (i j : Fin n) : gap A i j ≤ 1 := by unfold gap; split_ifs <;> norm_num

lemma tilted_set (z : ℂ) (A : Sample n) (i j : Fin n) :
    tiltedQ d s z (setBit A i j) = bump (tiltedQ d s z A) i j (gap A i j/√d) := by
  ext k l
  simp only [tiltedQ, bump, shifted, Matrix.add_apply, of_apply, Matrix.single_apply, setBit, gap]
  by_cases hk : i = k
  · subst hk
    by_cases hl : j = l
    · subst hl; by_cases b : A i j <;> simp [b]; ring
    · simp [hl, Ne.symm hl]
  · simp [hk, Ne.symm hk]

/-! ### The cutoff -/

/-- The cutoff: 1 up to 1, linear, and 0 from 2 on. -/
def cut (x : ℝ) : ℝ := max 0 (min 1 (2-x))
lemma cut_nonneg (x : ℝ) : 0 ≤ cut x := le_max_left _ _
lemma cut_le (x : ℝ) : cut x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cut_one {x : ℝ} (h : x ≤ 1) : cut x = 1 := by
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]
lemma cut_zero {x : ℝ} (h : 2 ≤ x) : cut x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
lemma cut_lip (x y : ℝ) : |cut x-cut y| ≤ |x-y| := by
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Products of numbers between 0 and 1. -/
lemma prod_near {ι : Type*} (t : Finset ι) {f g : ι → ℝ} (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1) (g0 : ∀ i, 0 ≤ g i)
    (g1 : ∀ i, g i ≤ 1) : |∏ i ∈ t, f i-∏ i ∈ t, g i| ≤ ∑ i ∈ t, |f i-g i| := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha,
      show f a*∏ i ∈ t, f i-g a*∏ i ∈ t, g i = (f a-g a)*∏ i ∈ t, f i+g a*(∏ i ∈ t, f i-∏ i ∈ t, g i) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => f0 i)]
      exact mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun i _ => f0 i) fun i _ => f1 i)
    · rw [abs_mul, abs_of_nonneg (g0 a)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (g1 a)).trans ih

/-! ### The weight -/

variable {ι : Type*} [Fintype ι]

/-- The product of the cutoffs of the counts at the shifts z i and the widths v i, in units of M i. -/
def weight (d s : ℝ) (z : ι → ℂ) (v M : ι → ℝ) (A : Sample n) : ℝ :=
  ∏ i, cut (reg (v i) (tiltedQ d s (z i) A)/M i)

variable {z : ι → ℂ} {v M : ι → ℝ}

lemma weight_nonneg (A : Sample n) : 0 ≤ weight d s z v M A := prod_nonneg fun _ _ => cut_nonneg _
lemma weight_le (A : Sample n) : weight d s z v M A ≤ 1 := prod_le_one₀ (fun _ _ => cut_nonneg _) fun _ _ => cut_le _

lemma weight_one {A : Sample n} (hM : ∀ i, 0 < M i) (h : ∀ i, reg (v i) (tiltedQ d s (z i) A) ≤ M i) :
    weight d s z v M A = 1 := prod_eq_one fun i _ => cut_one ((div_le_one (hM i)).2 (h i))

lemma weight_low {A : Sample n} (hM : ∀ i, 0 < M i) (h : weight d s z v M A ≠ 0) (i : ι) :
    reg (v i) (tiltedQ d s (z i) A) ≤ 2*M i := by
  by_contra! c
  exact h (prod_eq_zero (mem_univ i) (cut_zero ((le_div_iff₀ (hM i)).2 c.le)))

variable (hv : ∀ i, 0 < v i) (hM : ∀ i, 1 ≤ M i)
include hv hM

omit [Fintype ι] in
/-- One factor changes only if its count is at most 3M before the change. -/
private lemma factor (A : Sample n) (i j : Fin n) (k : ι) :
    |cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)-cut (reg (v k) (tiltedQ d s (z k) A)/M k)| ≤ 1/M k ∧
    (cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)-cut (reg (v k) (tiltedQ d s (z k) A)/M k))^2 ≤
      if reg (v k) (tiltedQ d s (z k) A) ≤ 3*M k then
        (reg (v k) (bump (tiltedQ d s (z k) A) i j (gap A i j/√d))-reg (v k) (tiltedQ d s (z k) A))^2/M k^2 else 0 := by
  have m := zero_lt_one.trans_le (hM k)
  have o := count_one (hv k) (tiltedQ d s (z k) A) i j (δ := gap A i j/√d)
  rw [← tilted_set] at o ⊢
  set R' := reg (v k) (tiltedQ d s (z k) (setBit A i j))
  set R := reg (v k) (tiltedQ d s (z k) A)
  have l := cut_lip (R'/M k) (R/M k)
  rw [← sub_div, abs_div, abs_of_pos m] at l
  refine ⟨l.trans (by gcongr), ?_⟩
  split_ifs with h
  · rw [← div_pow, ← sq_abs, ← sq_abs ((R'-R)/M k), abs_div, abs_of_pos m]
    exact pow_le_pow_left₀ (abs_nonneg _) l 2
  · have := hM k
    have a : 2 ≤ R'/M k := (le_div_iff₀ m).2 (by linarith [(abs_le.1 o).1])
    have b : 2 ≤ R/M k := (le_div_iff₀ m).2 (by linarith)
    rw [cut_zero a, cut_zero b]
    simp

/-- **The weight changes little if one bit is set.** -/
theorem weight_step {m : ℝ} (m0 : 0 < m) (mM : ∀ i, m ≤ M i) (A : Sample n) (i j : Fin n) :
    |weight d s z v M (setBit A i j)-weight d s z v M A| ≤ Fintype.card ι/m := by
  refine (prod_near _ (fun _ => cut_nonneg _) (fun _ => cut_le _) (fun _ => cut_nonneg _) fun _ => cut_le _).trans ?_
  refine (sum_le_sum fun k _ => (factor hv hM A i j k).1.trans (one_div_le_one_div_of_le m0 (mM k))).trans_eq ?_
  simp [div_eq_mul_inv]

/-- **The squares of the changes of the weight.** -/
theorem weight_sum (hd : 1 ≤ d) {v₀ : ℝ} (v0 : 0 < v₀) (le : ∀ i, v₀ ≤ v i) (A : Sample n) :
    ∑ i, ∑ j, (weight d s z v M (setBit A i j)-weight d s z v M A)^2 ≤ (Fintype.card ι:ℝ)^2*(120/v₀^2) := by
  have sd : 1 ≤ √d := Real.one_le_sqrt.2 hd
  have one (k : ι) : ∑ i, ∑ j, (cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)
      -cut (reg (v k) (tiltedQ d s (z k) A)/M k))^2 ≤ 120/v₀^2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => (factor hv hM A i j k).2).trans ?_
    have m := hM k; have vk := hv k
    split_ifs with h
    · have r0 := Resolvent.reg_nonneg vk (tiltedQ d s (z k) A)
      have c := count_sum vk (tiltedQ d s (z k) A) (δ := fun i j => gap A i j/√d) (δ₀ := 1)
        (fun i j => div_nonneg (gap_nonneg A i j) (by positivity))
        fun i j => (div_le_one (by positivity)).2 ((gap_le A i j).trans sd)
      simp only [← sum_div]
      set R := reg (v k) (tiltedQ d s (z k) A)
      rw [div_le_iff₀ (by positivity)]
      refine c.trans ?_
      rw [div_mul_eq_mul_div]
      have l := le k
      calc _ ≤ (120*M k^2)/v k^2 := by rw [one_pow, one_mul]; gcongr; nlinarith
        _ ≤ _ := by gcongr
    · simp; positivity
  calc _ ≤ ∑ i, ∑ j, (Fintype.card ι:ℝ)*∑ k, (cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)
      -cut (reg (v k) (tiltedQ d s (z k) A)/M k))^2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (prod_near _ (fun _ => cut_nonneg _) (fun _ => cut_le _)
          (fun _ => cut_nonneg _) fun _ => cut_le _) 2).trans ?_
        simpa [card_univ, sq_abs] using _root_.sq_sum_le_card_mul_sum_sq (s := univ)
          (f := fun k => |cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)-cut (reg (v k) (tiltedQ d s (z k) A)/M k)|)
    _ = (Fintype.card ι:ℝ)*∑ k, ∑ i, ∑ j, (cut (reg (v k) (tiltedQ d s (z k) (setBit A i j))/M k)
      -cut (reg (v k) (tiltedQ d s (z k) A)/M k))^2 := by
        simp only [← mul_sum]
        congr 1
        rw [sum_comm (s := (univ : Finset ι))]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ (Fintype.card ι:ℝ)*∑ _k : ι, 120/v₀^2 := by gcongr with k; exact one k
    _ = _ := by simp; ring

/-- If the weight is not zero before or after a bit is set, all counts are at most 3M, before and after. -/
theorem weight_tame (A : Sample n) (i j : Fin n) (h : weight d s z v M (setBit A i j) ≠ 0 ∨ weight d s z v M A ≠ 0)
    (k : ι) : reg (v k) (tiltedQ d s (z k) A) ≤ 3*M k ∧ reg (v k) (tiltedQ d s (z k) (setBit A i j)) ≤ 3*M k := by
  have m := hM k
  have o := count_one (hv k) (tiltedQ d s (z k) A) i j (δ := gap A i j/√d)
  rw [← tilted_set] at o
  have p : ∀ i, 0 < M i := fun i => zero_lt_one.trans_le (hM i)
  rcases h with h | h <;> have := weight_low p h k <;> constructor <;> linarith [(abs_le.1 o).1, (abs_le.1 o).2]

end SparseEdge.Nearby.First
