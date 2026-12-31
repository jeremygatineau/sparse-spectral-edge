module

public import SparseEdge.Pencil.Bounds

@[expose] public section


/-! # Traces of words in the inverse matrices

Let J_q = Δ_q⁻¹ and `inv Δ q` the inverse of the Hermitization of Δ_q. A word y in these matrices and the projections
equals a combination of the two projections times a product of `inv Δ q` (`normal`). So its trace vanishes for odd
degree. For the degrees two and four it is a combination of the numbers

    `gramT` T Δ q q' = T² Tr J_q J_{q'}*,    `quartT` T Δ q₁ q₂ q₃ q₄ = T⁴ Tr J_{q₁} J_{q₂}* J_{q₃} J_{q₄}*,

with coefficients that do not depend on the matrices. From degree five on it is small if the operator norms of T J_q are
small and the numbers `quartT` are bounded (`long_trace`). No bound on Tr (J_q J_q*)³ is needed. -/

open Matrix Finset
noncomputable section

section operator
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm, for files in which ‖·‖ is the Frobenius norm. -/
def SparseEdge.Pencil.opNorm (A : Matrix n n ℂ) : ℝ := ‖A‖

lemma SparseEdge.Pencil.opNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ opNorm A := norm_nonneg A

end operator

open scoped Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

/-- The traces T² Tr J_q J_{q'}*. -/
def gramT (T : ℝ) (Δ : ι → Matrix n n ℂ) (q q' : ι) : ℂ := T^2*((Δ q)⁻¹*((Δ q')⁻¹)ᴴ).trace

/-- The traces T⁴ Tr J_{q₁} J_{q₂}* J_{q₃} J_{q₄}*. -/
def quartT (T : ℝ) (Δ : ι → Matrix n n ℂ) (q₁ q₂ q₃ q₄ : ι) : ℂ :=
  T^4*((Δ q₁)⁻¹*((Δ q₂)⁻¹)ᴴ*(Δ q₃)⁻¹*((Δ q₄)⁻¹)ᴴ).trace

/-- The inverse of the Hermitization of Δ_q. -/
def inv (Δ : ι → Matrix n n ℂ) (q : ι) : Big n := fromBlocks 0 ((Δ q)⁻¹)ᴴ (Δ q)⁻¹ 0

lemma inv_mul (Δ : ι → Matrix n n ℂ) {q : ι} (h : IsUnit (Δ q).det) : inv Δ q*herm (Δ q) = 1 := by
  rw [inv, herm, fromBlocks_multiply, ← conjTranspose_mul, nonsing_inv_mul _ h, mul_nonsing_inv _ h]
  simp

/-- The combination of the two projections. -/
def comb (n : Type*) [DecidableEq n] (a b : ℂ) : Big n := fromBlocks (a • 1) 0 0 (b • 1)

lemma half_blocks (b : Bool) : half n b = comb n (if b then 0 else 1) (if b then 1 else 0) := by
  ext (i | i) (j | j) <;> cases b <;> simp [half, comb, diagonal_apply, Matrix.one_apply]

/-- **The normal form of a word.** -/
lemma normal (y : Word ι) : ∃ (a b : ℂ) (qs : List ι), ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ qs.length = deg y ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ),
      ev (inv Δ) y = comb n a b*(qs.map (inv Δ)).prod := by
  induction y with
  | nil => exact ⟨1, 1, [], by simp, by simp, rfl, fun n _ _ Δ => by simp [comb]⟩
  | cons l y ih =>
    obtain ⟨a, b, qs, ha, hb, hl, h⟩ := ih
    cases l with
    | M q =>
      refine ⟨b, a, q :: qs, hb, ha, by simp [hl], fun n _ _ Δ => ?_⟩
      have : inv Δ q*comb n a b = comb n b a*inv Δ q := by simp [inv, comb, fromBlocks_multiply]
      rw [ev_M, h, List.map_cons, List.prod_cons, ← Matrix.mul_assoc, this, Matrix.mul_assoc]
    | P c =>
      refine ⟨(if c then 0 else 1)*a, (if c then 1 else 0)*b, qs, ?_, ?_, hl, fun n _ _ Δ => ?_⟩
      · cases c <;> simp [ha]
      · cases c <;> simp [hb]
      · rw [ev_P, h, ← Matrix.mul_assoc, half_blocks]
        simp [comb, fromBlocks_multiply]

/-- The normal form for one family, on any index type. -/
lemma normal_at (Δ : ι → Matrix n n ℂ) (y : Word ι) : ∃ (a b : ℂ) (qs : List ι), ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧
    qs.length = deg y ∧ ev (inv Δ) y = comb n a b*(qs.map (inv Δ)).prod := by
  obtain ⟨a, b, qs, ha, hb, hl, h⟩ := normal y
  exact ⟨a, b, qs, ha, hb, hl, h n Δ⟩

lemma comb_trace (a b : ℂ) (A B C D : Matrix n n ℂ) :
    (comb n a b*fromBlocks A B C D).trace = a*A.trace+b*D.trace := by
  simp [comb, fromBlocks_multiply, trace, mul_sum]

/-- Words of odd degree have trace zero. -/
lemma odd_trace {y : Word ι} (hy : Odd (deg y)) (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ) :
    (ev (inv Δ) y).trace = 0 := by
  obtain ⟨a, b, qs, -, -, hl, h⟩ := normal y
  have key (qs : List ι) : (Even qs.length → ∃ X Y : Matrix n n ℂ, (qs.map (inv Δ)).prod = fromBlocks X 0 0 Y) ∧
      (Odd qs.length → ∃ X Y : Matrix n n ℂ, (qs.map (inv Δ)).prod = fromBlocks 0 X Y 0) := by
    induction qs with
    | nil => exact ⟨fun _ => ⟨1, 1, by simp⟩, fun h => by simp at h⟩
    | cons q qs ih =>
      constructor <;> intro h <;> rw [List.length_cons] at h
      · obtain ⟨X, Y, e⟩ := ih.2 (by grind)
        exact ⟨_, _, by rw [List.map_cons, List.prod_cons, e, inv, fromBlocks_multiply]; simp; exact ⟨rfl, rfl⟩⟩
      · obtain ⟨X, Y, e⟩ := ih.1 (by grind)
        exact ⟨_, _, by rw [List.map_cons, List.prod_cons, e, inv, fromBlocks_multiply]; simp; exact ⟨rfl, rfl⟩⟩
  obtain ⟨X, Y, e⟩ := (key qs).2 (hl ▸ hy)
  rw [h, e, comb_trace]; simp

/-- Words of degree two. -/
lemma two_trace {y : Word ι} (hy : deg y = 2) : ∃ (a b : ℂ) (q q' : ι), ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ) (T : ℝ),
      T^2*(ev (inv Δ) y).trace = a*gramT T Δ q' q+b*gramT T Δ q q' := by
  obtain ⟨a, b, qs, ha, hb, hl, h⟩ := normal y
  obtain ⟨q, q', rfl⟩ := List.length_eq_two.1 (hl.trans hy)
  refine ⟨a, b, q, q', ha, hb, fun n _ _ Δ T => ?_⟩
  have : (List.map (inv Δ) [q, q']).prod = fromBlocks (((Δ q)⁻¹)ᴴ*(Δ q')⁻¹) 0 0 ((Δ q)⁻¹*((Δ q')⁻¹)ᴴ) := by
    simp [inv, fromBlocks_multiply]
  rw [h, this, comb_trace, gramT, gramT, trace_mul_comm (((Δ q)⁻¹)ᴴ)]
  ring

/-- Words of degree four. -/
lemma four_trace {y : Word ι} (hy : deg y = 4) : ∃ (a b : ℂ) (q₁ q₂ q₃ q₄ : ι), ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ) (T : ℝ),
      T^4*(ev (inv Δ) y).trace = a*quartT T Δ q₂ q₃ q₄ q₁+b*quartT T Δ q₁ q₂ q₃ q₄ := by
  obtain ⟨a, b, qs, ha, hb, hl, h⟩ := normal y
  obtain ⟨q₁, q₂, q₃, q₄, rfl⟩ : ∃ q₁ q₂ q₃ q₄, qs = [q₁, q₂, q₃, q₄] := by
    rw [hy] at hl
    match qs, hl with
    | [q₁, q₂, q₃, q₄], _ => exact ⟨q₁, q₂, q₃, q₄, rfl⟩
  refine ⟨a, b, q₁, q₂, q₃, q₄, ha, hb, fun n _ _ Δ T => ?_⟩
  have : (List.map (inv Δ) [q₁, q₂, q₃, q₄]).prod
      = fromBlocks (((Δ q₁)⁻¹)ᴴ*((Δ q₂)⁻¹*((Δ q₃)⁻¹)ᴴ*(Δ q₄)⁻¹)) 0 0
        ((Δ q₁)⁻¹*((Δ q₂)⁻¹)ᴴ*(Δ q₃)⁻¹*((Δ q₄)⁻¹)ᴴ) := by
    simp [inv, fromBlocks_multiply, Matrix.mul_assoc]
  rw [h, this, comb_trace, quartT, quartT, trace_mul_comm (((Δ q₁)⁻¹)ᴴ)]
  ring

/-! ### Norms -/

/-- Multiplication from the left by a matrix, in the Frobenius norm. -/
lemma op_mul (A B : Matrix n n ℂ) : ‖A*B‖ ≤ opNorm A*‖B‖ ∧ ‖Aᴴ*B‖ ≤ opNorm A*‖B‖ := by
  have col (A : Matrix n n ℂ) : ‖A*B‖^2 ≤ opNorm A^2*‖B‖^2 := by
    open scoped Matrix.Norms.L2Operator in
    have one (j : n) : ∑ i, ‖(A*B) i j‖^2 ≤ opNorm A^2*∑ i, ‖B i j‖^2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 fun i => B i j)) 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
      exact this
    rw [frobenius_sq, frobenius_sq, sum_comm, sum_comm (f := fun i j => ‖B i j‖^2), mul_sum]
    exact sum_le_sum fun j _ => one j
  have star : opNorm Aᴴ = opNorm A := by open scoped Matrix.Norms.L2Operator in exact l2_opNorm_conjTranspose A
  have fin (A : Matrix n n ℂ) : ‖A*B‖ ≤ opNorm A*‖B‖ :=
    le_of_sq_le_sq (by rw [mul_pow]; exact col A) (mul_nonneg (opNorm_nonneg A) (norm_nonneg _))
  exact ⟨fin A, star ▸ fin Aᴴ⟩

/-- A bound for the numbers that enter the estimates of one pencil. -/
structure Small (T β g C : ℝ) (Δ : ι → Matrix n n ℂ) : Prop where
  op : ∀ q, T*opNorm (Δ q)⁻¹ ≤ β
  gram : ∀ q q', ‖gramT T Δ q q'‖ ≤ g
  quart : ∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄‖ ≤ C

section norms
variable {T β g C : ℝ} {Δ : ι → Matrix n n ℂ} (h : Small T β g C Δ) (hT : 0 ≤ T)
include h hT

/-- One more factor costs β. -/
lemma inv_cost (q : ι) (X : Big n) : T*‖inv Δ q*X‖ ≤ β*‖X‖ := by
  have β0 : 0 ≤ β := le_trans (mul_nonneg hT (opNorm_nonneg _)) (h.op q)
  have blocks (A B C D : Matrix n n ℂ) : ‖(fromBlocks A B C D : Big n)‖^2 = ‖A‖^2+‖B‖^2+‖C‖^2+‖D‖^2 := by
    simp only [frobenius_sq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, sum_add_distrib]
    ring
  have le (B : Matrix n n ℂ) : (T*‖(Δ q)⁻¹*B‖)^2 ≤ β^2*‖B‖^2 ∧ (T*‖((Δ q)⁻¹)ᴴ*B‖)^2 ≤ β^2*‖B‖^2 := by
    have o := op_mul (Δ q)⁻¹ B
    have k := mul_le_mul_of_nonneg_right (h.op q) (norm_nonneg B)
    rw [← mul_pow]
    constructor <;> refine pow_le_pow_left₀ (by positivity) (le_trans ?_ k) 2 <;> rw [mul_assoc] <;> gcongr
    exacts [o.1, o.2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, ← fromBlocks_toBlocks X, inv, fromBlocks_multiply, blocks, blocks]
  simp only [zero_mul, zero_add, add_zero, mul_pow] at le ⊢
  linarith [(le X.toBlocks₁₁).1, (le X.toBlocks₁₂).1, (le X.toBlocks₂₁).2, (le X.toBlocks₂₂).2]

/-- The norm of a word of positive degree. -/
lemma word_norm (hβ : 0 ≤ β) {y : Word ι} (hy : 0 < deg y) : T^deg y*‖ev (inv Δ) y‖ ≤ β^(deg y-1)*√(2*g) := by
  induction y with
  | nil => simp at hy
  | cons l y ih =>
    cases l with
    | M q =>
      rcases Nat.eq_zero_or_pos (deg y) with h0 | h0
      · obtain ⟨d, hd, e⟩ := ev_flat (inv Δ) h0
        have two : ‖inv Δ q‖^2 = 2*‖(Δ q)⁻¹‖^2 := by
          rw [← frobenius_norm_conjTranspose (Δ q)⁻¹, two_mul]
          nth_rw 3 [← frobenius_norm_conjTranspose]
          rw [conjTranspose_conjTranspose]
          simp only [frobenius_sq, Fintype.sum_sum_type, inv, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
            fromBlocks_apply₂₁, fromBlocks_apply₂₂]
          simp
        have tr : T^2*‖(Δ q)⁻¹‖^2 ≤ g := by
          have a : gramT T Δ q q = ((T^2 : ℝ) : ℂ)*(((Δ q)⁻¹)ᴴ*(Δ q)⁻¹).trace := by
            rw [gramT, trace_mul_comm]; push_cast; rfl
          have := (Complex.re_le_norm _).trans (h.gram q q)
          rwa [a, Complex.re_ofReal_mul, ← trace_frobenius] at this
        rw [ev_M, e, deg_M, h0, zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
        refine (mul_le_mul_of_nonneg_left (diagonal_norm hd _).2 hT).trans (Real.le_sqrt_of_sq_le ?_)
        rw [mul_pow, two]; linarith
      · have i := ih h0
        have c := inv_cost h hT q (ev (inv Δ) y)
        rw [ev_M, deg_M, Nat.add_sub_cancel, show deg y = deg y-1+1 by omega, pow_succ β]
        rw [show deg y-1+1 = deg y by omega]
        calc _ = T^deg y*(T*‖inv Δ q*ev (inv Δ) y‖) := by ring
          _ ≤ T^deg y*(β*‖ev (inv Δ) y‖) := by gcongr
          _ = β*(T^deg y*‖ev (inv Δ) y‖) := by ring
          _ ≤ β*(β^(deg y-1)*√(2*g)) := by gcongr
          _ = _ := by ring
    | P b =>
      obtain ⟨d, hd, e⟩ := ev_flat (inv Δ) (w := [.P b]) rfl
      have : half n b = diagonal d := by simpa using e
      rw [ev_P, this, deg_P]
      exact (mul_le_mul_of_nonneg_left (diagonal_norm hd _).1 (by positivity)).trans (ih hy)

/-- The norm of a word of degree at least two. -/
lemma word_norm_two (hβ : 0 ≤ β) {y : Word ι} (hy : 2 ≤ deg y) :
    T^deg y*‖ev (inv Δ) y‖ ≤ β^(deg y-2)*√(2*C) := by
  have base (y : Word ι) (hy : deg y = 2) : T^2*‖ev (inv Δ) y‖ ≤ √(2*C) := by
    obtain ⟨a, b, qs, ha, hb, hl, e⟩ := normal_at Δ y
    obtain ⟨q, q', rfl⟩ := List.length_eq_two.1 (hl.trans hy)
    have c : comb n a b = diagonal (Sum.elim (fun _ => a) fun _ => b) := by
      ext (i | i) (j | j) <;> simp [comb, diagonal_apply, Matrix.one_apply]
    have p : (List.map (inv Δ) [q, q']).prod = fromBlocks (((Δ q)⁻¹)ᴴ*(Δ q')⁻¹) 0 0 ((Δ q)⁻¹*((Δ q')⁻¹)ᴴ) := by
      simp [inv, fromBlocks_multiply]
    have n1 : T^4*‖((Δ q)⁻¹)ᴴ*(Δ q')⁻¹‖^2 ≤ C := by
      have a : quartT T Δ q' q' q q = ((T^4 : ℝ) : ℂ)*((((Δ q)⁻¹)ᴴ*(Δ q')⁻¹)ᴴ*(((Δ q)⁻¹)ᴴ*(Δ q')⁻¹)).trace := by
        rw [quartT, conjTranspose_mul, conjTranspose_conjTranspose]
        push_cast
        rw [show ((Δ q')⁻¹)ᴴ*(Δ q)⁻¹*(((Δ q)⁻¹)ᴴ*(Δ q')⁻¹) = (((Δ q')⁻¹)ᴴ*(Δ q)⁻¹*((Δ q)⁻¹)ᴴ)*(Δ q')⁻¹ by
          simp only [Matrix.mul_assoc], trace_mul_comm _ (Δ q')⁻¹]
        simp only [Matrix.mul_assoc]
      have := (Complex.re_le_norm _).trans (h.quart q' q' q q)
      rwa [a, Complex.re_ofReal_mul, ← trace_frobenius] at this
    have n2 : T^4*‖(Δ q)⁻¹*((Δ q')⁻¹)ᴴ‖^2 ≤ C := by
      have a : quartT T Δ q' q q q' = ((T^4 : ℝ) : ℂ)*(((Δ q)⁻¹*((Δ q')⁻¹)ᴴ)ᴴ*((Δ q)⁻¹*((Δ q')⁻¹)ᴴ)).trace := by
        rw [quartT, conjTranspose_mul, conjTranspose_conjTranspose]
        push_cast
        simp only [Matrix.mul_assoc]
      have := (Complex.re_le_norm _).trans (h.quart q' q q q')
      rwa [a, Complex.re_ofReal_mul, ← trace_frobenius] at this
    refine Real.le_sqrt_of_sq_le ?_
    have le : ‖ev (inv Δ) y‖ ≤ ‖(List.map (inv Δ) [q, q']).prod‖ := by
      rw [e, c]
      exact (diagonal_norm (by rintro (i | i); exacts [ha, hb]) _).1
    have sq : ‖(List.map (inv Δ) [q, q']).prod‖^2 = ‖((Δ q)⁻¹)ᴴ*(Δ q')⁻¹‖^2+‖(Δ q)⁻¹*((Δ q')⁻¹)ᴴ‖^2 := by
      rw [p]
      simp only [frobenius_sq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂]
      simp
    calc _ = T^4*‖ev (inv Δ) y‖^2 := by ring
      _ ≤ T^4*‖(List.map (inv Δ) [q, q']).prod‖^2 := by gcongr
      _ ≤ _ := by rw [sq]; linarith
  induction y with
  | nil => simp at hy
  | cons l y ih =>
    cases l with
    | M q =>
      rcases Nat.lt_or_ge (deg y) 2 with h0 | h0
      · have : deg (.M q :: y) = 2 := by simp at hy ⊢; omega
        simpa [this] using base _ this
      · have i := ih h0
        have c := inv_cost h hT q (ev (inv Δ) y)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h0
        rw [hk, Nat.add_sub_cancel_left] at i
        rw [ev_M, deg_M, hk, show 2+k+1-2 = k+1 by omega]
        calc _ = T^(2+k)*(T*‖inv Δ q*ev (inv Δ) y‖) := by ring
          _ ≤ T^(2+k)*(β*‖ev (inv Δ) y‖) := by gcongr
          _ = β*(T^(2+k)*‖ev (inv Δ) y‖) := by ring
          _ ≤ β*(β^k*√(2*C)) := by gcongr
          _ = _ := by ring
    | P b =>
      obtain ⟨d, hd, e⟩ := ev_flat (inv Δ) (w := [.P b]) rfl
      have : half n b = diagonal d := by simpa using e
      rw [ev_P, this, deg_P]
      exact (mul_le_mul_of_nonneg_left (diagonal_norm hd _).1 (by positivity)).trans (ih hy)

/-- Words of degree at least five have a small trace. -/
lemma long_trace (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hC : 0 ≤ C) {y : Word ι} (hy : 5 ≤ deg y) :
    T^deg y*‖(ev (inv Δ) y).trace‖ ≤ 2*C*β := by
  have split (k : ℕ) (y : Word ι) (hk : k ≤ deg y) : ∃ u v, y = u++v ∧ deg u = k := by
    induction y generalizing k with
    | nil => exact ⟨[], [], rfl, by simp at hk ⊢; omega⟩
    | cons l y ih =>
      cases l with
      | M q =>
        cases k with
        | zero => exact ⟨[], _, rfl, rfl⟩
        | succ k => obtain ⟨u, v, rfl, hu⟩ := ih k (by simpa using hk); exact ⟨.M q :: u, v, rfl, by simp [hu]⟩
      | P b => obtain ⟨u, v, rfl, hu⟩ := ih k hk; exact ⟨.P b :: u, v, rfl, hu⟩
  obtain ⟨u, v, rfl, hu⟩ := split 2 y (by omega)
  rw [deg_append] at hy ⊢
  have a := word_norm_two h hT hβ hu.ge
  have b := word_norm_two h hT hβ (y := v) (by omega)
  rw [hu, Nat.sub_self, pow_zero, one_mul] at a
  have p : β^(deg v-2) ≤ β := by
    simpa using pow_le_pow_of_le_one hβ hβ1 (show 1 ≤ deg v-2 by omega)
  rw [ev_append, hu]
  calc _ ≤ T^(2+deg v)*(‖ev (inv Δ) u‖*‖ev (inv Δ) v‖) := by gcongr; exact pair_trace _ _
    _ = (T^2*‖ev (inv Δ) u‖)*(T^deg v*‖ev (inv Δ) v‖) := by ring
    _ ≤ √(2*C)*(β*√(2*C)) := by
      refine mul_le_mul a (b.trans ?_) (by positivity) (by positivity)
      gcongr
    _ = (√(2*C)*√(2*C))*β := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

end norms

end SparseEdge.Pencil
