module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! # `size`: the triangle inequality in one step

To bound `|e|` one splits `e` into its terms, inserts the bound of each factor and adds up. The tactic
`size` does this and leaves only the inequality that matters.

* `size [h₁, …]` turns a goal `|e| ≤ B`, `‖e‖ ≤ B`, or one with `<`, into `E ≤ B`. Here `E` is `e`
  with every sum, difference, product, power and quotient estimated term by term. A subterm whose bound
  is in the list or in the context is not split further. A subterm `x` without a bound contributes `x`
  if `positivity` proves `0 ≤ x`, otherwise `|x|`. No sign conditions are left.
* `termwise` proves `E ≤ B` if all coefficients of `B-E` are nonnegative after `ring_nf`.

      example (hs : 0 < s) (ha : |a| ≤ 3*w/s) (hx : |x| ≤ s) (hw : 0 ≤ w) : |a*x - 2*w| ≤ 6*w := by
        size          -- the goal is now 3*w/s*s + 2*w ≤ 6*w
        field_simp
        termwise

To keep a group such as `D-J` together, list `le_refl |D-J|`. A bound used several times with different
arguments can be listed with holes, as in `size [bound _ _]`. The product rule is `Size.mul`; it can also
be used alone, in place of `mul_le_mul` with its two sign conditions. -/

namespace SparseEdge.Size
variable {a b A B : ℝ}

/-! ### Real numbers -/

lemma add (h : |a| ≤ A) (k : |b| ≤ B) : |a+b| ≤ A+B := (abs_add_le a b).trans (add_le_add h k)
lemma sub (h : |a| ≤ A) (k : |b| ≤ B) : |a-b| ≤ A+B := (abs_sub a b).trans (add_le_add h k)
lemma neg (h : |a| ≤ A) : |-a| ≤ A := (abs_neg a).trans_le h

lemma mul (h : |a| ≤ A) (k : |b| ≤ B) : |a*b| ≤ A*B :=
  (abs_mul a b).trans_le (mul_le_mul h k (abs_nonneg b) ((abs_nonneg a).trans h))

lemma pow (h : |a| ≤ A) (n : ℕ) : |a^n| ≤ A^n := (abs_pow a n).trans_le (pow_le_pow_left₀ (abs_nonneg a) h n)
lemma div (h : |a| ≤ A) (k : 0 < b) : |a/b| ≤ A/b := by rw [abs_div, abs_of_pos k]; gcongr

lemma sum {ι : Type*} {s : Finset ι} {f F : ι → ℝ} (h : ∀ i, |f i| ≤ F i) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, F i :=
  (s.abs_sum_le_sum_abs f).trans (Finset.sum_le_sum fun i _ => h i)

lemma re {z : ℂ} (h : ‖z‖ ≤ A) : |z.re| ≤ A := (Complex.abs_re_le_norm z).trans h
lemma im {z : ℂ} (h : ‖z‖ ≤ A) : |z.im| ≤ A := (Complex.abs_im_le_norm z).trans h

/-! ### Norms -/

section group
variable {E : Type*} [SeminormedAddCommGroup E] {u v : E}

lemma norm_add (h : ‖u‖ ≤ A) (k : ‖v‖ ≤ B) : ‖u+v‖ ≤ A+B := norm_add_le_of_le h k
lemma norm_sub (h : ‖u‖ ≤ A) (k : ‖v‖ ≤ B) : ‖u-v‖ ≤ A+B := norm_sub_le_of_le h k
lemma norm_neg (h : ‖u‖ ≤ A) : ‖-u‖ ≤ A := (_root_.norm_neg u).trans_le h

lemma norm_sum {ι : Type*} {s : Finset ι} {f : ι → E} {F : ι → ℝ} (h : ∀ i, ‖f i‖ ≤ F i) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, F i := norm_sum_le_of_le s fun i _ => h i

lemma norm_smul {R : Type*} [SeminormedRing R] [Module R E] [IsBoundedSMul R E] {c : R}
    (h : ‖c‖ ≤ A) (k : ‖v‖ ≤ B) : ‖c • v‖ ≤ A*B :=
  (norm_smul_le c v).trans (mul_le_mul h k (norm_nonneg v) ((norm_nonneg c).trans h))

end group

section ring
variable {R : Type*} [SeminormedRing R] {u v : R}

lemma norm_mul (h : ‖u‖ ≤ A) (k : ‖v‖ ≤ B) : ‖u*v‖ ≤ A*B := norm_mul_le_of_le h k

lemma norm_pow [NormOneClass R] (h : ‖u‖ ≤ A) (n : ℕ) : ‖u^n‖ ≤ A^n :=
  (norm_pow_le u n).trans (pow_le_pow_left₀ (norm_nonneg u) h n)

end ring

end SparseEdge.Size

/-- `size [h₁, …]` replaces a goal `|e| ≤ B` or `‖e‖ ≤ B` by `E ≤ B`, where `E` estimates `e` term by term
with the bounds in the list and in the context. See the header of this file. -/
syntax "size" (" [" term,* "]")? : tactic

open SparseEdge in
macro_rules
  | `(tactic| size) => `(tactic| size [])
  | `(tactic| size [$ts,*]) => `(tactic| (
      first | apply le_trans | apply lt_of_le_of_lt
      on_goal 1 => repeat' first
        $[| with_reducible exact $ts]*
        | with_reducible assumption
        | with_reducible first
          | apply Size.add | apply Size.sub | apply Size.neg | apply Size.mul | apply Size.pow
          | apply Size.norm_add | apply Size.norm_sub | apply Size.norm_neg | apply Size.norm_mul
          | apply Size.norm_pow | apply Size.norm_smul | apply Size.re | apply Size.im
          | (apply Size.sum; intro) | (apply Size.norm_sum; intro)
        | with_reducible (apply Size.div; on_goal 2 => positivity)
        | exact (abs_of_nonneg (by positivity)).le
        | exact le_rfl))

/-- `termwise` proves `a ≤ b` if all coefficients of `b-a` are nonnegative after `ring_nf`. -/
macro "termwise" : tactic => `(tactic| (rw [← sub_nonneg]; ring_nf; positivity))
