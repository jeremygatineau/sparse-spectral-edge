module

public import SparseEdge.Resolvent.Deletion
public import SparseEdge.Vertex.Scalar
public import SparseEdge.Vertex.Spectral

@[expose] public section


/-! # Deletion of one vertex of a matrix of bits

The matrix `bitMatrix f z A` has the entries f(Aᵢⱼ), minus z on the diagonal, for a sample A of bits. The centered
matrix and the tilted matrix have this form. Without the row and the column of a vertex k it is a matrix of the same
form, the minor. The entries at k are the incoming list `low` and the outgoing list with the loop, `out`.

Let G be the resolvent of the Hermitization of the minor at iu. The deletion is described by four numbers. The
forms `outer` and `inner`, called a and c below, are quadratic in one list each, with a diagonal block of Im G as
kernel. The numbers e = `mix 0` and v = `mix 1` are bilinear in the two lists, with the kernels -G and -iuG².
The main results have no error terms:

* `vertex_root`: the diagonal entry of the resolvent at k is c/(|z-e|²+ac);
* `vertex_count`: the regularized count changes by `jump z e v (ac) Θ`, where Θ is close to ac. The difference ac-Θ is
  at most the change of the forms between the widths u/√2 and u. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped NNReal ComplexConjugate

namespace SparseEdge.MicroLaw.Signed.NoisyClose
open Drift Green Green.Micro Resolvent
variable {n : ℕ} (k : Fin (n+1)) (A : Sample (n+1))

/-- The incoming list of k, without the loop. -/
def low (A : Sample (n+1)) (i : Fin n) := A (k.succAbove i) k
/-- The loop at k and its outgoing list. -/
def out (A : Sample (n+1)) : Bool × (Fin n → Bool) := (A k k,fun i => A k (k.succAbove i))

end SparseEdge.MicroLaw.Signed.NoisyClose

namespace SparseEdge.MicroLaw.Deletion
open Signed Signed.NoisyClose Drift Green Green.Micro SingularValues Balance Resolvent
variable {n : ℕ} (f : Bool → ℝ) (z : ℂ)

/-- The matrix with the entries f(bit), minus z on the diagonal. -/
def bitMatrix {m : ℕ} (A : Sample m) : Matrix (Fin m) (Fin m) ℂ := of fun i j => (f (A i j) : ℂ)-if i = j then z else 0

/-! ### The forms in the two lists -/

/-- The quadratic form u+∑ᵢⱼ f(yᵢ)f(yⱼ)Kᵢⱼ of a list. -/
def form (u : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool) := u+∑ i, ∑ j, f (y i)*f (y j)*K i j

/-- The incoming list as a column of the Hermitization. -/
def column (y : Fin n → Bool) : Matrix (Copy n) Unit ℂ :=
  of fun j _ => Sum.elim (fun i => (f (y i) : ℂ)) (fun _ => 0) j

/-- The coefficients of the outgoing list in the two bilinear forms. -/
def coef (H : Matrix (Copy n) (Copy n) ℂ) (u : ℝ) (y : Fin n → Bool) : Fin 2 → Fin n → ℂ :=
  ![fun j => -(G H u*column f y) (.inr j) (), fun j => (-(u:ℂ)*Complex.I)*(G H u*G H u*column f y) (.inr j) ()]

/-- The two bilinear forms of the lists. The first one contains the loop. -/
def mixed (H : Matrix (Copy n) (Copy n) ℂ) (u : ℝ) (i : Fin 2) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) : ℂ :=
  (f x.1 : ℂ)*(![1, 0] : Fin 2 → ℂ) i+∑ j, (f (x.2 j) : ℂ)*coef f H u y i j

/-- The quadratic form is a Schur input. -/
lemma column_input (H : Matrix (Copy n) (Copy n) ℂ) (u : ℝ) (y : Fin n → Bool) :
    schurInput H u (column f y) () = form f u (imagBlock H u Sum.inl) y := by
  rw [schurInput, Matrix.mul_assoc, Matrix.mul_apply]
  simp [column, Matrix.mul_apply, Fintype.sum_sum_type, Complex.im_sum, mul_sum, form, imagBlock]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-! ### The deletion -/

variable (k : Fin (n+1)) (A : Sample (n+1))

/-- The Hermitization of the minor. -/
def side := herm (bitMatrix f z (cutBits k A))
/-- The quadratic form of the outgoing list. -/
def outer (u : ℝ) := form f u (imagBlock (side f z k A) u Sum.inr) (out k A).2
/-- The quadratic form of the incoming list. -/
def inner (u : ℝ) := form f u (imagBlock (side f z k A) u Sum.inl) (low k A)
/-- The bilinear forms of the two lists. -/
def mix (i : Fin 2) (u : ℝ) := mixed f (side f z k A) u i (low k A) (out k A)

/-- The minor is a matrix of the same form. -/
lemma bitMatrix_delete : deleted k (bitMatrix f z A) = bitMatrix f z (cutBits k A) := by
  ext i j : 1
  simp [bitMatrix, cutBits, Fin.succAbove_right_injective.eq_iff]

/-- The two columns of the Hermitization at k, restricted to the minor. -/
lemma columns (j : Fin n) :
    incident k (bitMatrix f z A) (.inl j) 0 = 0 ∧ incident k (bitMatrix f z A) (.inl j) 1 = (f (low k A j) : ℂ) ∧
    incident k (bitMatrix f z A) (.inr j) 0 = (f ((out k A).2 j) : ℂ) ∧
    incident k (bitMatrix f z A) (.inr j) 1 = 0 := by
  simp [incident, herm, keep, root, bitMatrix, Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne k j), low, out]

/-- The off-diagonal entry of a form in the two columns. -/
lemma sandwich (D : Matrix (Copy n) (Copy n) ℂ) :
    ((incident k (bitMatrix f z A))ᴴ*D*incident k (bitMatrix f z A)) 0 1 =
      ∑ i, (f ((out k A).2 i) : ℂ)*(D*column f (low k A)) (.inr i) () := by
  have eq (i : Copy n) : (D*incident k (bitMatrix f z A)) i 1 = (D*column f (low k A)) i () := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rcases j with j | j
    · exact congrArg (D i (.inl j)*·) (columns f z k A j).2.1
    · exact congrArg (D i (.inr j)*·) (columns f z k A j).2.2.2
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [eq, conjTranspose_apply, (columns f z k A _).1, (columns f z k A _).2.2.1, star_zero, zero_mul,
    sum_const_zero, zero_add, Complex.star_def, Complex.conj_ofReal]

/-- The diagonal Schur parameters are the quadratic forms. -/
lemma inputs (u : ℝ) : schurInput (side f z k A) u (incident k (bitMatrix f z A)) 0 = outer f z k A u ∧
    schurInput (side f z k A) u (incident k (bitMatrix f z A)) 1 = inner f z k A u := by
  constructor <;> rw [schurInput, Matrix.mul_assoc, Matrix.mul_apply] <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Complex.im_sum, mul_sum, (columns f z k A _).1,
      (columns f z k A _).2.1, (columns f z k A _).2.2.1, (columns f z k A _).2.2.2, outer, inner, form, imagBlock] <;>
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_ <;> ring

/-- The off-diagonal Schur parameters are the bilinear forms. -/
lemma mixes (u : ℝ) : schurShift k (bitMatrix f z A) u = z-mix f z k A 0 u ∧
    dotE k (bitMatrix f z A) u = mix f z k A 1 u := by
  constructor
  · rw [schurShift, bitMatrix_delete, sandwich]
    simp [mix, mixed, coef, side, bitMatrix, out, res]
    ring
  · rw [dotE, bitMatrix_delete]
    simp only [insertion, Matrix.add_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), zero_add,
      sandwich, mix, mixed, coef, side, cons_val_one, cons_val_zero, mul_zero, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable {u : ℝ} (hu : 0 < u)
include hu

/-- Both quadratic forms are at least the width. -/
lemma width_le : u ≤ outer f z k A u ∧ u ≤ inner f z k A u := by
  obtain ⟨a, c⟩ := inputs f z k A u
  rw [← a, ← c]
  exact ⟨le_schurInput (herm_isHermitian _) hu _ _, le_schurInput (herm_isHermitian _) hu _ _⟩

/-- **The diagonal entry of the resolvent at k.** -/
theorem vertex_root : imagDiag u (bitMatrix f z A) k =
    inner f z k A u/(‖z-mix f z k A 0 u‖^2+outer f z k A u*inner f z k A u) := by
  have h := (paired_parameters k (bitMatrix f z A) hu).2
  rw [bitMatrix_delete, (mixes f z k A u).1] at h
  rw [h, ← (inputs f z k A u).1, ← (inputs f z k A u).2]; rfl

omit hu in
/-- The regularized count is u times the trace. -/
lemma count_eq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (hu : 0 < u) : u*∑ j, imagDiag u Q j = reg u Q :=
  (reg_diag hu Q).symm

/-- **The change of the regularized count.** The number Θ is u∂(ac)/∂u up to a factor 2. It is compared with
ac by the forms at the width u/√2. -/
theorem vertex_count : let a := outer f z k A
    let c := inner f z k A
    ∃ Θ : ℝ, |Θ| ≤ a u*c u ∧ a u*c u-Θ ≤ 2*((√2*a (u/√2)-a u)*c u+(√2*c (u/√2)-c u)*a u) ∧
      reg u (bitMatrix f z A)-reg u (bitMatrix f z (cutBits k A)) =
        jump z (mix f z k A 0 u) (mix f z k A 1 u) (a u*c u) Θ := by
  intro a c
  have h := paired_trace_formula k (bitMatrix f z A) hu
  dsimp only at h
  rw [bitMatrix_delete, (mixes f z k A u).1, (mixes f z k A u).2] at h
  have i := inputs f z k A
  unfold side at i
  let J := incident k (bitMatrix f z A)
  let I := fun j => (insertion (herm (bitMatrix f z (cutBits k A))) u J j j).re
  have h₀ := herm_isHermitian (bitMatrix f z (cutBits k A))
  -- each half of Θ, between the form and its half-width defect
  have t (j) : |u*I j| ≤ schurInput (herm (bitMatrix f z (cutBits k A))) u J j := by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hu.le).trans (ward_insertion h₀ hu _ j)
  have s (j) : schurInput (herm (bitMatrix f z (cutBits k A))) u J j-u*I j ≤
      4*(√2*schurInput (herm (bitMatrix f z (cutBits k A))) (u/√2) J j-
        schurInput (herm (bitMatrix f z (cutBits k A))) u J j) := by
    have b := (half_form h₀ (fun l => J l j) hu).2
    have e (D : Matrix (Copy n) (Copy n) ℂ) : (Jᴴ*D*J) j j = star (fun l => J l j) ⬝ᵥ D *ᵥ fun l => J l j := by
      rw [Matrix.mul_assoc]; rfl
    simp only [I, insertion, schurInput, e, Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re]
    rw [mul_add (√2), mul_div_cancel₀ _ (by positivity : √2 ≠ 0)]
    linarith
  have t0 := t 0; have t1 := t 1; have s0 := s 0; have s1 := s 1
  rw [(i _).1] at t0
  rw [(i _).2] at t1
  rw [(i _).1, (i _).1] at s0
  rw [(i _).2, (i _).2] at s1
  rw [(i _).1, (i _).2] at h
  obtain ⟨la, lc⟩ := width_le f z k A hu
  change u ≤ a u at la
  change u ≤ c u at lc
  have a0 := hu.trans_le la
  have c0 := hu.trans_le lc
  set w := z-mix f z k A 0 u with hw
  have den : 0 < ‖w‖^2+a u*c u := by positivity
  refine ⟨(u*I 0*c u+u*I 1*a u)/2, ?_, ?_, ?_⟩
  · rw [abs_div, abs_two, div_le_iff₀ zero_lt_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ (c u), abs_mul _ (a u), abs_of_pos a0, abs_of_pos c0]
    nlinarith [mul_le_mul_of_nonneg_right t0 c0.le, mul_le_mul_of_nonneg_right t1 a0.le]
  · linarith [mul_le_mul_of_nonneg_right s0 c0.le, mul_le_mul_of_nonneg_right s1 a0.le]
  · rw [jump, ← hw, ← count_eq _ hu, ← count_eq _ hu, ← mul_sub, eq_div_iff den.ne']
    change _ = _/(‖w‖^2+a u*c u) at h
    rw [eq_div_iff den.ne'] at h
    simp only [I]
    linarith

end SparseEdge.MicroLaw.Deletion
