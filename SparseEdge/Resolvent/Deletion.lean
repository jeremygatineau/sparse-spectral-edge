module

public import SparseEdge.Resolvent.TwoWidths
public import SparseEdge.Resolvent.Vertex

@[expose] public section


/-! # Deleting one vertex: the exact change of the diagonal and of the trace

`Q` is a square matrix and `R` is `Q` without row and column `k`. The resolvent of the Hermitization
`[[0,Q],[Qᴴ,0]]` is compared with that of `R` by block inversion (`res_split`). The two columns `incident k Q` that
connect the deleted pair of coordinates to the rest enter through three numbers and their derivatives:

* `a₀`, `a₁` are the inputs (`schurInput`) of the row and the column of `k`;
* `w = schurShift k Q η` is the mixed entry together with the loop `Q k k`;
* `T = insertion …` is the insertion of the squared resolvent, and `dotE` its mixed entry.

`paired_parameters` states `Im G(iη)ₖₖ = a₁/(‖w‖²+a₀a₁)`, and `paired_trace_formula` gives the change of the trace
without error terms. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace SparseEdge.Green.Micro
open Resolvent
variable {n : ℕ} {η : ℝ} (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)

/-- Trace variation before evaluating the two-by-two inverse. -/
private lemma trace_update (he : 0 < η) : (res η Q).trace-(res η (deleted k Q)).trace =
    ((schur k Q η)⁻¹*insertion (herm (deleted k Q)) η (incident k Q)).trace := by
  have t := trace_G_fromBlocks (V := (incident k Q)ᴴ) (corner_isHermitian k Q) (herm_isHermitian (deleted k Q)) he
  rw [← herm_split, G_submatrix, conjTranspose_conjTranspose] at t
  rw [sub_eq_iff_eq_add']
  exact ((Equiv.sum_comp (split k) fun i => res η Q i i).symm.trans t :)

/-- The mixed entry of the Schur complement. For the centred matrix it is `z` minus a small error. -/
def schurShift (η : ℝ) := -Q k k+((incident k Q)ᴴ*res η (deleted k Q)*incident k Q) 0 1

/-- The Schur complement and the diagonal entry in terms of the incident columns. -/
theorem paired_parameters (he : 0 < η) :
    let a := schurInput (herm (deleted k Q)) η (incident k Q)
    let w := schurShift k Q η
    schur k Q η = approx w (a 0) (a 1) ∧ imagDiag η Q k = a 1/(‖w‖^2+a 0*a 1) := by
  intro a w
  obtain ⟨w', u, v, -, -, s, x⟩ := representation k Q he
  have w0 : w = w' := by
    have e := congrFun (congrFun s 0) 1
    simp [schur, corner, shift, approx] at e
    unfold w schurShift
    linear_combination -e
  have a0 : a 0 = u := by
    have e := congrArg Complex.im (congrFun (congrFun s 0) 0)
    simp [schur, corner, shift, approx] at e
    change η+(((incident k Q)ᴴ*res η (deleted k Q)*incident k Q) 0 0).im = u
    linarith only [e]
  have a1 : a 1 = v := by
    have e := congrArg Complex.im (congrFun (congrFun s 1) 1)
    simp [schur, corner, shift, approx] at e
    change η+(((incident k Q)ᴴ*res η (deleted k Q)*incident k Q) 1 1).im = v
    linarith only [e]
  rw [w0, a0, a1]
  exact ⟨s, x⟩

/-- The two mixed entries of the insertion are conjugate up to sign. -/
private lemma insertion_conj (he : 0 < η) :
    let T := insertion (herm (deleted k Q)) η (incident k Q)
    T 1 0 = -conj (T 0 1) := by
  intro T
  let D := res η (deleted k Q)
  have c (i j : Fin n) : conj ((D*D) (.inr i) (.inl j)) = -(D*D) (.inl j) (.inr i) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    have a := res_conj he (deleted k Q) (.inr i) l
    have b := res_conj he (deleted k Q) l (.inl j)
    rw [Complex.star_def] at a b
    rw [a, b]
    rcases l with l | l <;> simp [D] <;> ring
  rw [show T = 1+(incident k Q)ᴴ*(D*D)*incident k Q from rfl]
  simp only [Matrix.add_apply, Matrix.mul_apply (N := incident k Q), Matrix.mul_apply (M := (incident k Q)ᴴ),
    Fintype.sum_sum_type]
  simp [incident, keep, root, herm, c]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The mixed insertion, with sign chosen for the parameter w = z - e. -/
def dotE (η : ℝ) := (-(η:ℂ)*Complex.I)*insertion (herm (deleted k Q)) η (incident k Q) 0 1

private lemma trace_two (w : ℂ) (A C : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (t : T 1 0 = -conj (T 0 1)) (η : ℝ) :
    η * ((approx w A C)⁻¹ * T).trace.im =
      (η * (T 0 0).re * C + η * (T 1 1).re * A -
        2 * (conj w * ((-(η:ℂ) * Complex.I) * T 0 1)).re) / (‖w‖^2 + A*C) := by
  rw [approx_inv]
  generalize ‖w‖^2 + A*C = d
  simp only [Matrix.trace, Fin.sum_univ_two,diag_apply,Matrix.mul_apply,approx,t]
  simp
  ring

/-- **The change of the trace**, up to a factor, after deleting one vertex. There is no error term. -/
theorem paired_trace_formula (he : 0 < η) :
    let a := schurInput (herm (deleted k Q)) η (incident k Q)
    let w := schurShift k Q η
    let T := insertion (herm (deleted k Q)) η (incident k Q)
    2*η*((∑ j, imagDiag η Q j)-∑ j, imagDiag η (deleted k Q) j) =
      (η*(T 0 0).re*a 1+η*(T 1 1).re*a 0-2*(conj w*dotE k Q η).re)/(‖w‖^2+a 0*a 1) := by
  intro a w T
  have half {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) : 2*η*∑ j, imagDiag η R j = η*(res η R).trace.im := by
    rw [mul_assoc, ← reg_diag he, reg]; ring
  rw [mul_sub, half, half, ← mul_sub, ← Complex.sub_im, trace_update k Q he, (paired_parameters k Q he).1]
  exact trace_two w _ _ T (insertion_conj k Q he) η

end SparseEdge.Green.Micro
