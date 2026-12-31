module

public import SparseEdge.Matrix.Centered
public import SparseEdge.Vertex.Schur
public import SparseEdge.Vertex.Split
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Schur data at one deleted vertex k of the centered matrix `core d p z`

The edge probability p is arbitrary, the normalization is the original one. The matrix without row
and column k is `core d p z (cutBits k A)`. The lists of k are its incoming column `low` and its
outgoing row `out`, which includes the loop. Four numbers describe the insertion of k: the quadratic forms cA of the
outgoing and cC of the incoming list, the mixed term cE which adds to the shift, and its square
version cV. This is the deletion of `Vertex/Schur` for the entries `centerBit`. The main results
are exact in these numbers: the diagonal entry at k (`site_root`) and the change of the regularized
count (`site_jump`). Together with the rank bound `trace_gap` they
are used in `TraceLaw/Vertex` and `TraceLaw/Exchange`. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Signed.NoisyClose
open Drift Green Green.Micro SingularValues Resolvent
variable {n : ℕ} (d : ℝ≥0) (p : unitInterval) (z : ℂ) (k : Fin (n+1)) (A : Sample (n+1)) {u : ℝ}

/-- The Hermitization of the matrix without the vertex k. -/
def H := herm (core d p z (cutBits k A))
/-- The quadratic form of the outgoing list. -/
def cA (u : ℝ) := outForm d p (H d p z k A) u (out k A).2
/-- The quadratic form of the incoming list. -/
def cC (u : ℝ) := inForm d p (H d p z k A) u (low k A)
/-- The mixed term of the two lists, a change of the shift at k. -/
def cE (u : ℝ) := errTerm d p (H d p z k A) u (low k A) (out k A)
/-- The mixed term with the square of the resolvent, from the width derivative. -/
def cV (u : ℝ) := errDot d p (H d p z k A) u (low k A) (out k A)

/-- The diagonal Schur parameters are the two quadratic forms. -/
lemma inputs (u : ℝ) : schurInput (H d p z k A) u (incident k (core d p z A)) 0 = cA d p z k A u ∧
    schurInput (H d p z k A) u (incident k (core d p z A)) 1 = cC d p z k A u :=
  Deletion.inputs (centerBit d p) z k A u

/-- The off-diagonal Schur parameters are the two mixed terms. -/
lemma errors (u : ℝ) : schurShift k (core d p z A) u = z-cE d p z k A u ∧
    dotE k (core d p z A) u = cV d p z k A u := Deletion.mixes (centerBit d p) z k A u

variable (hu : 0 < u)
include hu

/-- Both quadratic forms are at least the width. -/
lemma low_u : u ≤ cA d p z k A u ∧ u ≤ cC d p z k A u := Deletion.width_le (centerBit d p) z k A hu

/-- The diagonal entry of the resolvent at k. -/
lemma site_root :
    imagDiag u (core d p z A) k = cC d p z k A u /
      (‖z-cE d p z k A u‖^2+cA d p z k A u*cC d p z k A u) := Deletion.vertex_root (centerBit d p) z k A hu

/-- The change of the regularized count under deletion of k, exactly. -/
lemma site_jump : ∃ Θ : ℝ, |Θ| ≤ cA d p z k A u*cC d p z k A u ∧
    reg u (core d p z A)-reg u (core d p z (cutBits k A)) =
      Balance.jump z (cE d p z k A u) (cV d p z k A u) (cA d p z k A u*cC d p z k A u) Θ :=
  let ⟨Θ,h,_,e⟩ := Deletion.vertex_count (centerBit d p) z k A hu
  ⟨Θ,h,e⟩

/-- The rank bound for the trace per vertex. -/
lemma trace_gap :
    |normTrace (size n) u (core d p z A)-normTrace (size n) u (core d p z (cutBits k A))| ≤ 1/(size n*u) := by
  have np := size_pos n
  have h := reg_deleted hu k (core d p z A)
  rw [core_delete] at h
  rw [normTrace,normTrace,← sub_div,abs_div,abs_of_pos (by positivity : 0 < size n*u)]
  exact div_le_div_of_nonneg_right h (by positivity)

omit k A in
/-- The mean square of a capped diagonal. -/
lemma square_bound {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) {N κ : ℝ} (hN : 0 < N) (mn : m ≤ N)
    (hQ : ∀ i, imagDiag u Q i ≤ κ) :
    0 ≤ diagSq N u Q ∧ diagSq N u Q ≤ κ^2 := by
  unfold diagSq
  refine ⟨by positivity,(div_le_iff₀' hN).mpr ?_⟩
  exact (sum_le_sum fun i _ => pow_le_pow_left₀ (imagDiag_nonneg hu Q i) (hQ i) 2).trans
    (by simp; exact mul_le_mul_of_nonneg_right mn (sq_nonneg _))

end SparseEdge.MicroLaw.Signed.NoisyClose
