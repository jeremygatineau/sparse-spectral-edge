module

public import SparseEdge.Bulk.SourceSchur

@[expose] public section


/-! # Successive Gaussian lines and the orthogonal complement

A frame has `k` marked columns and `n` remaining columns. We keep the
remaining basis in the sample so its compression is a concrete matrix.
The phase of a marked column is immaterial to the squared weights. -/
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Real
namespace SparseEdge.Bulk

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Frame (n k : ℕ) := Matrix (Fin (n+k)) (Fin k ⊕ Fin n) ℂ

/-- Isolate the first coordinate. -/
def front (n : ℕ) : Fin (n+1) ≃ Unit ⊕ Fin n :=
  ((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)).trans (Equiv.sumComm _ _)

@[simp] lemma front_zero (n : ℕ) : front n 0 = .inl () := rfl
@[simp] lemma front_succ {n : ℕ} (i : Fin n) : front n i.succ = .inr i := rfl

/-- The corresponding split on the marked columns. -/
def firstColumn (n k : ℕ) : (Fin (k+1) ⊕ Fin n) ≃ Unit ⊕ (Fin k ⊕ Fin n) :=
  (Equiv.sumCongr (front k) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

variable {n k : ℕ}

def emptyFrame (n : ℕ) : Frame n 0 :=
  (1 : Square n).submatrix id (Sum.elim Fin.elim0 id)

def joinFrame (x : Fin (n+k) → ℂ) (U : Frame n k) : Frame n (k+1) :=
  (chartU x * Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U).submatrix
    (front (n+k)) (firstColumn n k)

/-- Distribution from the successive line charts. -/
def frameLaw (n : ℕ) : (k : ℕ) → Measure (Frame n k)
  | 0 => Measure.dirac (emptyFrame n)
  | k+1 => ((chartLaw (Fin (n+k))).prod (frameLaw n k)).map (Function.uncurry joinFrame)

def frontMatrix {m : ℕ} (M : Square (m+1)) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
  M.submatrix (front m).symm (front m).symm

/-- The columns selected by the successive lines. -/
def markedFrame (U : Frame n k) : Matrix (Fin (n+k)) (Fin k) ℂ := U.submatrix id Sum.inl

/-- The final orthonormal complement. -/
def remaining (U : Frame n k) : Matrix (Fin (n+k)) (Fin n) ℂ := U.submatrix id Sum.inr

def reduced (M : Square (n+k)) (U : Frame n k) : Square n := (remaining U)ᴴ * M * remaining U

/-- Squared residual after discarding components along earlier columns. -/
def schurEnergy (M : Square (n+k)) (z : Fin k → ℂ) (U : Frame n k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k ⊕ Fin n,
    if i.val ≤ Sum.elim Fin.val (fun _ => k) j then
      ‖(Uᴴ * M * U) j (.inl i) - (if j = .inl i then z i else 0)‖^2 else 0

/-- Ordered Vandermonde factor. -/
def deltaSq (z : Fin k → ℂ) : ℝ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·), ‖z i-z j‖^2

def schurDen (n k : ℕ) : ℝ :=
  π^k * ∏ i ∈ Finset.range k, ((n+i).factorial : ℝ)

end SparseEdge.Bulk
