module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import SparseEdge.Walks.Statistic
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The Perron root

`perronRoot A` is the largest modulus of an eigenvalue of the adjacency matrix A, the spectral radius over the complex
numbers, and

    `perron d A` = √n (perronRoot A/d - 1),

written P_n^(∞) next to the walk statistics. For a matrix of positive size the spectral radius is attained (`exists_perronRoot`).
The nonzero eigenvalues λ of A correspond to the zeros x = d/λ of det(1 - xA/d) (`mem_spectrum_iff`). The
Perron–Frobenius theorem is not used. That the root is itself an eigenvalue, simple and the only one of modulus at least
(1+ε)√d, holds with high probability (`Perron/Outlier`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ}

/-- A real matrix as a complex one. -/
abbrev cx (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofRealHom

/-- **The Perron root**: the spectral radius of the adjacency matrix over the complex numbers. -/
def perronRoot (A : Sample n) : ℝ := (spectralRadius ℂ (cx (adjacency A))).toReal

/-- The Perron root, centered and rescaled: √n(λ/d-1). -/
def perron (d : ℝ) (A : Sample n) : ℝ := √n*(perronRoot A/d-1)

/-- The spectral radius of a matrix is the largest modulus of an eigenvalue. -/
lemma exists_spectralRadius (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ l ∈ spectrum ℂ M, (spectralRadius ℂ M).toReal = ‖l‖ ∧ ∀ m ∈ spectrum ℂ M, ‖m‖ ≤ ‖l‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ne : (spectrum ℂ M).Nonempty := by
    have : 0 < M.charpoly.degree := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn
    obtain ⟨l, hl⟩ := Complex.exists_root this
    exact ⟨l, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hl⟩
  obtain ⟨l, hl, h⟩ := Set.exists_max_image _ (fun l : ℂ => ‖l‖) (Matrix.finite_spectrum M) ne
  refine ⟨l, hl, ?_, h⟩
  have e : spectralRadius ℂ M = ‖l‖₊ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun m hm => ?_) (le_iSup₂_of_le l hl le_rfl)
    exact_mod_cast h m hm
  rw [e]; rfl

/-- The Perron root is the largest modulus of an eigenvalue. -/
lemma exists_perronRoot (hn : 0 < n) (A : Sample n) : ∃ l ∈ spectrum ℂ (cx (adjacency A)), perronRoot A = ‖l‖ ∧
    ∀ m ∈ spectrum ℂ (cx (adjacency A)), ‖m‖ ≤ ‖l‖ := exists_spectralRadius hn _

/-- The number d/x is an eigenvalue of M if and only if det(1-xM/d) = 0. -/
lemma mem_spectrum_iff (M : Matrix (Fin n) (Fin n) ℂ) {d x : ℂ} (hd : d ≠ 0) (hx : x ≠ 0) :
    d/x ∈ spectrum ℂ M ↔ (1-x•(d⁻¹•M)).det = 0 := by
  have e : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (d/x)-M = (d/x)•(1-x•(d⁻¹•M)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_smul, show d/x*x*d⁻¹ = 1 by field_simp, one_smul]
  rw [spectrum.mem_iff, e, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero, not_not, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (div_ne_zero hd hx))

end SparseEdge.Perron
