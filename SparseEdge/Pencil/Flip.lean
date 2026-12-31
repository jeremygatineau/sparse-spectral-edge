module

public import SparseEdge.Pencil.Noise

@[expose] public section


/-! # Families that are closed under conjugation

Real noise has a second contraction, which transposes a word. Suppose that a map σ of the indices satisfies
Δ_σ(q) = conj Δ_q and κ_σ(q) = κ_q. For real noise N the matrices K_q = Δ_q + √T N then have the same property, and the
resolvents satisfy (M_q)ᵀ = M_σ(q). So the transpose of a word is the word `flip`, with the letters in the opposite
order and σ applied to each index (`ev_flip`). Its degree is the same.

`Symmetry N t σ κ` says that the entries g of the noise have E g² = t, and that they are real and σ keeps the widths if
t ≠ 0. `Closed t σ Δ` says that Δ_σ(q) = conj Δ_q if t ≠ 0. For circular noise t = 0, and there is no condition. The map
σ need not be an involution. The new terms of one integration by parts are listed in `extra`. They contain no new
trace. -/

open Matrix Finset
open scoped ContDiff ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} {n : Type*} [Fintype n] [DecidableEq n]

/-- The word of the transposed matrix. -/
def flip (σ : ι → ι) : Word ι → Word ι
  | [] => []
  | .M q :: w => flip σ w++[.M (σ q)]
  | .P b :: w => flip σ w++[.P b]

@[simp] lemma deg_flip (σ : ι → ι) (w : Word ι) : deg (flip σ w) = deg w := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [flip, ih]

lemma ev_flip {σ : ι → ι} {A : ι → Big n} (h : ∀ q, (A q)ᵀ = A (σ q)) (w : Word ι) : ev A (flip σ w) = (ev A w)ᵀ := by
  induction w with
  | nil => simp [flip]
  | cons l w ih => cases l <;> simp [flip, ih, h, half, transpose_mul]

/-- The entries g of the noise have E g² = t. If t ≠ 0, they are real and σ keeps the widths. -/
structure Symmetry (N : Noise) (t : ℝ) (σ : ι → ι) (κ : ι → ℝ) : Prop where
  square : ∑ a, N.e a^2 = t
  entries : t ≠ 0 → ∀ a, conj (N.e a) = N.e a
  width : t ≠ 0 → ∀ q, κ (σ q) = κ q

/-- The family Δ is closed under conjugation if t ≠ 0. -/
def Closed (t : ℝ) (σ : ι → ι) (Δ : ι → Matrix n n ℂ) : Prop := t ≠ 0 → ∀ q, Δ (σ q) = (Δ q).map conj

/-- Circular noise. -/
lemma Symmetry.circular {N : Noise} (h : ∑ a, N.e a^2 = 0) (κ : ι → ℝ) : Symmetry N 0 id κ :=
  ⟨by simpa using h, fun h => (h rfl).elim, fun h => (h rfl).elim⟩

lemma closed_zero (σ : ι → ι) (Δ : ι → Matrix n n ℂ) : Closed 0 σ Δ := fun h => (h rfl).elim

/-- Real noise. -/
lemma Symmetry.real {σ : ι → ι} {κ : ι → ℝ} (h : ∀ q, κ (σ q) = κ q) : Symmetry realNoise 1 σ κ :=
  ⟨by change ∑ a : Fin 1, realNoise.e a^2 = _; simp [realNoise], fun _ a => by simp [realNoise], fun _ => h⟩

/-- The resolvent of the conjugate matrix is the transposed resolvent. -/
lemma res_conj (η : ℝ) (Q : Matrix n n ℂ) : res η (Q.map conj) = (res η Q)ᵀ := by
  have : shift (herm (Q.map conj)) η = (shift (herm Q) η)ᵀ := by
    ext (i | i) (j | j) <;> simp [shift, herm, Matrix.one_apply, eq_comm]
  rw [res, res, G, G, this, transpose_nonsing_inv]

variable [Fintype ι] [DecidableEq ι]

/-- The additional terms after one integration by parts for real noise. -/
def extra (σ : ι → ι) (κ : ι → ℝ) (s : Scal ι) (w : Word ι) : List (Scal ι × Word ι) :=
  (splits w).flatMap (fun p => [(s, .P false :: flip σ p.1++.P true :: p.2),
      (s, .P true :: flip σ p.1++.P false :: p.2)])
    ++ (s.d κ).flatMap fun p => [(p.1, .P false :: flip σ p.2++.P true :: w),
      (p.1, .P true :: flip σ p.2++.P false :: w)]

lemma extra_good (σ : ι → ι) (κ : ι → ℝ) {s : Scal ι} (hs : s.Good) {w : Word ι} {p : Scal ι × Word ι}
    (hp : p ∈ extra σ κ s w) : p.1.Good ∧ 0 < deg p.2 := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
  · have := splits_deg hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨hs, by simp; omega⟩
  · have := s.d_good κ hs hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨this.1, by simp; omega⟩

end SparseEdge.Pencil
