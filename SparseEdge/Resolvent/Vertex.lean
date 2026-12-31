module

public import SparseEdge.Resolvent.Minor
public import SparseEdge.Resolvent.Rank
public import SparseEdge.Tools.Size

@[expose] public section


/-! # The resolvent at one vertex

A vertex `k` of a square matrix `Q` gives two coordinates of the Hermitization `[[0,Q],[Qᴴ,0]]`, one in each
half (`root`). The other coordinates (`keep`) belong to the matrix `deleted k Q` without row and column `k`. The two
columns which connect them to `k` are `incident k Q`. This file is linear algebra for a fixed matrix.

* `vertex_change`: the entries of `res η Q` and of `res η (deleted k Q)` along an injective list differ by at most
  `2/η` in total.
* `res_split`: block inversion. The `2×2` block of the resolvent at `k` is the inverse of the Schur complement
  `schur k Q η` (`root_inverse`), and the other block is the resolvent of `deleted k Q` plus a term of rank two.
* `representation`: the Schur complement has the form `approx w u v = [[-iu,-w],[-w̄,-iv]]` with `u`, `v`
  positive, and `Im Gₖₖ = v/(‖w‖²+uv)`.
* `root_response`: if the Schur complement is close to a matrix `approx z u v` with `u`, `v ≥ η`, then the
  entries at `k` are close to those of the inverse of `approx z u v`. The errors are multiplied by `1/η²`. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace SparseEdge.Green
open Resolvent

/-- The coordinates of the Hermitization: two copies of the vertices. -/
abbrev Copy (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ} {η : ℝ} (k : Fin (n+1)) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)

/-! ### The minor and the Schur complement -/

/-- The two coordinates of the vertex `k`. -/
def root : Fin 2 → Copy (n+1) := ![.inl k, .inr k]

/-- The coordinates of the other vertices. -/
def keep : Copy n → Copy (n+1) := Sum.map k.succAbove k.succAbove

/-- The two columns that connect the vertex `k` to the other vertices. -/
def incident := (herm Q).submatrix (keep k) (root k)

/-- The entries of the Hermitization at the vertex `k`. They contain the loop. -/
def corner : Matrix (Fin 2) (Fin 2) ℂ := !![0, Q k k; conj (Q k k), 0]

/-- The Schur complement of the coordinates without `k`. -/
def schur (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  shift (corner k Q) η-(incident k Q)ᴴ*res η (deleted k Q)*incident k Q

/-- Deleting a vertex changes the entries along injective lists by at most `2/η` in total. -/
theorem vertex_change (he : 0 < η) {α : Type*} (s : Finset α) {u v : α → Copy n} (hu : Function.Injective u)
    (hv : Function.Injective v) :
    ∑ j ∈ s, ‖res η Q (keep k (u j)) (keep k (v j))-res η (deleted k Q) (u j) (v j)‖ ≤ 2/η := by
  have inj := Fin.succAbove_right_injective (p := k)
  let e₁ : Fin n ⊕ Fin (n+1) → Copy (n+1) := Sum.map k.succAbove id
  let e₂ : Copy n → Fin n ⊕ Fin (n+1) := Sum.map id k.succAbove
  have i₁ : Function.Injective e₁ := inj.sumMap Function.injective_id
  have i₂ : Function.Injective e₂ := Function.injective_id.sumMap inj
  have h := (herm_isHermitian Q).submatrix e₁
  have a := deletion_bound s (herm_isHermitian Q) he (.inl k) (i₁.comp (i₂.comp hu)) (i₁.comp (i₂.comp hv))
  have b := deletion_bound s h he (.inr k) (i₂.comp hu) (i₂.comp hv)
  have r₁ := reduced_minor (herm_isHermitian Q) he i₁ (k := .inl k) fun i => by
    rcases i with i | i <;> simp [e₁, Fin.exists_succAbove_eq_iff]
  have r₂ := reduced_minor h he i₂ (k := .inr k) fun i => by
    rcases i with i | i <;> simp [e₂, Fin.exists_succAbove_eq_iff]
  have m : ((herm Q).submatrix e₁ e₁).submatrix e₂ e₂ = herm (deleted k Q) := by
    ext (i | i) (j | j) <;> simp [e₁, e₂, herm]
  rw [m] at r₂
  have e (x : Copy n) : keep k x = e₁ (e₂ x) := by rcases x with x | x <;> rfl
  refine le_trans ?_ ((add_le_add a b).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [e, e, res, res, ← r₂, submatrix_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, show reduced (herm Q) η (.inl k) (e₁ (e₂ (u j))) (e₁ (e₂ (v j))) = _ from
      congrFun (congrFun r₁ _) _]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The two coordinates of `k` first, then the others. -/
def split : Fin 2 ⊕ Copy n ≃ Copy (n+1) := Equiv.ofBijective (Sum.elim (root k) (keep k)) <|
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    rintro (i | i | i) (j | j | j) <;> try fin_cases i <;> try fin_cases j
    all_goals try fin_cases j
    all_goals simp [root, keep, Fin.succAbove_right_injective.eq_iff, Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm],
    by simp; ring⟩

lemma corner_isHermitian : (corner k Q).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [corner]

/-- The Hermitization with the coordinates of `k` first. -/
lemma herm_split : (herm Q).submatrix (split k) (split k) =
    fromBlocks (corner k Q) (incident k Q)ᴴ (incident k Q)ᴴᴴ (herm (deleted k Q)) := by
  rw [conjTranspose_conjTranspose]
  ext (i | i | i) (j | j | j) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂] <;> try fin_cases i
  all_goals try fin_cases j
  all_goals simp [corner, split, incident, root, keep, herm]

/-- **Block inversion**: the resolvent in terms of the minor and the Schur complement at the vertex `k`. -/
theorem res_split (he : 0 < η) :
    let S := schur k Q η
    let D := res η (deleted k Q)
    let J := incident k Q
    IsUnit S.det ∧ (res η Q).submatrix (split k) (split k) =
      fromBlocks S⁻¹ (-(S⁻¹*Jᴴ*D)) (-(D*J*S⁻¹)) (D+D*J*S⁻¹*Jᴴ*D) := by
  have h := G_fromBlocks (V := (incident k Q)ᴴ) (corner_isHermitian k Q) (herm_isHermitian (deleted k Q)) he
  rw [← herm_split, G_submatrix, conjTranspose_conjTranspose] at h
  exact h

/-- The block of the resolvent at a vertex is the inverse of the Schur complement. -/
theorem root_inverse (he : 0 < η) : (res η Q).submatrix (root k) (root k) = (schur k Q η)⁻¹ :=
  congrArg toBlocks₁₁ (res_split k Q he).2

/-! ### The form of the Schur complement -/

/-- The form of a Schur complement at one vertex: shift `z` and inputs `u`, `v`. -/
def approx (z : ℂ) (U V : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(U:ℂ)*Complex.I, -z; -conj z, -(V:ℂ)*Complex.I]

private lemma approx_det (z : ℂ) (u v : ℝ) : (approx z u v).det = -((‖z‖^2+u*v : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [approx, Complex.mul_conj']
  linear_combination (u:ℂ)*v*Complex.I_sq

private lemma approx_unit {z : ℂ} {u v : ℝ} (h : 0 < u*v) : IsUnit (approx z u v).det := by
  rw [approx_det, isUnit_iff_ne_zero, neg_ne_zero, Complex.ofReal_ne_zero]
  positivity

/-- The inverse has the same form. -/
theorem approx_inv (z : ℂ) (u v : ℝ) :
    let a := ‖z‖^2+u*v
    (approx z u v)⁻¹ = approx (z / (a:ℂ)) (-v/a) (-u/a) := by
  intro a
  rw [Matrix.inv_def, show _ = -(a:ℂ) from approx_det z u v, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [approx, div_eq_mul_inv] <;> ring

/-- The Schur complement has positive inputs, and they determine the diagonal entry at the vertex. -/
theorem representation (he : 0 < η) :
    ∃ w : ℂ, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ schur k Q η = approx w u v ∧
      imagDiag η Q k = v/(‖w‖^2 + u*v) := by
  set D := res η Q with hD
  set x := imagDiag η Q k
  set y := (D (.inr k) (.inr k)).im
  have hx : 0 < x := diagonal_pos (herm_isHermitian Q) he (.inl k)
  have hy : 0 < y := diagonal_pos (herm_isHermitian Q) he _
  set z := -D (.inl k) (.inr k)
  have sym : D (.inr k) (.inl k) = conj (D (.inl k) (.inr k)) := by simpa using (res_conj he Q (.inl k) (.inr k)).symm
  have e : (schur k Q η)⁻¹ = approx z (-x) (-y) := by
    rw [← root_inverse k Q he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [root, approx, z]
    · exact res_diag he Q (.inl k)
    · rfl
    · exact sym
    · exact res_diag he Q (.inr k)
  have unit : IsUnit (approx z (-x) (-y)).det := approx_unit (by simpa using mul_pos hx hy)
  have r := congrArg Inv.inv e
  rw [nonsing_inv_nonsing_inv _ (isUnit_nonsing_inv_det_iff.1 (e ▸ unit)), approx_inv, neg_mul_neg] at r
  have ha : 0 < ‖z‖^2+x*y := by positivity
  set a := ‖z‖^2+x*y with e
  refine ⟨_, y/a, x/a, by positivity, by positivity, by simpa only [neg_neg] using r, ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  field_simp
  exact e.trans (by ring)

variable {k Q} {u v : ℝ} {z : ℂ}

/-- The entries at a vertex, if the Schur complement is close to `approx z u v`. -/
theorem root_response (he : 0 < η) (hu : η ≤ u) (hv : η ≤ v) :
    let Z := (∑ i, ∑ j, ‖(schur k Q η-approx z u v) i j‖)/η^2
    |imagDiag η Q k-v/(‖z‖^2+u*v)| ≤ Z ∧
      |-(conj z*res η Q (.inl k) (.inr k)).re-‖z‖^2/(‖z‖^2+u*v)| ≤ ‖z‖*Z := by
  intro Z
  have up := he.trans_le hu
  have vp := he.trans_le hv
  have tp : 0 < ‖z‖^2+u*v := by positivity
  set S := schur k Q η
  have su : IsUnit S.det := (res_split k Q he).1
  have sb (i l) : ‖S⁻¹ i l‖ ≤ 1/η := by
    rw [← root_inverse k _ he]
    exact entry_bound (herm_isHermitian _) he _ _
  have rb (l j) : ‖(approx z u v)⁻¹ l j‖ ≤ 1/η := by
    have a : v/(‖z‖^2+u*v) ≤ 1/η := (div_le_div_iff₀ tp he).mpr (by nlinarith [sq_nonneg ‖z‖])
    have b : u/(‖z‖^2+u*v) ≤ 1/η := (div_le_div_iff₀ tp he).mpr (by nlinarith [sq_nonneg ‖z‖])
    have c : ‖z‖/(‖z‖^2+u*v) ≤ 1/η := (div_le_div_iff₀ tp he).mpr (by
      nlinarith [mul_le_mul hu hv he.le up.le, sq_nonneg (η-‖z‖)])
    rw [approx_inv]
    simp only [one_div] at a b c ⊢
    fin_cases l <;> fin_cases j <;>
      simp [approx, -Complex.ofReal_add, abs_of_pos tp, abs_of_pos up, abs_of_pos vp, a, b, c]
  have h (i j) : ‖(S⁻¹-(approx z u v)⁻¹) i j‖ ≤ Z := by
    rw [show S⁻¹-(approx z u v)⁻¹ = S⁻¹*(approx z u v-S)*(approx z u v)⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ (approx_unit (mul_pos up vp)),
        nonsing_inv_mul _ su, Matrix.mul_one, Matrix.one_mul], ← neg_sub S]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Z]
    size [sb i 0, sb i 1, rb 0 j, rb 1 j, le_refl ‖(S-approx z u v) _ _‖]
    exact le_of_eq (by field_simp; ring)
  rw [approx_inv, ← root_inverse k _ he] at h
  constructor
  · have p := (Complex.abs_im_le_norm _).trans (h 0 0)
    simp only [Matrix.sub_apply, submatrix_apply] at p
    simp [root, approx, neg_div] at p
    norm_cast at p
  · have p := (Complex.abs_re_le_norm _).trans (Size.norm_mul (Complex.norm_conj z).le (h 0 1))
    rw [← abs_neg]
    convert p using 2
    simp only [root, submatrix_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, approx, of_apply,
      Matrix.cons_val_fin_one, mul_sub, mul_neg, ← mul_div_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    ring

end SparseEdge.Green
