module

public import SparseEdge.Matrix.CenteredList
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Deterministic estimates for the resolvent

Two facts about G(iη) = (H-iη)⁻¹ for a Hermitian H, used on the lists of a vertex.

* `form_spectral`: the form of Im G(iη) at a fixed vector is a positive mixture of η/(λ²+η²). Hence
  the defect q-ηq' of such a form is nonnegative and bounded by the forms at the widths η/√2 and η
  (`half_form`, `defectKernel`).
* `imagBlock_constant`: the Ward identity in the direction of the constant list. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Drift
open SingularValues Green Green.Micro Resolvent

/-! ### Positive forms -/

section spectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The eigenvectors of H diagonalize all resolvents at once. -/
lemma G_spectral (h : H.IsHermitian) {η : ℝ} (he : 0 < η) :
    G H η = Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
      (diagonal fun i => ((h.eigenvalues i : ℂ)-η*Complex.I)⁻¹) := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) h.eigenvectorUnitary
  have s : shift H η = φ (diagonal fun i => (h.eigenvalues i : ℂ)-η*Complex.I) := by
    have : diagonal (fun i => (h.eigenvalues i : ℂ)-η*Complex.I) =
        diagonal (RCLike.ofReal ∘ h.eigenvalues)-((η:ℂ)*Complex.I) • 1 := by
      simp [← diagonal_one, ← diagonal_smul, diagonal_sub]
    rw [this, map_sub, map_smul, map_one, ← h.spectral_theorem, shift]
  have u (i) : ((h.eigenvalues i : ℂ)-η*Complex.I)*((h.eigenvalues i : ℂ)-η*Complex.I)⁻¹ = 1 :=
    mul_inv_cancel₀ fun z => he.ne' (by simpa using congrArg Complex.im z)
  exact Matrix.inv_eq_right_inv (by
    rw [s, ← map_mul, diagonal_mul_diagonal]; simp only [u, diagonal_one, map_one])

/-- The forms of Im G(iη) and Re G(iη)² at a fixed vector, with weights which do not depend on η. -/
theorem form_spectral (h : H.IsHermitian) (v : ι → ℂ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ η, 0 < η →
      (star v ⬝ᵥ G H η *ᵥ v).im = ∑ i, w i*(η/(h.eigenvalues i^2+η^2)) ∧
      (star v ⬝ᵥ (G H η*G H η) *ᵥ v).re =
        ∑ i, w i*((h.eigenvalues i^2-η^2)/(h.eigenvalues i^2+η^2)^2) := by
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  refine ⟨fun i => ‖(Uᴴ *ᵥ v) i‖^2, fun _ => sq_nonneg _, fun η he => ?_⟩
  have e (r : ι → ℂ) : star v ⬝ᵥ Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) h.eigenvectorUnitary (diagonal r) *ᵥ v =
      ∑ i, star ((Uᴴ *ᵥ v) i)*(r i*(Uᴴ *ᵥ v) i) := by
    rw [Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show star v ᵥ* U = star (Uᴴ *ᵥ v) by rw [star_mulVec, conjTranspose_conjTranspose]]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]; rfl
  have pos (i) : h.eigenvalues i^2+η^2 ≠ 0 := by positivity
  have q (z r : ℂ) : star z*(r*z) = ((‖z‖^2 : ℝ) : ℂ)*r := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
  have inv (i) : ((h.eigenvalues i : ℂ)-η*Complex.I)⁻¹ =
      ⟨h.eigenvalues i/(h.eigenvalues i^2+η^2), η/(h.eigenvalues i^2+η^2)⟩ := by
    apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← sq]
  rw [G_spectral h he, ← map_mul, diagonal_mul_diagonal, e, e, Complex.im_sum, Complex.re_sum]
  refine ⟨sum_congr rfl fun i _ => by rw [q, inv, Complex.im_ofReal_mul], sum_congr rfl fun i _ => ?_⟩
  have := pos i
  rw [q, inv, Complex.re_ofReal_mul, Complex.mul_re]
  field_simp

/-- **Half defect.** For q(η) = Im v*G(iη)v the difference q-ηq' is nonnegative and at most 4(√2 q(η/√2)-q(η)).
The derivative is q' = Re v*G(iη)²v. -/
theorem half_form (h : H.IsHermitian) (v : ι → ℂ) {η : ℝ} (he : 0 < η) :
    let q := fun x => (star v ⬝ᵥ G H x *ᵥ v).im
    let q' := (star v ⬝ᵥ (G H η*G H η) *ᵥ v).re
    0 ≤ q η-η*q' ∧ q η-η*q' ≤ 4*(√2*q (η/√2)-q η) := by
  intro q q'
  obtain ⟨w, w0, f⟩ := form_spectral h v
  have pos (i) : 0 < h.eigenvalues i^2+η^2 := by positivity
  have s0 : 0 < √2 := by positivity
  simp only [q, q', (f η he).1, (f η he).2, (f _ (div_pos he s0)).1, mul_sum, ← sum_sub_distrib]
  -- in each eigenvalue the defect is w 2η³/(λ²+η²)²
  have e (i) : w i*(η/(h.eigenvalues i^2+η^2))-η*(w i*((h.eigenvalues i^2-η^2)/(h.eigenvalues i^2+η^2)^2)) =
      w i*(2*η^3/(h.eigenvalues i^2+η^2)^2) := by have := (pos i).ne'; field_simp; ring
  have b (i) : 4*(√2*(w i*(η/√2/(h.eigenvalues i^2+(η/√2)^2)))-w i*(η/(h.eigenvalues i^2+η^2))) =
      w i*(4*(η^3/((2*h.eigenvalues i^2+η^2)*(h.eigenvalues i^2+η^2)))) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp; ring
  simp only [e, b]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (w0 i) (by positivity), sum_le_sum fun i _ => ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (w0 i)
  rw [← mul_div_assoc, div_le_div_iff₀ (by have := pos i; positivity) (by have := pos i; positivity)]
  linarith [mul_pos (pow_pos he 5) (pos i)]

/-- A real list supported on an injective set of coordinates. -/
def spread {n : ℕ} (u : Fin n → ι) (y : Fin n → ℝ) : ι → ℂ := ∑ i, Pi.single (u i) (y i : ℂ)

/-- The form of G at a spread list is the form of its imaginary block. -/
lemma spread_form {n : ℕ} (u : Fin n → ι) (y : Fin n → ℝ) (η : ℝ) :
    (star (spread u y) ⬝ᵥ G H η *ᵥ spread u y).im = ∑ i, ∑ j, y i*y j*imagBlock H η u i j := by
  simp only [spread, star_sum, Pi.star_single, sum_dotProduct, mulVec_sum, dotProduct_sum,
    single_dotProduct, mulVec_single, Complex.im_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [imagBlock]; ring

/-- The kernel dominating the half defect in the noncentered list. -/
def defectKernel {n : ℕ} (H : Matrix ι ι ℂ) (η : ℝ) (u : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 4*(√2*imagBlock H (η/√2) u i j-imagBlock H η u i j)

/-- The form of the kernel is the defect between the two heights. -/
lemma defectKernel_form {n : ℕ} (H : Matrix ι ι ℂ) (η : ℝ) (u : Fin n → ι) (y : Fin n → ℝ) :
    ∑ i, ∑ j, y i*y j*defectKernel H η u i j =
      4*(√2*(star (spread u y) ⬝ᵥ G H (η/√2) *ᵥ spread u y).im-
        (star (spread u y) ⬝ᵥ G H η *ᵥ spread u y).im) := by
  simp only [spread_form, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [defectKernel]; ring

/-- The constant direction, both row and column sums. -/
lemma imagBlock_constant {n : ℕ} (h : H.IsHermitian) {η : ℝ} (he : 0 < η) {u : Fin n → ι}
    (hu : Function.Injective u) :
    η*(∑ i, (∑ j, (imagBlock H η u i j+imagBlock H η u j i))^2) ≤ 4*∑ i, ∑ j, imagBlock H η u i j := by
  let J : Matrix ι Unit ℂ := of fun i _ => spread u (fun _ => 1) i
  have jj : ((Jᴴ*G H η*J) () ()).im = ∑ i, ∑ j, imagBlock H η u i j := by
    have q := spread_form (H := H) u (fun _ => (1:ℝ)) η
    simp only [one_mul] at q
    rw [← q, Matrix.mul_assoc]; rfl
  have c := ward_col h he J ()
  have r := ward_row h he J ()
  rw [jj] at c r
  have cu (i : Fin n) : (G H η*J) (u i) () = ∑ j, G H η (u i) (u j) := by
    change (G H η *ᵥ spread u fun _ => 1) (u i) = _
    simp [spread, mulVec_sum]
  have ru (i : Fin n) : (Jᴴ*G H η) () (u i) = ∑ j, G H η (u j) (u i) := by
    change (star (spread u fun _ => 1) ᵥ* G H η) (u i) = _
    simp [spread, star_sum, sum_vecMul, Pi.star_single]
  have sub (f : ι → ℂ) : ∑ i, ‖f (u i)‖^2 ≤ ∑ i, ‖f i‖^2 :=
    sum_le_sum_of_injOn u hu.injOn (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have p (i : Fin n) : (∑ j, (imagBlock H η u i j+imagBlock H η u j i))^2 ≤
      2*‖(G H η*J) (u i) ()‖^2+2*‖(Jᴴ*G H η) () (u i)‖^2 := by
    have e : ∑ j, (imagBlock H η u i j+imagBlock H η u j i) =
        ((G H η*J) (u i) ()).im+((Jᴴ*G H η) () (u i)).im := by
      rw [cu, ru, Complex.im_sum, Complex.im_sum, sum_add_distrib]; rfl
    have m (z : ℂ) : z.im^2 ≤ ‖z‖^2 := sq_le_sq.2 ((Complex.abs_im_le_norm z).trans (le_abs_self _))
    rw [e]
    exact add_sq_le.trans (by linarith [m ((G H η*J) (u i) ()), m ((Jᴴ*G H η) () (u i))])
  have t := sum_le_sum fun i (_ : i ∈ univ) => p i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at t
  nlinarith [mul_le_mul_of_nonneg_left t he.le, mul_le_mul_of_nonneg_left (sub fun i => (G H η*J) i ()) he.le,
    mul_le_mul_of_nonneg_left (sub fun i => (Jᴴ*G H η) () i) he.le]

end spectral
end SparseEdge.MicroLaw.Drift
