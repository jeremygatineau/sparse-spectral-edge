module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section


/-! # Complex affine substitutions for product Lebesgue measure

Restriction of scalars gives the squared modulus of the complex determinant.
For rectangular arrays the determinant on the product repeats one factor
per row or column, independently of the translation.
-/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal

namespace SparseEdge.Bulk

private theorem lintegral_complex_affine {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : E →ₗ[ℂ] E) (b : E) (hL : L.det ≠ 0) {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ENNReal.ofReal (‖L.det‖ ^ 2) * ∫⁻ x, F (L x + b) := by
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let T := L.restrictScalars ℝ
  have hd : T.det = ‖L.det‖ ^ 2 := by
    simp [T, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have hp : 0 < ‖L.det‖ ^ 2 := pow_pos (norm_pos_iff.mpr hL) _
  have ht : T.det ≠ 0 := hd.symm ▸ hp.ne'
  have hm : Measurable (fun x => F (x + b)) := hF.comp (measurable_id.add_const b)
  change _ = _ * ∫⁻ x, F (T x + b)
  rw [← lintegral_map hm T.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume ht, hd, abs_inv,
    abs_of_pos hp, ENNReal.ofReal_inv_of_pos hp, lintegral_smul_measure,
    smul_eq_mul, lintegral_add_right_eq_self,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Affine substitution on a complex vector. -/
theorem lintegral_mulVec_add (A : Matrix ι ι ℂ) (b : ι → ℂ) (hA : A.det ≠ 0)
    {F : (ι → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ENNReal.ofReal (‖A.det‖ ^ 2) * ∫⁻ x, F (A *ᵥ x + b) := by
  simpa only [LinearMap.det_toLin', toLin'_apply] using
    lintegral_complex_affine (toLin' A) b (by rwa [LinearMap.det_toLin']) hF

private def repeatedMap (κ : Type) (A : Matrix ι ι ℂ) :
    (κ → ι → ℂ) →ₗ[ℂ] (κ → ι → ℂ) :=
  LinearMap.pi fun i => (toLin' A).comp (LinearMap.proj i)

private theorem det_repeatedMap (A : Matrix ι ι ℂ) :
    (repeatedMap κ A).det = A.det ^ Fintype.card κ := by
  unfold repeatedMap
  rw [LinearMap.det_pi (fun _ : κ => toLin' A)]
  simp [LinearMap.det_toLin']

private def swapAxes (ι κ : Type) : (κ → ι → ℂ) ≃ₗ[ℂ] (ι → κ → ℂ) where
  toEquiv := Equiv.piComm (fun _ _ => ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jacobian_pow (z : ℂ) (n : ℕ) :
    ENNReal.ofReal (‖z ^ n‖ ^ 2) = ENNReal.ofReal (‖z‖ ^ 2) ^ n := by
  rw [norm_pow, ← pow_mul, Nat.mul_comm, pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]

/-- Right multiplication and translation of an array of complex rows. -/
theorem lintegral_rows_add (A : Matrix ι ι ℂ) (shift : κ → ι → ℂ) (hA : A.det ≠ 0)
    {F : (κ → ι → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ B, F B) = ENNReal.ofReal (‖A.det‖ ^ 2) ^ Fintype.card κ *
      ∫⁻ B : κ → ι → ℂ, F (fun i => (B i ᵥ* A) + shift i) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (κ → ι → ℂ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : κ => (volume : Measure (ι → ℂ)))
  have hd : (repeatedMap κ Aᵀ).det = A.det ^ Fintype.card κ := by
    rw [det_repeatedMap, det_transpose]
  have h := lintegral_complex_affine (repeatedMap κ Aᵀ) shift
    (by rw [hd]; exact pow_ne_zero _ hA) hF
  rw [hd, jacobian_pow] at h
  simp_rw [← mulVec_transpose]
  exact h

/-- Left multiplication and translation of an array of complex columns. -/
theorem lintegral_cols_add (A : Matrix ι ι ℂ) (shift : ι → κ → ℂ) (hA : A.det ≠ 0)
    {F : (ι → κ → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ B, F B) = ENNReal.ofReal (‖A.det‖ ^ 2) ^ Fintype.card κ *
      ∫⁻ B : ι → κ → ℂ, F (fun i j => (A * Matrix.of B) i j + shift i j) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ι → κ → ℂ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : ι => (volume : Measure (κ → ℂ)))
  let e := swapAxes ι κ
  let L := e.toLinearMap ∘ₗ repeatedMap κ A ∘ₗ e.symm.toLinearMap
  have hd : L.det = A.det ^ Fintype.card κ := by
    exact (LinearMap.det_conj (repeatedMap κ A) e).trans (det_repeatedMap A)
  have h := lintegral_complex_affine L shift (by rw [hd]; exact pow_ne_zero _ hA) hF
  rw [hd, jacobian_pow] at h
  exact h

end SparseEdge.Bulk
