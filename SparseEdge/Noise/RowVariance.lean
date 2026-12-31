module

public import SparseEdge.Gauss.Weight
public import SparseEdge.Matrix.Model

@[expose] public section


/-! # Resolvent variance for arbitrary independent complex rows

Conditioning on the first row leaves the same problem with one fewer
independent input. The conditional mean changes by at most one row cost.
No integrability assumption on the entries is needed. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.ProductVariance

variable {E : Type*} [MeasurableSpace E] {c C : ℝ}

private lemma integrate_cons {n : ℕ} (μ : Fin (n+1) → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n+1) → E) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi μ = ∫ a, ∫ y, f (Fin.cons a y) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have mp := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← mp.integral_comp']
  refine (integral_prod _ (mp.integrable_comp_of_integrable hf)).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma bounded_mean {ν : Measure E} [IsProbabilityMeasure ν] {f : E → ℝ}
    (h : ∀ x, |f x| ≤ c) : |∫ x, f x ∂ν| ≤ c := by
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := c) (.of_forall fun x => h x)

private lemma centered {ν : Measure E} [IsProbabilityMeasure ν] {f : E → ℝ}
    (hf : Measurable f) (b : ∀ x, |f x| ≤ C) (m : ℝ) :
    ∫ x, (f x-m)^2 ∂ν = variance f ν + ((∫ x, f x ∂ν)-m)^2 := by
  have s : MemLp (fun x => f x-m) 2 ν := .of_bound (hf.sub_const m).aestronglyMeasurable
    (C+|m|) (.of_forall fun x => (abs_sub _ _).trans (add_le_add_left (b x) _))
  have i : Integrable f ν := .of_bound hf.aestronglyMeasurable C (.of_forall b)
  rw [← variance_sub_const hf.aestronglyMeasurable m, variance_eq_sub s, integral_sub i (integrable_const _)]
  simp [Pi.pow_apply]

/-- Bounded differences under a product of arbitrary probability measures. -/
theorem variance_pi_bounded : ∀ {n : ℕ} (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ c) → variance f (Measure.pi μ) ≤ n*c^2
  | 0, μ, _, f, _, _, _ => by
    rw [show f = fun _ => f default from funext fun x => congrArg f (Subsingleton.elim _ _),
      variance_eq_integral aemeasurable_const]
    simp
  | n+1, μ, _, f, mf, bf, h => by
    let ν := Measure.pi fun i : Fin n => μ i.succ
    let F (a : E) (y : Fin n → E) := f (Fin.cons a y)
    have M (a) : Measurable (F a) := by
      apply mf.comp
      refine Measurable.of_eval fun i => ?_
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using measurable_pi_apply (X := fun _ : Fin n => E) j
    have I (a) : Integrable (F a) ν :=
      .of_bound (M a).aestronglyMeasurable C (.of_forall fun _ => bf _)
    have i : Integrable f (Measure.pi μ) := .of_bound mf.aestronglyMeasurable C (.of_forall bf)
    let m := ∫ x, f x ∂Measure.pi μ
    have near (a) : |(∫ y, F a y ∂ν)-m| ≤ c := by
      have im : Integrable (fun a => ∫ y, F a y ∂ν) (μ 0) := by
        have mp := (measurePreserving_piFinSuccAbove μ 0).symm
        simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, F, ν, Function.comp_def]
          using (mp.integrable_comp_of_integrable i).integral_prod_left
      have e : m = ∫ a, ∫ y, F a y ∂ν ∂μ 0 := integrate_cons μ i
      have g : ∫ _ : E, (∫ y, F a y ∂ν) ∂μ 0 = ∫ y, F a y ∂ν := by simp
      rw [e, ← g, ← integral_sub (integrable_const _) im]
      apply bounded_mean
      intro b
      rw [← integral_sub (I a) (I b)]
      exact bounded_mean fun y => h 0 (Fin.cons a y) (Fin.cons b y) (Fin.cases (by simp) (by simp))
    have i2 : Integrable (fun x => (f x-m)^2) (Measure.pi μ) :=
      (show MemLp (fun x => f x-m) 2 (Measure.pi μ) from .of_bound (mf.sub_const m).aestronglyMeasurable
        (C+|m|) (.of_forall fun x => (abs_sub _ _).trans (add_le_add_left (bf x) _))).integrable_sq
    rw [variance_eq_integral mf.aemeasurable, integrate_cons μ i2]
    refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (integrable_const (((n+1:ℕ):ℝ)*c^2)) (.of_forall fun a => ?_)).trans_eq (by simp)
    refine (centered (ν := ν) (M a) (C := C) (fun _ => bf _) m).trans_le ?_
    have t := variance_pi_bounded (fun i => μ i.succ) (M a) (fun _ => bf _)
      fun i x y e => h i.succ _ _ (Fin.cases (fun _ => rfl) fun j hj => e j fun e' => hj (e' ▸ rfl))
    exact (add_le_add t (sq_le_sq' (abs_le.1 (near a)).1 (abs_le.1 (near a)).2)).trans_eq
      (by push_cast; ring)

end SparseEdge.ProductVariance

namespace SparseEdge.SingularValues
open Resolvent MicroLaw

/-- The normalized resolvent trace has variance at most 1/(n η²)
for any independent complex rows, including dependent entries within each row. -/
theorem variance_complex_rows {η : ℝ} (hη : 0 < η) {n : ℕ}
    (ρ : Fin n → Measure (Fin n → ℂ)) [∀ i, IsProbabilityMeasure (ρ i)] :
    variance (fun x => normTrace n η (Matrix.of x)) (Measure.pi ρ) ≤ 1/(n*η^2) := by
  refine (ProductVariance.variance_pi_bounded (c := 1/(n*η)) (C := n/(n*η)) ρ
    ((measurable_reg (Q := fun x => Matrix.of x) (η := η) fun i j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)).div_const _) ?_ ?_).trans_eq ?_
  · intro x
    rw [abs_div, abs_of_nonneg (reg_nonneg hη _), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*η)]
    exact div_le_div_of_nonneg_right (by simpa using reg_le_card hη (Matrix.of x)) (by positivity)
  · intro k x y h
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*η)]
    exact div_le_div_of_nonneg_right (reg_row hη (k := k) fun i hi => h i hi) (by positivity)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · field_simp

end SparseEdge.SingularValues
