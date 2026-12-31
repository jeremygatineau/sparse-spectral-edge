module

public import Mathlib.Probability.Moments.Variance
public import SparseEdge.Tools.Mean

@[expose] public section


/-! # The variance of a function with bounded differences

If a change of any one of `n` independent coordinates moves the function `f` by at most `c`, then its
variance is at most `n c²` (`variance_pi_le`). The proof is an induction over the coordinates: given the
first coordinate, the variance in the others is at most `(n-1) c²`, and the conditional mean differs from
the mean by at most `c`. All spaces are finite, so there are no conditions of measurability. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.ProductVariance

variable {E : Type*} [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E] {c : ℝ}

/-- Average over the first coordinate last. -/
private lemma cons_mean {n : ℕ} (μ : Fin (n+1) → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin (n+1) → E) → ℝ) :
    ∫ x, f x ∂Measure.pi μ = ∫ a, ∫ y, f (Fin.cons a y) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  rw [← (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp', integral_prod _ .of_finite]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- Bounded differences in each of `n` independent coordinates give a variance of at most `n c²`. -/
theorem variance_pi_le : ∀ {n : ℕ} (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin n → E) → ℝ),
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ c) → variance f (Measure.pi μ) ≤ n*c^2
  | 0, μ, _, f, _ => by
    rw [show f = fun _ => f default from funext fun x => congrArg f (Subsingleton.elim _ _), variance_eq_integral
      aemeasurable_const]
    simp
  | n+1, μ, _, f, h => by
    set ν := Measure.pi fun i : Fin n => μ i.succ
    set m := ∫ x, f x ∂Measure.pi μ with hm
    let g (a : E) := ∫ y, f (Fin.cons a y) ∂ν
    have near (a) : |g a-m| ≤ c := by
      rw [hm, cons_mean, ← FiniteMean.const (P := μ 0) (g a), ← FiniteMean.sub]
      integrate fun b => (show |g a-g b| ≤ c by
        rw [← FiniteMean.sub]
        integrate fun y => h 0 (Fin.cons a y) (Fin.cons b y) (Fin.cases (by simp) (by simp))
        exact le_rfl)
      exact le_rfl
    have sq (a) : ∫ y, (f (Fin.cons a y)-m)^2 ∂ν = variance (fun y => f (Fin.cons a y)) ν+(g a-m)^2 := by
      rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
      change _ = ∫ y, (f (Fin.cons a y)-g a)^2 ∂ν+_
      mean_simp [show ∀ x y : ℝ, (x-y)^2 = x^2-2*y*x+y^2 by intros; ring]
      change _-2*m*g a+_ = _-2*g a*g a+_+_
      ring
    rw [variance_eq_integral (measurable_of_finite f).aemeasurable, cons_mean]
    integrate fun a => ((sq a).trans_le (add_le_add (variance_pi_le (fun i => μ i.succ) (fun y => f (Fin.cons a y))
      fun i x y e => h i.succ _ _ (Fin.cases (fun _ => rfl) fun j hj => e j fun e' => hj (e' ▸ rfl)))
        (sq_le_sq' (abs_le.1 (near a)).1 (abs_le.1 (near a)).2)))
    push_cast
    linarith

end SparseEdge.ProductVariance
