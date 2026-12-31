module

public import SparseEdge.Bulk.Projection
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-! # Marginals of a finite projection process -/

noncomputable section
open MeasureTheory Matrix
namespace SparseEdge.Bulk.IsProjectionKernel

variable {K : ℂ → ℂ → ℂ} {r n k : ℕ}

private theorem corr_cast {a b : ℕ} (e : a = b) (z : Fin b → ℂ) :
    corr K (z ∘ Fin.cast e) = corr K z := by
  subst b
  rfl

private theorem corr_append_cons (x : ℂ) (y : Fin n → ℂ) (z : Fin k → ℂ) :
    corr K (Fin.append (Fin.cons x y) z) = corr K (Fin.cons x (Fin.append y z)) := by
  rw [Fin.append_cons, corr_cast]

private theorem corr_append_empty (y : Fin 0 → ℂ) (z : Fin k → ℂ) :
    corr K (Fin.append y z) = corr K z := by
  rw [Fin.append_left_nil y z rfl, corr_cast]

/-- Integrate a block of ordered points, keeping the remaining tuple fixed.
Continuity is required only of the correlations themselves. -/
theorem corr_append (h : IsProjectionKernel K r)
    (hc : ∀ l : ℕ, Continuous (fun z : Fin l → ℂ => corr K z))
    (hp : ∀ {l : ℕ} (z : Fin l → ℂ), 0 ≤ corr K z)
    (hn : n + k ≤ r) (z : Fin k → ℂ) :
    Integrable (fun y : Fin n → ℂ => corr K (Fin.append y z)) ∧
    (∫ y : Fin n → ℂ, corr K (Fin.append y z)) =
      ((r - k).descFactorial n : ℝ) * corr K z := by
  induction n with
  | zero =>
    simp only [corr_append_empty, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℂ)]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    obtain ⟨hi, he⟩ := ih (by omega)
    let f := fun p : ℂ × (Fin n → ℂ) => corr K (Fin.cons p.1 (Fin.append p.2 z))
    let g := fun y : Fin (n+1) → ℂ => corr K (Fin.append y z)
    have hg : Continuous g := (hc _).comp
      ((Fin.continuous_append (n+1) k).comp (continuous_id.prodMk continuous_const))
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm
    have ef : g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm = f := by
      funext p
      simp [g, f, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        corr_append_cons]
    have hf : AEStronglyMeasurable f volume := by
      rw [← ef]
      exact (hg.measurable.comp mp.measurable).aestronglyMeasurable
    have inner (y : Fin n → ℂ) :
        (∫ x : ℂ, f (x, y)) = ((r : ℝ) - ↑(n+k)) * corr K (Fin.append y z) :=
      (h.corr_cons (Fin.append y z)).2
    have hfint : Integrable f volume := by
      refine (integrable_prod_iff' hf).2 ⟨.of_forall fun y => (h.corr_cons (Fin.append y z)).1, ?_⟩
      have norm_eq (x : ℂ) (y : Fin n → ℂ) : ‖f (x, y)‖ = f (x, y) := Real.norm_of_nonneg (hp _)
      simp_rw [norm_eq, inner]
      exact hi.const_mul _
    change Integrable g ∧ (∫ y, g y) = _
    rw [← mp.integrable_comp hg.aestronglyMeasurable, ef, ← mp.integral_comp' g]
    refine ⟨hfint, ?_⟩
    change (∫ p, (g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm) p) = _
    rw [ef]
    refine (integral_prod_symm f hfint).trans ?_
    simp_rw [inner]
    rw [integral_const_mul, he, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : n ≤ r - k), Nat.cast_sub (by omega : k ≤ r), Nat.cast_add]
    ring

/-- The determinant at trace size integrates to the smaller correlation
times the factorial of the number of discarded coordinates. -/
theorem marginal (h : IsProjectionKernel K r)
    (hc : ∀ l : ℕ, Continuous (fun z : Fin l → ℂ => corr K z))
    (hp : ∀ {l : ℕ} (z : Fin l → ℂ), 0 ≤ corr K z)
    (hn : n + k = r) (z : Fin k → ℂ) :
    Integrable (fun y : Fin n → ℂ => corr K (Fin.append y z)) ∧
    (∫ y : Fin n → ℂ, corr K (Fin.append y z)) = (n.factorial : ℝ) * corr K z := by
  simpa only [show r - k = n by omega, Nat.descFactorial_self] using h.corr_append hc hp hn.le z

/-- The ordered density at trace size has mass equal to the factorial. -/
theorem mass (h : IsProjectionKernel K r)
    (hc : ∀ l : ℕ, Continuous (fun z : Fin l → ℂ => corr K z))
    (hp : ∀ {l : ℕ} (z : Fin l → ℂ), 0 ≤ corr K z) :
    Integrable (fun y : Fin r → ℂ => corr K y) ∧
    (∫ y : Fin r → ℂ, corr K y) = (r.factorial : ℝ) := by
  have empty (y : Fin r → ℂ) : corr K (Fin.append y (0 : Fin 0 → ℂ)) = corr K y := by
    rw [Fin.append_right_nil _ _ rfl, corr_cast]
  have unit : corr K (0 : Fin 0 → ℂ) = 1 := by simp [corr]
  simpa only [empty, unit, mul_one] using h.marginal hc hp (Nat.add_zero r) (0 : Fin 0 → ℂ)

end SparseEdge.Bulk.IsProjectionKernel
