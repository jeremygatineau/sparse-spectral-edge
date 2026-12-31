module

public import SparseEdge.Noise.FlowTotal
public import SparseEdge.Noise.Tests
public import SparseEdge.Walks.ReplacePoly

@[expose] public section


/-! # Functions of a polynomial as weights

`poly_weight`: for a flat function `g` and a polynomial with fixed coefficients the weight `g (poly c (P s) A)` satisfies
the conditions of `Noise/FlowTotal`. The polynomial itself has no drift. So by Taylor's formula the drift of the weight
is at most of the order of the squares of the jumps, whose sum is controlled by the degree and the second moment. -/
open Finset Function
open scoped ContDiff
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Replace

/-- The bounds of a function of one variable which enter the replacement. -/
structure Smooth (g : ℝ → ℝ) (C : ℝ) : Prop where
  diff : Differentiable ℝ g
  size : ∀ x, |g x| ≤ C
  lip : ∀ x y, |g y-g x| ≤ C*|y-x|
  taylor : ∀ x y, |g y-g x-deriv g x*(y-x)| ≤ C*(y-x)^2

lemma smooth_of_flat {g : ℝ → ℝ} (hg : Flat g) : ∃ C, Smooth g C := by
  obtain ⟨A, hA⟩ := hg.2 0
  obtain ⟨B, hB⟩ := hg.2 1
  obtain ⟨D, hD⟩ := hg.2 2
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨A+B+D, hg.1.differentiable (by simp), fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · have := hA x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; linarith
  · have t := taylor_line hg.1 0 hB x (y-x)
    simp only [zero_add, range_one, sum_singleton, term_zero, add_sub_cancel, pow_one, Real.norm_eq_abs] at t
    exact t.trans (by gcongr; linarith)
  · have t := taylor_line hg.1 1 hD x (y-x)
    have e : term g 1 x (y-x) = deriv g x*(y-x) := by
      simp [term, iteratedFDeriv_one_apply, mul_comm]
    rw [sum_range_succ, range_one, sum_singleton, term_zero, e, add_sub_cancel, Real.norm_eq_abs, sq_abs, ← sub_sub] at t
    exact t.trans (by gcongr; linarith)

lemma Smooth.nonneg {g : ℝ → ℝ} {C : ℝ} (h : Smooth g C) : 0 ≤ C := (abs_nonneg _).trans (h.size 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A function of a polynomial with fixed coefficients is an admissible weight.** Its error is controlled by the
degree `K` and a bound `M` for the second moment. -/
theorem poly_weight {g : ℝ → ℝ} {C : ℝ} (hg : Smooth g C) {c : Finset ι → ℝ} {K : ℕ} (hc : ∀ B, K < #B → c B = 0)
    {P γ : ℝ → ℝ} {T r M : ℝ} (hr : 0 ≤ r) (cont : Continuous P) (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ γ s = P s*(1-P s)*r)
    (square : ∀ s ∈ Set.Ioo 0 T, avg (P s) (fun A => poly c (P s) A^2) ≤ M) :
    Weight P γ T C ((C+C^2)*(r*(K*M))) (fun s A => g (poly c (P s) A))
      fun s A => _root_.deriv g (poly c (P s) A)*(γ s*∑ k, poly (cut k c) (P s) A) := by
  have C0 := hg.nonneg
  -- the sum of the squares of the jumps
  have jumps {s : ℝ} (hs : s ∈ Set.Ioo 0 T) : 0 ≤ γ s ∧
      0 ≤ γ s*avg (P s) (fun A => ∑ k, poly (cut k c) (P s) A^2) ∧
      γ s*avg (P s) (fun A => ∑ k, poly (cut k c) (P s) A^2) ≤ r*(K*M) := by
    obtain ⟨p0, p1, e⟩ := range s hs
    have g0 : 0 ≤ γ s := by rw [e]; exact mul_nonneg (mul_nonneg p0 (sub_nonneg.2 p1)) hr
    refine ⟨g0, mul_nonneg g0 (avg_nonneg p0 p1 fun A => sum_nonneg fun k _ => sq_nonneg _), ?_⟩
    have h := (cut_sq hc p0 p1).trans (mul_le_mul_of_nonneg_left (square s hs) K.cast_nonneg)
    rw [e]
    calc _ = r*(P s*(1-P s)*avg (P s) fun A => ∑ k, poly (cut k c) (P s) A^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hr
  refine ⟨fun s A => hg.size _, fun A => ?_, fun s hs A => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · refine (hg.diff.continuous.comp ?_).continuousOn
    unfold poly mono; fun_prop
  · exact (hg.diff _).hasDerivAt.comp s (poly_deriv c A (deriv s hs))
  · obtain ⟨p0, p1, -⟩ := range s hs
    obtain ⟨g0, j0, j1⟩ := jumps hs
    refine (avg_mono p0 p1 (g := fun A => C*(γ s*∑ k, poly (cut k c) (P s) A^2)) fun A => ?_).trans ?_
    · rw [show _root_.deriv g (poly c (P s) A)*(γ s*∑ k, poly (cut k c) (P s) A)
          -γ s*∑ k, across (fun A => g (poly c (P s) A)) k A =
          γ s*∑ k, (_root_.deriv g (poly c (P s) A)*poly (cut k c) (P s) A-across (fun A => g (poly c (P s) A)) k A) by
        rw [sum_sub_distrib, ← mul_sum]; ring, abs_mul, abs_of_nonneg g0, mul_left_comm, mul_sum _ _ C]
      gcongr
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [← poly_across c k A]
      cases b : A k
      · have t := hg.taylor (poly c (P s) A) (poly c (P s) (update A k true))
        have e0 : update A k false = A := by rw [← b, update_eq_self]
        rw [abs_sub_comm]
        simpa only [across, e0] using t
      · have t := hg.taylor (poly c (P s) A) (poly c (P s) (update A k false))
        have e1 : update A k true = A := by rw [← b, update_eq_self]
        simp only [across, e1]
        convert t using 1
        · congr 1; ring
        · ring
    · rw [avg_mul, avg_mul]
      calc _ ≤ C*(r*(K*M)) := mul_le_mul_of_nonneg_left j1 C0
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C)) (j0.trans j1)
  · obtain ⟨p0, p1, -⟩ := range s hs
    obtain ⟨g0, j0, j1⟩ := jumps hs
    calc _ ≤ γ s*avg (P s) (fun A => C^2*∑ k, poly (cut k c) (P s) A^2) := by
          refine mul_le_mul_of_nonneg_left (avg_mono p0 p1 fun A => ?_) g0
          rw [mul_sum]
          refine sum_le_sum fun k _ => ?_
          rw [← poly_across c k A, ← sq_abs, ← sq_abs (across (poly c (P s)) k A), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg.lip _ _) 2
      _ = C^2*(γ s*avg (P s) fun A => ∑ k, poly (cut k c) (P s) A^2) := by rw [avg_mul]; ring
      _ ≤ C^2*(r*(K*M)) := mul_le_mul_of_nonneg_left j1 (sq_nonneg C)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C0) (j0.trans j1)

end SparseEdge.Walks
