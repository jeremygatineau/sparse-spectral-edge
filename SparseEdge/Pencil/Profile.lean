module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section


/-! # The path between two pencils

The factors of the inverse matrices on the path are p, r for the two pencils and v for a third one, with p² + r² = 1
and p⁴ + r⁴ + v⁴ = 1. The first identity keeps the traces of degree two, the second one those of degree four. The third
pencil is necessary, since p⁴ + r⁴ < 1 inside the path. With D = x⁴ + (1-x)⁴ a smooth choice is

    p = (1-x)²/√D,   r = x²/√D,   v = 2^(1/4) x(1-x)/√D. -/

open Set
noncomputable section
namespace SparseEdge.Pencil

/-- The properties of the path. -/
structure Profile (p r v p' r' v' : ℝ → ℝ) (S : ℝ) : Prop where
  dp : ∀ x, HasDerivAt p (p' x) x
  dr : ∀ x, HasDerivAt r (r' x) x
  dv : ∀ x, HasDerivAt v (v' x) x
  two : ∀ x, p x^2+r x^2 = 1
  four : ∀ x, p x^4+r x^4+v x^4 = 1
  two' : ∀ x, p x*p' x+r x*r' x = 0
  four' : ∀ x, p x^3*p' x+r x^3*r' x+v x^3*v' x = 0
  pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < p x ∧ 0 < r x ∧ 0 < v x
  bound : ∀ x ∈ Ioo (0:ℝ) 1, |p' x| ≤ S ∧ |r' x| ≤ S ∧ |v' x| ≤ S
  start : p 0 = 1 ∧ r 0 = 0 ∧ v 0 = 0
  stop : p 1 = 0 ∧ r 1 = 1 ∧ v 1 = 0

theorem exists_profile : ∃ (p r v p' r' v' : ℝ → ℝ) (S : ℝ), 1 ≤ S ∧ Profile p r v p' r' v' S := by
  let D (x : ℝ) : ℝ := x^4+(1-x)^4
  have D0 (x : ℝ) : 0 < D x := by
    have a : 0 ≤ x^4 := by positivity
    have b : 0 ≤ (1-x)^4 := by positivity
    rcases eq_or_ne x 0 with rfl | h
    · simp [D]
    · have : 0 < x^4 := by positivity
      simp only [D]; linarith
  have cD : ContDiff ℝ 1 fun x => √(D x) := ContDiff.sqrt (by fun_prop) fun x => (D0 x).ne'
  have s0 (x) : 0 < √(D x) := Real.sqrt_pos.2 (D0 x)
  have ss (x) : √(D x)^2 = D x := Real.sq_sqrt (D0 x).le
  have q0 : 0 < √√(2:ℝ) := by positivity
  have qq : √√(2:ℝ)^4 = 2 := by
    rw [show √√(2:ℝ)^4 = (√√(2:ℝ)^2)^2 by ring, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  let p (x : ℝ) : ℝ := (1-x)^2/√(D x)
  let r (x : ℝ) : ℝ := x^2/√(D x)
  let v (x : ℝ) : ℝ := √√2*(x*(1-x))/√(D x)
  have cp : ContDiff ℝ 1 p := ContDiff.div (by fun_prop) cD fun x => (s0 x).ne'
  have cr : ContDiff ℝ 1 r := ContDiff.div (by fun_prop) cD fun x => (s0 x).ne'
  have cv : ContDiff ℝ 1 v := ContDiff.div (by fun_prop) cD fun x => (s0 x).ne'
  have der {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (x) : HasDerivAt f (deriv f x) x :=
    ((h.differentiable (by simp)) x).hasDerivAt
  have bd {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : ∃ S : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |deriv f x| ≤ S :=
    isCompact_Icc.exists_bound_of_continuousOn (h.continuous_deriv (by simp)).continuousOn
  obtain ⟨S₁, h₁⟩ := bd cp
  obtain ⟨S₂, h₂⟩ := bd cr
  obtain ⟨S₃, h₃⟩ := bd cv
  have two (x) : p x^2+r x^2 = 1 := by
    have := (D0 x).ne'
    simp only [p, r, div_pow, ss]; rw [← add_div, div_eq_one_iff_eq this]; simp only [D]; ring
  have four (x) : p x^4+r x^4+v x^4 = 1 := by
    have e : √(D x)^4 = D x^2 := by rw [show √(D x)^4 = (√(D x)^2)^2 by ring, ss]
    have := (D0 x).ne'
    simp only [p, r, v, div_pow, mul_pow, e, qq]; rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
    simp only [D]; ring
  refine ⟨p, r, v, deriv p, deriv r, deriv v, 1+|S₁|+|S₂|+|S₃|, by
    linarith [abs_nonneg S₁, abs_nonneg S₂, abs_nonneg S₃], der cp, der cr, der cv, two, four, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_, by simp [p, r, v, D], by simp [p, r, v, D]⟩
  · have d : HasDerivAt (fun y => p y^2+r y^2) _ x := HasDerivAt.add ((der cp x).pow 2) ((der cr x).pow 2)
    simp only [two] at d
    have := HasDerivAt.unique d (hasDerivAt_const x 1)
    norm_num at this; linarith
  · have d : HasDerivAt (fun y => p y^4+r y^4+v y^4) _ x :=
      HasDerivAt.add (HasDerivAt.add ((der cp x).pow 4) ((der cr x).pow 4)) ((der cv x).pow 4)
    simp only [four] at d
    have := HasDerivAt.unique d (hasDerivAt_const x 1)
    norm_num at this; linarith
  · have a : 0 < 1-x := by linarith [hx.2]
    have b := hx.1
    have c := s0 x
    refine ⟨?_, ?_, ?_⟩ <;> simp only [p, r, v] <;> positivity
  · have m := Ioo_subset_Icc_self hx
    have a := h₁ x m; have b := h₂ x m; have c := h₃ x m
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_abs_self S₁, le_abs_self S₂, le_abs_self S₃, abs_nonneg S₁, abs_nonneg S₂,
      abs_nonneg S₃]

end SparseEdge.Pencil
