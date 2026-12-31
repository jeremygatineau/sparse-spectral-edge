module

public import SparseEdge.Ginibre.Moments
public import SparseEdge.Eigen.Pencil

@[expose] public section


/-! # The Ginibre pencil

For |z| = 1, |p| ≤ T/2 and m within distance one of T²/c let L = T√(m/(T+p)), so T²m/L² = T+p, and

    K'_w = L(1+z̄w/T) I_m + √T N,

a pencil Q - l w with Q = L + √T N and l = -z̄L/T (`model_pencil`). For |w| ≤ ρ and large T the conditions of `Window`
hold with a constant that depends only on c and ρ (`model_window`). So the resolvent trace Y_w of K'_w satisfies

    E Y_w³ ≤ C ((1+|p|)^(3/2) + κ)       for all κ ≥ 1, with C = C(c, ρ)                              (`model_third`),

for real and for circular noise, and E Y_w ≤ C κ^(1/3)(1+|p|)^(1/2), E Y_w² ≤ C κ^(2/3)(1+|p|) (`model_low`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

/-- The scalar L = T√(m/(T+p)). -/
def scalar (T p m : ℝ) : ℝ := T*√(m/(T+p))

/-- The coefficient l = -z̄L/T of the pencil. -/
def rate (z : ℂ) (T p m : ℝ) : ℂ := -(conj z*(scalar T p m/T : ℝ))

/-- The factor 1+z̄w/T. -/
def tilt (z : ℂ) (T : ℝ) (w : ℂ) : ℂ := 1+conj z*w/T

/-- The matrix Q of the pencil K'_w = Q - l w. -/
abbrev base {m : ℕ} (N : Noise) (T p : ℝ) (g : Coord N (Fin m) → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  shifted N (scalar T p m) T g

/-- A pencil with a scalar mean has at every point w the same form. -/
lemma shifted_pencil {n : Type*} [Fintype n] [DecidableEq n] (N : Noise) (ζ l w : ℂ) (u : ℝ) (g : Coord N n → ℝ) :
    pencil (shifted N ζ u g) l w = shifted N (ζ-l*w) u g := by
  rw [pencil, shifted, shifted, sub_smul]; abel

lemma level_tilt (z : ℂ) (T p m : ℝ) (w : ℂ) : (scalar T p m : ℂ)-rate z T p m*w = scalar T p m*tilt z T w := by
  rw [tilt, rate]; push_cast; ring

lemma model_pencil (N : Noise) {m : ℕ} (z : ℂ) (T p : ℝ) (w : ℂ) (g : Coord N (Fin m) → ℝ) :
    pencil (base N T p g) (rate z T p m) w = shifted N (scalar T p m*tilt z T w) T g := by
  rw [base, shifted_pencil, level_tilt]

/-- The factor θ = √(1+p/T). -/
def stretch (T p : ℝ) : ℝ := √(1+p/T)

/-- The slope at p = 0 is the slope at p times θ. So the pencil with the slope of p = 0, which is not random, has at w
the matrix that the pencil with the slope of p has at θw. -/
lemma rate_zero {T p : ℝ} (hT : 0 < T) (hp : 0 < T+p) (z : ℂ) (m : ℝ) : rate z T 0 m = stretch T p*rate z T p m := by
  have : scalar T 0 m = stretch T p*scalar T p m := by
    have e : 1+p/T = (T+p)/T := by field_simp
    rw [scalar, scalar, stretch, mul_left_comm, e, ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp; simp
  rw [rate, rate, this]; push_cast; ring

/-- θ is close to one. -/
lemma stretch_near {T p : ℝ} (hT : 0 < T) (hp : |p| ≤ T/2) :
    1/2 ≤ stretch T p ∧ stretch T p ≤ 2 ∧ |stretch T p-1| ≤ |p|/T := by
  have e : |p/T| ≤ 1/2 := by rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]; linarith
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have s0 : 0 ≤ stretch T p := Real.sqrt_nonneg _
  have sq : stretch T p^2 = 1+p/T := Real.sq_sqrt (by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have : (|stretch T p-1|)*(stretch T p+1) = |p|/T := by
    have : p/T = (stretch T p-1)*(stretch T p+1) := by linear_combination -sq
    rw [← abs_of_pos hT, ← abs_div, abs_of_pos hT, this, abs_mul, abs_of_nonneg (add_nonneg s0 zero_le_one)]
  nlinarith [abs_nonneg (stretch T p-1)]

/-- The slope of the pencil at p = 0. -/
def slope (z : ℂ) (T : ℝ) (m : ℕ) : ℂ := rate z T 0 m

/-- The pencil with the slope l₀ at w is the pencil with the slope l at θw. -/
lemma pencil_slope {T p : ℝ} (hT : 0 < T) (hp : 0 < T+p) (z : ℂ) {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (w : ℂ) :
    pencil Q (slope z T m) w = pencil Q (rate z T p m) (stretch T p*w) := by
  rw [slope, rate_zero hT hp, pencil, pencil]; congr 2; ring

lemma stretch_ball {T p ρ : ℝ} (hT : 0 < T) (hp : |p| ≤ T/2) {w : ℂ} (hw : ‖w‖ ≤ ρ) : ‖stretch T p*w‖ ≤ 2*ρ := by
  obtain ⟨a, b, -⟩ := stretch_near hT hp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  gcongr

/-! ### The size conditions -/

/-- The assumptions on the parameters of the model. -/
structure Param (c T p m : ℝ) (z : ℂ) : Prop where
  size : |m-T^2/c| ≤ 1
  small : |p| ≤ T/2
  unit : ‖z‖ = 1

lemma tilt_sub {z w : ℂ} {T ρ : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ ρ) (hT : 0 < T) : ‖tilt z T w-1‖ ≤ ρ/T := by
  rw [tilt, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_conj, hz, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hT.le]
  gcongr

lemma scalar_sq {T p m : ℝ} (hm : 0 ≤ m) (hT : 0 < T+p) : scalar T p m^2 = T^2*m/(T+p) := by
  rw [scalar, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]

/-- The square of L is of order T³. -/
lemma scalar_bounds {c T p m : ℝ} {z : ℂ} (hc : 0 < c) (h : Param c T p m z) (T1 : 1 ≤ T) (Tc : 2*c ≤ T) :
    0 < m ∧ m ≤ 2*T^2/c ∧ T/2 ≤ T+p ∧ T^3 ≤ 3*c*scalar T p m^2 ∧ scalar T p m^2 ≤ 4*T^3/c := by
  obtain ⟨a1, a2⟩ := abs_le.1 h.size
  obtain ⟨b1, b2⟩ := abs_le.1 h.small
  have T0 : 0 < T := by linarith
  have T2 : 2*c ≤ T^2 := by nlinarith
  have q : 2 ≤ T^2/c := by rwa [le_div_iff₀ hc]
  have m1 : T^2/c/2 ≤ m := by linarith
  have m0 : 0 < m := by linarith
  have m2 : m ≤ 2*(T^2/c) := by linarith
  have s0 : 0 < T+p := by linarith
  refine ⟨m0, by rwa [mul_div_assoc], by linarith, ?_, ?_⟩ <;> rw [scalar_sq m0.le s0]
  · rw [mul_div_assoc', le_div_iff₀ s0]
    have e : T^2 = c*(T^2/c) := by field_simp
    have : T^2 ≤ 2*c*m := by rw [e]; nlinarith
    calc T^3*(T+p) ≤ T^3*(3/2*T) := by gcongr; linarith
      _ = 3/2*T^2*T^2 := by ring
      _ ≤ 3/2*T^2*(2*c*m) := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ s0]
    calc T^2*m ≤ T^2*(2*(T^2/c)) := by gcongr
      _ = 4*T^3/c*(T/2) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The size conditions hold for large T. -/
theorem model_window {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (T p m : ℝ) (z w : ℂ), T₀ ≤ T →
    Param c T p m z → ‖w‖ ≤ ρ → tilt z T w ≠ 0 ∧ 0 < scalar T p m ∧ Window C T p (scalar T p m*tilt z T w) m := by
  have c' : 0 ≤ (8+12*ρ)/c := by positivity
  refine ⟨1+6*c+(8+12*ρ)/c, 1+2*c+8*ρ, by linarith, by linarith, fun T p m z w hT h hw => ?_⟩
  set C := 1+6*c+(8+12*ρ)/c
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨m0, m2, s1, low, high⟩ := scalar_bounds hc h T1 (by linarith)
  have s0 : 0 < T+p := by linarith
  have L0 : 0 < scalar T p m := mul_pos T0 (Real.sqrt_pos.2 (div_pos m0 s0))
  have LL := scalar_sq m0.le s0
  have near := tilt_sub h.unit hw T0
  have e8 : ρ/T ≤ 1/8 := by rw [div_le_iff₀ T0]; linarith
  have e0 : 0 ≤ ρ/T := by positivity
  have dist : |‖tilt z T w‖-1| ≤ ρ/T := by
    simpa using (abs_norm_sub_norm_le (tilt z T w) 1).trans near
  obtain ⟨d1, d2⟩ := abs_le.1 dist
  have a0 : 0 < ‖tilt z T w‖ := by linarith
  have sq1 : |‖tilt z T w‖^2-1| ≤ 3*(ρ/T) := by
    rw [show ‖tilt z T w‖^2-1 = (‖tilt z T w‖-1)*(‖tilt z T w‖+1) by ring, abs_mul, mul_comm 3]
    exact mul_le_mul dist (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _) e0
  obtain ⟨q1, q2⟩ := abs_le.1 sq1
  have C8 : 8/c ≤ C := by
    have : 8/c ≤ (8+12*ρ)/c := by gcongr; linarith
    linarith
  set x := ‖tilt z T w‖
  set L := scalar T p m
  have L2 : 0 < L^2 := by positivity
  have T3 : 0 < T^3 := by positivity
  have nζ : ‖(L*tilt z T w : ℂ)‖ = L*x := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg L0.le]
  refine ⟨norm_pos_iff.1 a0, L0, ⟨by linarith, T1, ?_, ?_⟩⟩
  · rw [nζ]
    have g1 : |T*m-L^2| ≤ 4/c*(T^2*|p|) := by
      have : T*m-L^2 = T*m*p/(T+p) := by rw [LL]; field_simp; ring
      rw [this, abs_div, abs_mul, abs_of_pos s0, abs_of_pos (mul_pos T0 m0), div_le_iff₀ s0]
      calc T*m*|p| ≤ T*(2*T^2/c)*|p| := by gcongr
        _ = 4/c*(T^2*|p|)*(T/2) := by ring
        _ ≤ _ := by gcongr
    have g2 : |L^2*(1-x^2)| ≤ 12*ρ/c*T^2 := by
      rw [abs_mul, abs_of_pos L2, abs_sub_comm]
      calc L^2*|x^2-1| ≤ 4*T^3/c*(3*(ρ/T)) := by gcongr
        _ = _ := by field_simp; ring
    calc |T*m-(L*x)^2| = |(T*m-L^2)+L^2*(1-x^2)| := by congr 1; ring
      _ ≤ 4/c*(T^2*|p|)+12*ρ/c*T^2 := (abs_add_le _ _).trans (add_le_add g1 g2)
      _ ≤ (8+12*ρ)/c*(T^2*(1+|p|)) := by
        have : 0 ≤ (T^2*|p|)*(4+12*ρ)/c+8*T^2/c := by positivity
        rw [← sub_nonneg]; refine this.trans_eq ?_; ring
      _ ≤ _ := by gcongr; linarith
  · calc (m:ℝ) ≤ 2*T^2/c := m2
      _ = 2/c*T^2 := by ring
      _ ≤ 8/c*T^2 := by gcongr; norm_num
      _ ≤ _ := by gcongr

/-- The third moment of Y_w for the model. The constant depends only on c and ρ. -/
theorem model_third {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (N : Noise) (ϑ : ℝ) (m : ℕ)
    (T p κ : ℝ) (z w : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → ‖w‖ ≤ ρ → 1 ≤ κ →
      ∫ g, (reg κ (pencil (base N T p g : Matrix (Fin m) (Fin m) ℂ) (rate z T p m) w)/κ)^3 ∂(std (Coord N (Fin m)))
        ≤ C*((1+|p|)^(3/2:ℝ)+κ) := by
  obtain ⟨C, T₀, -, T1, H⟩ := model_window hc hρ
  obtain ⟨D, D1, HD⟩ := third_moment C
  refine ⟨D, T₀, D1, T1, fun N ϑ m T p κ z w hN hT h hw hκ => ?_⟩
  simp only [model_pencil]
  exact HD N ϑ (Fin m) T p κ _ hN (by rw [Fintype.card_fin]; exact (H T p m z w hT h hw).2.2) hκ

/-- The first two moments of Y_w for the model. -/
theorem model_low {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (N : Noise) (ϑ : ℝ) (m : ℕ)
    (T p κ : ℝ) (z w : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → ‖w‖ ≤ ρ → 1 ≤ κ →
      expect N (scalar T p m*tilt z T w) T (fun Q : Matrix (Fin m) (Fin m) ℂ => reg κ Q/κ)
        ≤ C*(κ^(1/3:ℝ)*√(1+|p|)) ∧
      expect N (scalar T p m*tilt z T w) T (fun Q : Matrix (Fin m) (Fin m) ℂ => (reg κ Q/κ)^2)
        ≤ C*(κ^(1/3:ℝ)*√(1+|p|))^2 := by
  obtain ⟨C, T₀, -, T1, H⟩ := model_window hc hρ
  obtain ⟨D, D1, HD⟩ := low_moments C
  exact ⟨D, T₀, D1, T1, fun N ϑ m T p κ z w hN hT h hw hκ =>
    HD N ϑ (Fin m) T p κ _ hN (by rw [Fintype.card_fin]; exact (H T p m z w hT h hw).2.2) hκ⟩

end SparseEdge.Ginibre
