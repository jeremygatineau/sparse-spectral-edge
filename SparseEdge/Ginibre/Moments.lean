module

public import SparseEdge.Ginibre.Cubic

@[expose] public section


/-! # The third moment

Let Q = ζ + √T N with real or circular standard Gaussian noise of size m, and Y = R/κ with R = `reg κ Q`. If

    |Tm - |ζ|²| ≤ C T²(1+|p|),      m ≤ C T²                                                                (`Window`)

then E Y³ ≤ D ((1+|p|)^(3/2) + κ) for all widths κ ≥ 1, where D depends only on C (`third_moment`). This is `cubic`
for the matrix Q/κ, whose width is one. By convexity E Y ≤ D κ^(1/3) (1+|p|)^(1/2) and E Y² ≤ D κ^(2/3) (1+|p|)
(`low_moments`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise} {ϑ : ℝ} (Q : Matrix n n ℂ)

section expect
variable {ζ : ℂ} {u : ℝ} {f h : Matrix n n ℂ → ℝ}

lemma expect_mono (hf : Nice f) (hh : Nice h) (le : ∀ Q, f Q ≤ h Q) : expect N ζ u f ≤ expect N ζ u h :=
  integral_mono (nice_integrable hf N ζ u) (nice_integrable hh N ζ u) fun _ => le _

lemma expect_add (hf : Nice f) (hh : Nice h) : expect N ζ u (fun Q => f Q+h Q) = expect N ζ u f+expect N ζ u h :=
  integral_add (nice_integrable hf N ζ u) (nice_integrable hh N ζ u)

lemma expect_mul (c : ℝ) : expect N ζ u (fun Q => c*f Q) = c*expect N ζ u f := integral_const_mul _ _

lemma expect_const (c : ℝ) : expect N ζ u (fun _ : Matrix n n ℂ => c) = c := by simp [expect]

end expect

lemma nice_pow {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Nice f) (k : ℕ) : Nice fun x => f x^k := by
  induction k with
  | zero => simpa using nice_const (1:ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-! ### Scaling -/

section scale
variable {κ : ℝ} (hκ : 0 < κ)
include hκ

lemma KK_scale : KK (κ⁻¹ • Q) = κ^2 • K κ Q := by
  refine inv_eq_right_inv ?_
  have e : gram 1 (κ⁻¹ • Q) = (κ^2)⁻¹ • gram κ Q := by
    have a : (κ⁻¹ • Q)ᴴ*(κ⁻¹ • Q) = (κ^2)⁻¹ • (Qᴴ*Q) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; simp; ring
    rw [Resolvent.gram, Resolvent.gram, a, smul_add, Complex.coe_smul, Complex.coe_smul, smul_smul,
      inv_mul_cancel₀ (by positivity), one_pow]
  rw [e, Matrix.smul_mul, Matrix.mul_smul, gram_K hκ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma kk_scale : kk (κ⁻¹ • Q) 1 = reg κ Q := by
  rw [kk, pow_one, KK_scale Q hκ, reg_trace hκ, trace_smul, Complex.smul_re, smul_eq_mul]

lemma shifted_scale (N : Noise) (ζ : ℂ) (T : ℝ) (g : Coord N n → ℝ) :
    shifted N (ζ/κ) (T/κ^2) g = κ⁻¹ • (shifted N ζ T g : Matrix n n ℂ) := by
  have e : ζ/κ = ((κ⁻¹ : ℝ):ℂ)*ζ := by push_cast; ring
  rw [shifted, shifted, smul_add, smul_smul, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le, e, ← smul_smul,
    Complex.coe_smul]
  congr 2; ring

lemma expect_scale (ζ : ℂ) (T : ℝ) (f : Matrix n n ℂ → ℝ) :
    expect N (ζ/κ) (T/κ^2) f = expect N ζ T fun Q => f (κ⁻¹ • Q) := by
  simp only [expect, shifted_scale hκ]

lemma nice_width : Nice fun Q : Matrix n n ℂ => reg κ Q/κ := by
  have : Nice fun Q : Matrix n n ℂ => κ⁻¹*kk (κ⁻¹ • Q) 1 := (nice_const _).mul (nice_y.comp (by fun_prop))
  simp only [kk_scale _ hκ] at this
  simpa only [div_eq_inv_mul] using this

lemma width_nonneg : 0 ≤ reg κ Q/κ := div_nonneg (reg_nonneg hκ Q) hκ.le

end scale

/-! ### The bound -/

/-- The size conditions on the shift ζ, the variance T and the size m. -/
structure Window (C T p : ℝ) (ζ : ℂ) (m : ℝ) : Prop where
  C1 : 1 ≤ C
  T1 : 1 ≤ T
  gap : |T*m-‖ζ‖^2| ≤ C*(T^2*(1+|p|))
  size : m ≤ C*T^2

lemma cube_real {C P T κ m Z Y : ℝ} (C0 : 0 < C) (P1 : 1 ≤ P) (T1 : 1 ≤ T) (hκ : 1 ≤ κ) (Y0 : 0 ≤ Y)
    (gap : T*m-Z^2 ≤ C*(T^2*P)) (size : m ≤ C*T^2) :
    m+(T/κ^2*m-(Z/κ)^2)*(κ*Y)+(3*(T/κ^2)*(κ*Y)+4*(T/κ^2)^2*(κ*Y)^2+3*(T/κ^2)^2*(κ*Y))-(T/κ^2)^2*(κ*Y)^3
      ≤ T^2/κ*(C*κ+2*(C*P+6)^(3/2:ℝ)+1024+-(1/2)*Y^3) := by
  have T0 : 0 < T := by linarith
  have k0 : 0 < κ := by linarith
  set x := C*P+6
  have x0 : 0 < x := by positivity
  have e : m+(T/κ^2*m-(Z/κ)^2)*(κ*Y)+(3*(T/κ^2)*(κ*Y)+4*(T/κ^2)^2*(κ*Y)^2+3*(T/κ^2)^2*(κ*Y))-(T/κ^2)^2*(κ*Y)^3
      = T^2/κ*(m*κ/T^2+(T*m-Z^2)/T^2*Y+3*Y/T+4*Y^2/κ+3*Y/κ^2-Y^3) := by field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a1 : m*κ/T^2 ≤ C*κ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have a2 : (T*m-Z^2)/T^2*Y ≤ C*P*Y := by
    refine mul_le_mul_of_nonneg_right ?_ Y0
    rw [div_le_iff₀ (by positivity)]; linarith
  have a3 : 3*Y/T ≤ 3*Y := div_le_self (by positivity) T1
  have a4 : 4*Y^2/κ ≤ 4*Y^2 := div_le_self (by positivity) hκ
  have a5 : 3*Y/κ^2 ≤ 3*Y := div_le_self (by positivity) (one_le_pow₀ hκ)
  have b1 : 4*Y^2 ≤ Y^3/4+1024 := by
    rcases le_total Y 16 with h | h
    · nlinarith [pow_nonneg Y0 3]
    · nlinarith [mul_nonneg (sq_nonneg Y) (sub_nonneg.2 h)]
  have b2 : x*Y ≤ Y^3/4+2*x^(3/2:ℝ) := by
    have r : x^(3/2:ℝ) = x*√x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' x0.le (by norm_num)]; norm_num
    have q := Real.sq_sqrt x0.le
    have q0 := Real.sqrt_nonneg x
    rw [r]
    rcases le_total Y (2*√x) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h x0.le, pow_nonneg Y0 3]
    · have : 4*x ≤ Y^2 := by nlinarith
      nlinarith [mul_nonneg Y0 (sub_nonneg.2 this), mul_nonneg x0.le q0]
  have : x*Y = C*P*Y+6*Y := by simp only [x]; ring
  linarith

/-- The third moment of Y = R/κ, for real and for circular noise, uniformly in the width κ ≥ 1. -/
theorem third_moment (C : ℝ) : ∃ D, 1 ≤ D ∧ ∀ (N : Noise) (ϑ : ℝ) (n : Type) [Fintype n] [DecidableEq n]
    (T p κ : ℝ) (ζ : ℂ), Kind N ϑ → Window C T p ζ (Fintype.card n) → 1 ≤ κ →
      expect N ζ T (fun Q : Matrix n n ℂ => (reg κ Q/κ)^3) ≤ D*((1+|p|)^(3/2:ℝ)+κ) := by
  refine ⟨2048+2*|C|+4*(|C|+6)^(3/2:ℝ), by linarith [abs_nonneg C, show 0 ≤ (|C|+6)^(3/2:ℝ) by positivity],
    fun N ϑ n _ _ T p κ ζ hN w hκ => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith [w.T1]
  have C0 : 0 < C := by linarith [w.C1]
  rw [abs_of_pos C0]
  set P := 1+|p|
  have P1 : 1 ≤ P := by simp only [P]; linarith [abs_nonneg p]
  have cub := cubic (n := n) hN (ζ/κ) (u := T/κ^2) (by positivity)
  rw [expect_scale k0] at cub
  simp only [kk_scale _ k0] at cub
  have nY := nice_width (n := n) k0
  have nR : Nice fun Q : Matrix n n ℂ => reg κ Q := by
    simpa only [mul_div_cancel₀ _ k0.ne'] using (nice_const κ).mul nY
  have co (r : ℝ) {f : Matrix n n ℂ → ℝ} (hf : Nice f) : Nice fun Q => r*f Q := (nice_const r).mul hf
  set x := C*P+6
  set B := C*κ+2*x^(3/2:ℝ)+1024
  have pt (Q : Matrix n n ℂ) := cube_real (Z := ‖ζ‖) C0 P1 w.T1 hκ (width_nonneg Q k0) (abs_le.1 w.gap).2 w.size
  have e (Q : Matrix n n ℂ) : κ*(reg κ Q/κ) = reg κ Q := mul_div_cancel₀ _ k0.ne'
  have nz : ‖ζ/κ‖ = ‖ζ‖/κ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg k0.le]
  simp only [e] at pt
  rw [nz] at cub
  have G := (nice_const (X := Matrix n n ℂ) B).add (co (-(1/2)) (nice_pow nY 3))
  have F : Nice fun Q : Matrix n n ℂ => Fintype.card n+(T/κ^2*Fintype.card n-(‖ζ‖/κ)^2)*reg κ Q+(3*(T/κ^2)*reg κ Q
      +4*(T/κ^2)^2*reg κ Q^2+3*(T/κ^2)^2*reg κ Q)-(T/κ^2)^2*reg κ Q^3 := by
    have := (((nice_const (Fintype.card n : ℝ)).add (co (T/κ^2*Fintype.card n-(‖ζ‖/κ)^2) nR)).add
      (((co (3*(T/κ^2)) nR).add (co (4*(T/κ^2)^2) (nice_pow nR 2))).add (co (3*(T/κ^2)^2) nR))).add
        (co ((T/κ^2)^2) (nice_pow nR 3)).neg
    simpa only [← sub_eq_add_neg] using this
  have a := cub.trans (expect_mono F (co _ G) pt)
  rw [expect_mul, expect_add (nice_const _) (co _ (nice_pow nY 3)), expect_const, expect_mul] at a
  have b := (mul_nonneg_iff_of_pos_left (by positivity : 0 < T^2/κ)).1 a
  have x2 : x^(3/2:ℝ) ≤ (C+6)^(3/2:ℝ)*P^(3/2:ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by simp only [x]; nlinarith) (by norm_num)
  have P2 : 1 ≤ P^(3/2:ℝ) := Real.one_le_rpow P1 (by norm_num)
  have c1 : 0 ≤ (C+6)^(3/2:ℝ) := by positivity
  have : 0 ≤ (2048+2*C)*P^(3/2:ℝ) := by positivity
  have : 0 ≤ (C+6)^(3/2:ℝ)*κ := by positivity
  simp only [B] at b
  nlinarith

/-- The first two moments of Y, from the third with the level s = κ^(1/3) √(1+|p|). -/
theorem low_moments (C : ℝ) : ∃ D, 1 ≤ D ∧ ∀ (N : Noise) (ϑ : ℝ) (n : Type) [Fintype n] [DecidableEq n]
    (T p κ : ℝ) (ζ : ℂ), Kind N ϑ → Window C T p ζ (Fintype.card n) → 1 ≤ κ →
      expect N ζ T (fun Q : Matrix n n ℂ => reg κ Q/κ) ≤ D*(κ^(1/3:ℝ)*√(1+|p|)) ∧
      expect N ζ T (fun Q : Matrix n n ℂ => (reg κ Q/κ)^2) ≤ D*(κ^(1/3:ℝ)*√(1+|p|))^2 := by
  obtain ⟨D, D1, H⟩ := third_moment C
  refine ⟨1+2*D, by linarith, fun N ϑ n _ _ T p κ ζ hN w hκ => ?_⟩
  have third := H N ϑ n T p κ ζ hN w hκ
  have k0 : 0 < κ := by linarith
  have P1 : 1 ≤ 1+|p| := by linarith [abs_nonneg p]
  generalize 1+|p| = P at P1 third ⊢
  set s := κ^(1/3:ℝ)*√P
  have s0 : 0 < s := by positivity
  have s3 : s^3 = κ*P^(3/2:ℝ) := by
    simp only [s]
    rw [mul_pow, ← Real.rpow_natCast (κ^(1/3:ℝ)), ← Real.rpow_mul k0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast (P^_),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have P2 : 1 ≤ P^(3/2:ℝ) := Real.one_le_rpow P1 (by norm_num)
  have t : expect N ζ T (fun Q : Matrix n n ℂ => (reg κ Q/κ)^3) ≤ 2*D*s^3 := by
    rw [s3]; refine third.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 P2), mul_le_mul_of_nonneg_left P2 k0.le]
  have nY := nice_width (n := n) k0
  have cut {f : Matrix n n ℂ → ℝ} (hf : Nice f) (a b : ℝ) (b0 : 0 ≤ b)
      (h : ∀ Q, f Q ≤ a+b*(reg κ Q/κ)^3) : expect N ζ T f ≤ a+b*(2*D*s^3) := by
    refine (expect_mono hf ((nice_const a).add ((nice_const b).mul (nice_pow nY 3))) h).trans ?_
    rw [expect_add (nice_const a) ((nice_const b).mul (nice_pow nY 3)), expect_const, expect_mul]
    gcongr
  constructor
  · refine (cut nY s (1/s^2) (by positivity) fun Q => ?_).trans (le_of_eq (by field_simp))
    have := width_nonneg Q k0
    rcases le_total (reg κ Q/κ) s with h | h
    · linarith [show 0 ≤ 1/s^2*(reg κ Q/κ)^3 by positivity]
    · have : reg κ Q/κ ≤ 1/s^2*(reg κ Q/κ)^3 := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul h h s0.le (by positivity)]
      linarith
  · refine (cut (nice_pow nY 2) (s^2) (1/s) (by positivity) fun Q => ?_).trans (le_of_eq (by field_simp))
    have := width_nonneg Q k0
    rcases le_total (reg κ Q/κ) s with h | h
    · nlinarith [show 0 ≤ 1/s*(reg κ Q/κ)^3 by positivity]
    · have : (reg κ Q/κ)^2 ≤ 1/s*(reg κ Q/κ)^3 := by
        rw [one_div_mul_eq_div, le_div_iff₀ s0]
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (reg κ Q/κ))]
      nlinarith

end SparseEdge.Ginibre
