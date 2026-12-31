module

public import SparseEdge.Rate.Lists

@[expose] public section


/-! # The list of a matrix to second order

For the list of a matrix, `list_sums` expresses the excess and the sum of squares through three resolvent traces V₁, V₂, V₃,
up to a multiple of the second difference W ≥ 0. With the defect D = V₂-V₁+c the parameters of the list are V₁+c-D and
c-D. In `matrix_point` the Gaussian mean at the widths tη is expanded around L(p₀,c), with G = V₁+c-p₀. The linear terms
are written with `frac` x = x/(1+x²), since the equation of the entrance law controls their means (`Rate/Tests`). The
error consists of min(1,W), of `frac₂` x = x²/(1+x²) at D and G, and of 1/T. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Resolvent

variable {J : Type*} [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- The bounded form of a small number. -/
def frac (x : ℝ) : ℝ := x/(1+x^2)
/-- The bounded form of its square. -/
def frac₂ (x : ℝ) : ℝ := x^2/(1+x^2)

lemma frac₂_nonneg (x : ℝ) : 0 ≤ frac₂ x := by unfold frac₂; positivity

lemma frac_le (x : ℝ) : |frac x| ≤ 1 := by
  rw [frac, abs_div, abs_of_pos (by positivity : 0 < 1+x^2), div_le_one (by positivity)]
  nlinarith [sq_abs x, sq_nonneg (|x|-1), abs_nonneg x]

lemma frac_sq (x : ℝ) : frac x^2 ≤ frac₂ x := by
  rw [frac, frac₂, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by nlinarith [sq_nonneg x, sq_nonneg (x^2)])

/-- For |x| ≤ 1 the bounded forms are close to x and x². -/
lemma frac_small {x : ℝ} (h : |x| ≤ 1) : x^2 ≤ 2*frac₂ x ∧ |x-frac x| ≤ frac₂ x := by
  have p : 0 < 1+x^2 := by positivity
  have q : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h
  constructor
  · rw [frac₂, ← mul_div_assoc, le_div_iff₀ p]; nlinarith [sq_nonneg x]
  · rw [frac, frac₂, show x-x/(1+x^2) = x*x^2/(1+x^2) by field_simp; ring, abs_div, abs_of_pos p, abs_mul,
      abs_of_nonneg (sq_nonneg x)]
    gcongr; exact mul_le_of_le_one_left (sq_nonneg x) h

lemma frac_large {x : ℝ} (h : 1 < |x|) : 1/2 ≤ frac₂ x := by
  have : 1 ≤ x^2 := by rw [← sq_abs]; exact one_le_pow₀ h.le
  rw [frac₂, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

lemma sq_near {x u w : ℝ} (h : |x-u| ≤ w) : x^2 ≤ 2*u^2+2*w^2 := by
  have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  nlinarith [sq_nonneg (x-2*u)]

/-- The error of second order for the list of a matrix. -/
def rest {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (a T c p : ℝ) : ℝ :=
  min 1 (matrixBend Q a T)+frac₂ (matrixTest Q a T 2-matrixTest Q a T 1+c)+frac₂ (matrixTest Q a T 1+c-p)+1/T

/-- The linear terms for the list of a matrix. -/
def linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (a T c p P K : ℝ) : ℝ :=
  (frac (matrixTest Q a T 1+c-p)-frac (matrixTest Q a T 2-matrixTest Q a T 1+c))*P
    -frac (matrixTest Q a T 2-matrixTest Q a T 1+c)*K

/-- The powers of 1/t. -/
lemma inv_pow_le {t : ℝ} (ht : 0 < t) (t1 : t ≤ 1) {k l : ℕ} (hk : k ≤ l) : 1/t^k ≤ 1/t^l :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one ht.le t1 hk)

/-- **The mean of a list to second order** around the parameters (p,c), at the widths tη. -/
theorem list_point (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (N : Noise) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (b : n → ℝ) {T t c : ℝ} (p : ℝ), (∀ i, 0 < b i) →
      0 ≤ c → 1 ≤ T → 0 < t → t ≤ 1 → |mean N (fun j => t*η j) F b T-limitA N (fun j => t*η j) F p c
        -(excess b T-p)*slopeP N η F t c p-(square b-c)*slopeC N η F t c p| ≤
          E*(1/t^8*(∑ i, b i^3+1/T+(excess b T-p)^2+(square b-c)^2)) := by
  obtain ⟨E₁, E10, h₁⟩ := gaussian_limit he hF hs N
  obtain ⟨E₂, E20, h₂⟩ := limitA_taylor he hF hs N
  refine ⟨E₁+E₂, by positivity, fun n _ _ b {T t c} p b0 hc hT ht t1 => ?_⟩
  have T0 : 0 < T := by linarith
  have t2 : 0 < t^2 := by positivity
  have low {k : ℕ} (hk : k ≤ 8) := inv_pow_le ht t1 hk
  have z1 : 1 ≤ 1/t^8 := by simpa using low (k := 0) (by norm_num)
  have s0 : 0 ≤ square b := sum_nonneg fun i _ => sq_nonneg _
  have c0 : 0 ≤ ∑ i, b i^3 := sum_nonneg fun i _ => by have := b0 i; positivity
  set x := excess b T-p with hx
  set y := square b-c with hy
  have e1 : |mean N (fun j => t*η j) F b T-limitA N η F (excess b T/t^2) (square b/t^4)| ≤
      E₁*(1/t^8*(∑ i, b i^3+1/T)) := by
    have k := h₁ _ (fun i => b i/t^2) (T/t^2) (excess b T/t^2) (square b/t^4) (by positivity)
      (fun i => div_pos (b0 i) t2) ((one_le_div t2).2 ((pow_le_one₀ ht.le t1).trans hT))
    have a1 : ∑ i, b i/t^2-T/t^2-excess b T/t^2 = 0 := by rw [excess, ← sum_div]; ring
    have a2 : ∑ i, (b i/t^2)^2-square b/t^4 = 0 := by rw [square, sum_div, sub_eq_zero]; congr 1; funext i; field_simp
    have a3 : ∑ i, (b i/t^2)^3 = 1/t^6*∑ i, b i^3 := by rw [mul_sum]; congr 1; funext i; field_simp
    rw [mean_scale he ht]
    refine k.trans ?_
    rw [a1, a2, a3, abs_zero, zero_add, zero_add, one_div_div]
    refine mul_le_mul_of_nonneg_left ?_ E10
    have c1 := mul_le_mul_of_nonneg_right (low (k := 6) (by norm_num)) c0
    have c2 : t^2/T ≤ 1/t^8*(1/T) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right ((pow_le_one₀ ht.le t1).trans z1) (by positivity)
    linarith
  have e2 : |limitA N η F (excess b T/t^2) (square b/t^4)-limitA N (fun j => t*η j) F p c
      -x*slopeP N η F t c p-y*slopeC N η F t c p| ≤ E₂*(1/t^8*(x^2+y^2)) := by
    have k := h₂ (p/t^2) (c/t^4) (excess b T/t^2) (square b/t^4) (by positivity) (by positivity)
    rw [← limitA_scale he hF hs N ht _ hc, ← sub_div, ← sub_div, ← hx, ← hy] at k
    have p1 : x/t^2*limitP N η F (p/t^2) (c/t^4) = x*slopeP N η F t c p := by
      rw [slopeP, one_div_mul_eq_div]; ring_nf
    have p2 : y/t^4*limitC N η F (p/t^2) (c/t^4) = y*slopeC N η F t c p := by
      rw [slopeC, one_div_mul_eq_div]; ring_nf
    rw [p1, p2] at k
    refine k.trans (mul_le_mul_of_nonneg_left ?_ E20)
    have q1 : (x/t^2)^2 ≤ 1/t^8*x^2 := by
      rw [div_pow, ← pow_mul, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (low (by norm_num)) (sq_nonneg _)
    have q2 : (y/t^4)^2 = 1/t^8*y^2 := by rw [div_pow, ← pow_mul]; ring
    linarith
  have := (abs_add_le _ _).trans (add_le_add e1 e2)
  refine (le_of_eq (congrArg _ (by ring))).trans (this.trans ?_)
  have r1 : 0 ≤ 1/t^8*(∑ i, b i^3+1/T) := by positivity
  have r2 : 0 ≤ 1/t^8*(x^2+y^2) := by positivity
  linarith [mul_nonneg E10 r2, mul_nonneg E20 r1]

/-- **The Gaussian mean of the list of a matrix**, at the widths tη. -/
theorem matrix_point (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (N : Noise) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a T t c : ℝ} (p : ℝ), 0 ≤ c → 0 < a → 1 ≤ T → 0 < t →
      t ≤ 1 → |mean N (fun j => t*η j) F (inverseList Q a T) T-limitA N (fun j => t*η j) F p c
        -linear Q a T c p (slopeP N η F t c p) (slopeC N η F t c p)| ≤ E/t^8*rest Q a T c p := by
  obtain ⟨E₁, E10, h₁⟩ := list_point he hF hs N
  obtain ⟨K, K0, jet⟩ := functional_jets he hF hs N 0
  obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨12*(2*A+3*K)+13000*E₁+100*K, by positivity, fun {n} Q {a T t c} p hc ha hT ht t1 => ?_⟩
  have T0 : 0 < T := by linarith
  -- the powers of t
  have low {k : ℕ} (hk : k ≤ 8) := inv_pow_le ht t1 hk
  set z := 1/t^8
  have z1 : 1 ≤ z := by simpa using low (k := 0) (by norm_num)
  have z0 : 0 < z := by linarith
  obtain ⟨-, jP, jC⟩ := jet ht hc 0
  have bP : |slopeP N η F t c p| ≤ z*K :=
    (by simpa using jP.val p : _ ≤ 1/t^2*K).trans (mul_le_mul_of_nonneg_right (low (by norm_num)) K0)
  have bC : |slopeC N η F t c p| ≤ z*K :=
    (by simpa using jC.val p : _ ≤ 1/t^4*K).trans (mul_le_mul_of_nonneg_right (low (by norm_num)) K0)
  set P := slopeP N η F t c p with hP
  set R := slopeC N η F t c p with hR
  set W := matrixBend Q a T
  set D := matrixTest Q a T 2-matrixTest Q a T 1+c with hD
  set G := matrixTest Q a T 1+c-p with hG
  have W0 : 0 ≤ W := matrixBend_nonneg Q ha T0
  have m0 : 0 ≤ min 1 W := le_min zero_le_one W0
  have d0 := frac₂_nonneg D
  have g0 := frac₂_nonneg G
  have T1 : 0 < 1/T := by positivity
  have hS : rest Q a T c p = min 1 W+frac₂ D+frac₂ G+1/T := rfl
  set S := rest Q a T c p
  have S0 : 0 ≤ S := by linarith
  have hE : (12*(2*A+3*K)+13000*E₁+100*K)/t^8*S = (12*(2*A+3*K)+13000*E₁+100*K)*(z*S) := by
    simp only [z]; ring
  have hl : linear Q a T c p P R = (frac G-frac D)*P-frac D*R := rfl
  rw [hE, hl]
  have trivial (h : 1/12 ≤ S) : |mean N (fun j => t*η j) F (inverseList Q a T) T-limitA N (fun j => t*η j) F p c
      -((frac G-frac D)*P-frac D*R)| ≤ (12*(2*A+3*K)+13000*E₁+100*K)*(z*S) := by
    have b1 : |mean N (fun j => t*η j) F (inverseList Q a T) T| ≤ A := mean_bound hA _ _
    have b2 : |limitA N (fun j => t*η j) F p c| ≤ A := limitA_bound (fun j => mul_pos ht (he j)) hF hs hA hc
    have b3 : |(frac G-frac D)*P-frac D*R| ≤ (1+1)*(z*K)+1*(z*K) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ((abs_sub _ _).trans (add_le_add (frac_le G) (frac_le D))) bP (abs_nonneg _)
        (by norm_num)) (mul_le_mul (frac_le D) bC (abs_nonneg _) zero_le_one)
    have b4 : 2*A ≤ z*(2*A) := le_mul_of_one_le_left (by positivity) z1
    calc _ ≤ (A+A)+((1+1)*(z*K)+1*(z*K)) := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3)
      _ ≤ 12*(2*A+3*K)*(z*(1/12)) := by linarith
      _ ≤ 12*(2*A+3*K)*(z*S) := by gcongr
      _ ≤ _ := by gcongr; linarith
  rcases le_or_gt 1 (12*W) with hw | hw
  · refine trivial ?_
    rcases le_total 1 W with w | w
    · rw [min_eq_left w] at hS; linarith
    · rw [min_eq_right w] at hS; linarith
  rcases lt_or_ge 1 |D| with hD1 | hD1
  · exact trivial (by linarith [frac_large hD1])
  rcases lt_or_ge 1 |G| with hG1 | hG1
  · exact trivial (by linarith [frac_large hG1])
  -- the main case
  rw [min_eq_right (by linarith)] at hS
  obtain ⟨b0, b1, b2, b3⟩ := list_sums Q ha T0 hw
  change _ ≤ 12*W at b1
  set b := inverseList Q a T
  set x := excess b T-p with hx
  set y := square b-c with hy
  have x1 : |x-(G-D)| ≤ 48*W := by rw [show x-(G-D) = excess b T-(2*matrixTest Q a T 1-matrixTest Q a T 2) by
    simp only [hx, hG, hD]; ring]; exact b2
  have y1 : |y+D| ≤ 48*W := by rw [show y+D = square b-(matrixTest Q a T 1-matrixTest Q a T 2) by
    simp only [hy, hD]; ring]; exact b3
  obtain ⟨D2, D3⟩ := frac_small hD1
  obtain ⟨G2, G3⟩ := frac_small hG1
  have WS : W ≤ S := by linarith only [hS, d0, g0, T1]
  have W2 : (48*W)^2 ≤ 192*W := by nlinarith only [W0, hw]
  have xx : x^2 ≤ 6000*S := by
    have GD : (G-D)^2 ≤ 2*G^2+2*D^2 := by linarith only [sq_nonneg (G+D), sub_sq G D, add_sq G D]
    linarith only [sq_near x1, GD, W2, D2, G2, hS, T1, W0, g0, d0]
  have yy : y^2 ≤ 6000*S := by
    have := sq_near (x := y) (u := -D) (w := 48*W) (by rwa [sub_neg_eq_add])
    rw [neg_sq] at this
    linarith only [this, W2, D2, hS, T1, W0, g0, d0]
  have e1 : |mean N (fun j => t*η j) F b T-limitA N (fun j => t*η j) F p c-x*P-y*R| ≤ 13000*E₁*(z*S) := by
    refine (h₁ _ b p b0 hc hT ht t1).trans ?_
    calc _ ≤ E₁*(z*(13000*S)) := by gcongr; rw [← hx, ← hy]; linarith only [b1, xx, yy, hS, T1, d0, g0, W0, S0]
      _ = _ := by ring
  have e3 : |x*P+y*R-((frac G-frac D)*P-frac D*R)| ≤ 100*K*(z*S) := by
    have u1 : |x-(frac G-frac D)| ≤ 50*S := by
      rw [show x-(frac G-frac D) = (x-(G-D))+(G-frac G)-(D-frac D) by ring]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith only [x1, G3, D3, hS, T1, W0, g0, d0]
    have u2 : |y+frac D| ≤ 50*S := by
      rw [show y+frac D = (y+D)-(D-frac D) by ring]
      refine (abs_sub _ _).trans ?_
      linarith only [y1, D3, hS, T1, W0, g0, d0]
    rw [show x*P+y*R-((frac G-frac D)*P-frac D*R) = (x-(frac G-frac D))*P+(y+frac D)*R by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 50*S*(z*K)+50*S*(z*K) := by gcongr
      _ = _ := by ring
  have := (abs_add_le _ _).trans (add_le_add e1 e3)
  refine (le_of_eq (congrArg _ ?_)).trans (this.trans ?_)
  · ring
  · have : 0 ≤ 12*(2*A+3*K)*(z*S) := by positivity
    linarith

end SparseEdge.MicroLaw.Rate
