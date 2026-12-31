module

public import SparseEdge.Gauss.CountTaylor
public import SparseEdge.Gauss.Forms

@[expose] public section


/-! # The regularized count under a change of one entry

Let `M = res η Q`. The change of `reg η` in the direction `v E_ij` is an explicit rational function of `v`,
four entries of `M` and four entries of `M²`. By Ward's identity it has the form `(A+B)/(g²+x²)` with

    x = |v| (Im M_ii Im M_j'j')^½,   t = |v| |M_j'i|,   g ≥ 1-t,   |A| ≤ x,   |B| ≤ x(t+x),

where `A` is the first-order term. This is `entry_form`. It implies bounds that are uniform in the matrix:
`entry_bound` for the change, `entry_terms` for its first two terms and `entry_taylor` for the third-order
remainder. `slope_entry` and `curve_entry` give the first two terms for complex directions. -/
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {η : ℝ} (Q : Matrix n n ℂ) (i j : n)

lemma herm_single (z : ℂ) : herm (single i j z) =
    single (.inl i) (.inr j) z+single (.inr j) (.inl i) (conj z) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [herm, single_apply]

/-- Insert one entry between two matrices. -/
lemma mid (A C : Matrix (n ⊕ n) (n ⊕ n) ℂ) (z : ℂ) (a b : n ⊕ n) :
    (A*herm (single i j z)*C) a b = z*A a (.inl i)*C (.inr j) b+conj z*A a (.inr j)*C (.inl i) b := by
  rw [herm_single, mul_add, add_mul, Matrix.add_apply]
  have h : ∀ (c d : n ⊕ n) (w : ℂ), (A*single c d w*C) a b = w*A a c*C d b := by
    intro c d w
    rw [Matrix.mul_apply, sum_eq_single d (fun k _ h => by rw [mul_single_apply_of_ne _ _ _ _ _ h, zero_mul])
      (by simp), mul_single_apply_same]; ring
  rw [h, h]

section entries
variable (he : 0 < η)
include he

/-- The off-diagonal blocks of the resolvent are adjoint to each other. -/
lemma res_cross : res η Q (.inl i) (.inr j) = conj (res η Q (.inr j) (.inl i)) := by
  simpa [side] using res_side he Q (.inl i) (.inr j)

/-- The diagonal of the resolvent is imaginary. -/
lemma res_diag (a : n ⊕ n) : res η Q a a = Complex.I*(res η Q a a).im := by
  have r : (res η Q a a).re = 0 := by
    have h := congrArg Complex.re (res_side he Q a a)
    rcases a with a | a <;> simp [side] at h <;> linarith
  apply Complex.ext <;> simp [r]

/-- The off-diagonal blocks of the square are adjoint up to the sign. -/
lemma square_cross : (res η Q*res η Q) (.inl i) (.inr j) = -conj ((res η Q*res η Q) (.inr j) (.inl i)) := by
  let S : Matrix (n ⊕ n) (n ⊕ n) ℂ := diagonal (side n)
  have SS : S*S = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext (a | a) <;> simp [side]
  have h : S*res η Q*S = -(res η Q)ᴴ := by
    ext a b; simpa only [S, diagonal_mul, mul_diagonal, Matrix.neg_apply] using res_side he Q a b
  have : S*(res η Q*res η Q)*S = (res η Q*res η Q)ᴴ := by
    calc _ = S*res η Q*(S*S)*res η Q*S := by rw [SS, mul_one]; simp only [mul_assoc]
      _ = (S*res η Q*S)*(S*res η Q*S) := by simp only [mul_assoc]
      _ = _ := by rw [h, neg_mul_neg, conjTranspose_mul]
  have := congrFun (congrFun this (.inl i)) (.inr j)
  simp only [S, diagonal_mul, mul_diagonal, conjTranspose_apply] at this
  simpa [side, neg_eq_iff_eq_neg] using this

/-- The diagonal of the resolvent has a positive imaginary part. -/
lemma diag_pos (a : n ⊕ n) : 0 < (res η Q a a).im := diagonal_pos (herm_isHermitian Q) he a

/-- Ward's identity for an entry of the product of two resolvents. -/
lemma product_entry {θ : ℝ} (ht : 0 < θ) (a b : n ⊕ n) :
    η*θ*‖(res η Q*res θ Q) a b‖^2 ≤ (res η Q a a).im*(res θ Q b b).im := by
  have wa : η*(∑ i, ‖res η Q a i‖^2) = (res η Q a a).im := (ward (herm_isHermitian Q) he a).2
  have wb : θ*(∑ i, ‖res θ Q i b‖^2) = (res θ Q b b).im := (ward (herm_isHermitian Q) ht b).1
  rw [← wa, ← wb, mul_mul_mul_comm, Matrix.mul_apply]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_) (by positivity)
  simp only [norm_mul]; exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Ward's identity for an entry of the square of the resolvent. -/
lemma square_entry (a b : n ⊕ n) : η*‖(res η Q*res η Q) a b‖ ≤ √((res η Q a a).im*(res η Q b b).im) :=
  Real.le_sqrt_of_sq_le (by rw [mul_pow, pow_two η]; exact product_entry Q he he a b)

/-- The first-order term in a complex direction. -/
lemma slope_entry (z : ℂ) : d₁ η Q (single i j z) = -η*(z*(res η Q*res η Q) (.inr j) (.inl i)).im := by
  have t : (res η Q*herm (single i j z)*res η Q).trace =
      z*(res η Q*res η Q) (.inr j) (.inl i)+conj z*(res η Q*res η Q) (.inl i) (.inr j) := by
    simp only [trace, diag_apply, mid, sum_add_distrib]
    simp only [Matrix.mul_apply, mul_sum]
    congr 1 <;> exact sum_congr rfl fun k _ => by ring
  rw [d₁, t, square_cross Q i j he]
  simp; ring

/-- The second-order term in a complex direction. -/
lemma curve_entry (z : ℂ) : d₂ η Q (single i j z) (single i j z) =
    η*(z^2*(res η Q (.inr j) (.inl i)*(res η Q*res η Q) (.inr j) (.inl i))).im
      +‖z‖^2*(η/2*(res η Q (.inr j) (.inr j)*(res η Q*res η Q) (.inl i) (.inl i)
        +res η Q (.inl i) (.inl i)*(res η Q*res η Q) (.inr j) (.inr j)).im) := by
  set M := res η Q
  have t : (M*herm (single i j z)*M*herm (single i j z)*M).trace =
      z^2*(M (.inr j) (.inl i)*(M*M) (.inr j) (.inl i))+conj z^2*(M (.inl i) (.inr j)*(M*M) (.inl i) (.inr j))
        +z*conj z*(M (.inr j) (.inr j)*(M*M) (.inl i) (.inl i)+M (.inl i) (.inl i)*(M*M) (.inr j) (.inr j)) := by
    have e : ∀ k, (M*herm (single i j z)*M*herm (single i j z)*M) k k =
        z^2*(M (.inr j) (.inl i)*(M (.inr j) k*M k (.inl i)))
        +conj z^2*(M (.inl i) (.inr j)*(M (.inl i) k*M k (.inr j)))
        +z*conj z*(M (.inr j) (.inr j)*(M (.inl i) k*M k (.inl i))
          +M (.inl i) (.inl i)*(M (.inr j) k*M k (.inr j))) := by
      intro k; rw [mid, mid, mid]; ring
    simp only [trace, diag_apply, e]
    simp only [sum_add_distrib, Matrix.mul_apply, ← mul_sum]
  have r : M (.inl i) (.inr j) = conj (M (.inr j) (.inl i)) := res_cross Q i j he
  have s : (M*M) (.inl i) (.inr j) = -conj ((M*M) (.inr j) (.inl i)) := square_cross Q i j he
  rw [d₂, t, Complex.mul_conj, Complex.normSq_eq_norm_sq, r, s]
  have im : ∀ w u v : ℂ, (conj z^2*(conj w*(-conj u))).im = (z^2*(w*u)).im := fun w u v => by
    rw [show conj z^2*(conj w*(-conj u)) = -conj (z^2*(w*u)) by simp, Complex.neg_im, Complex.conj_im, neg_neg]
  rw [Complex.add_im, Complex.add_im, im _ _ 0, Complex.im_ofReal_mul]; ring

/-- The exact change of the count. -/
lemma entry_exact (v : ℝ) :
    let M := res η Q
    let s := M (.inr j) (.inl i)
    let r := M (.inl i) (.inr j)
    let p := M (.inl i) (.inl i)
    let q := M (.inr j) (.inr j)
    let C := M*M
    (((1+v*s)*(1+v*r)-v^2*(p*q)) : ℂ)*(M.trace-(res η (Q+single i j (v:ℂ))).trace) =
      v*(C (.inr j) (.inl i)+C (.inl i) (.inr j))+v^2*(r*C (.inr j) (.inl i)+s*C (.inl i) (.inr j)
        -q*C (.inl i) (.inl i)-p*C (.inr j) (.inr j)) := by
  intro M s r p q C
  set M' := res η (Q+single i j (v:ℂ))
  have h : ∀ a b, M' a b = M a b-(v*M a (.inl i)*M' (.inr j) b+v*M a (.inr j)*M' (.inl i) b) := by
    intro a b
    have := congrFun (congrFun (res_add he Q (single i j (v:ℂ))) a) b
    rw [Matrix.sub_apply, mid, Complex.conj_ofReal] at this
    exact this
  have t : M.trace-M'.trace = ∑ k, (v*M k (.inl i)*M' (.inr j) k+v*M k (.inr j)*M' (.inl i) k) := by
    rw [trace, trace, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [diag_apply, diag_apply, h k k]; ring
  have a1 k : (((1+v*s)*(1+v*r)-v^2*(p*q)) : ℂ)*M' (.inl i) k = (1+v*s)*M (.inl i) k-v*p*M (.inr j) k := by
    linear_combination (1+v*s)*(h (.inl i) k)-v*p*(h (.inr j) k)
  have a2 k : (((1+v*s)*(1+v*r)-v^2*(p*q)) : ℂ)*M' (.inr j) k = (1+v*r)*M (.inr j) k-v*q*M (.inl i) k := by
    linear_combination (1+v*r)*(h (.inr j) k)-v*q*(h (.inl i) k)
  have ex : ∀ a b, C a b = ∑ k, M k b*M a k := fun a b => by
    simp only [C, Matrix.mul_apply]; exact sum_congr rfl fun k _ => mul_comm _ _
  rw [t, mul_sum, ex, ex, ex, ex]
  simp only [mul_sum, mul_add, ← sum_add_distrib, mul_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  linear_combination v*M k (.inl i)*a2 k+v*M k (.inr j)*a1 k

/-- The size `x` of an entry: the geometric mean of the two diagonal entries. -/
def sizeX (η : ℝ) (Q : Matrix n n ℂ) (i j : n) : ℝ := √((res η Q (.inl i) (.inl i)).im*(res η Q (.inr j) (.inr j)).im)
/-- The size `t` of an entry: the off-diagonal entry of the resolvent. -/
def sizeT (η : ℝ) (Q : Matrix n n ℂ) (i j : n) : ℝ := ‖res η Q (.inr j) (.inl i)‖

omit he in
lemma sizeX_nonneg : 0 ≤ sizeX η Q i j := Real.sqrt_nonneg _
omit he in
lemma sizeT_nonneg : 0 ≤ sizeT η Q i j := norm_nonneg _
positivity_lemma sizeX_nonneg
positivity_lemma sizeT_nonneg

lemma sizeX_sq : sizeX η Q i j^2 = (res η Q (.inl i) (.inl i)).im*(res η Q (.inr j) (.inr j)).im :=
  Real.sq_sqrt (mul_nonneg (diag_pos Q he _).le (diag_pos Q he _).le)

/-- **The change of the count as a quotient.** With x = sizeX |v| and t = sizeT |v| it is `(A+B)/(g²+x²)`,
where `A` is the first-order term and `B` is of second order. -/
lemma entry_form (v : ℝ) : ∃ A B l g : ℝ, d₁ η Q (single i j (v:ℂ)) = A ∧
    d₂ η Q (single i j (v:ℂ)) (single i j (v:ℂ)) = B-l*A ∧
    (g^2+(sizeX η Q i j*|v|)^2)*(reg η (Q+single i j (v:ℂ))-reg η Q) = A+B ∧
    |A| ≤ sizeX η Q i j*|v| ∧ |B| ≤ sizeX η Q i j*|v| *(sizeT η Q i j*|v|+sizeX η Q i j*|v|) ∧
    |l| ≤ 2*(sizeT η Q i j*|v|) ∧ 0 ≤ g ∧ 1-sizeT η Q i j*|v| ≤ g ∧ g^2 = 1+l+(sizeT η Q i j*|v|)^2 ∧
    |A+B| ≤ g*(sizeX η Q i j*|v|)+(sizeX η Q i j*|v|)^2 ∧ 0 < g^2+(sizeX η Q i j*|v|)^2 := by
  set M := res η Q with hM
  set s := M (.inr j) (.inl i) with hs
  set c := (M*M) (.inr j) (.inl i) with hc
  set a := (M (.inl i) (.inl i)).im
  set b := (M (.inr j) (.inr j)).im
  set x := sizeX η Q i j
  have a0 : 0 < a := diag_pos Q he _
  have b0 : 0 < b := diag_pos Q he _
  have xs : x^2 = a*b := sizeX_sq Q i j he
  have c1 : η*‖c‖ ≤ x := (square_entry Q he _ _).trans (by rw [mul_comm]; rfl)
  have own (p) : η*‖(M*M) p p‖ ≤ (M p p).im := by
    simpa [Real.sqrt_mul_self (diag_pos Q he p).le] using square_entry Q he p p
  let D := η/2*(b*((M*M) (.inl i) (.inl i)).re+a*((M*M) (.inr j) (.inr j)).re)
  have hD : |D| ≤ x^2 := by
    have t (p q) : η*|(M q q).im*((M*M) p p).re| ≤ (M q q).im*(M p p).im := by
      rw [abs_mul, abs_of_pos (diag_pos Q he q), mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) he.le).trans (own p))
        (diag_pos Q he q).le
    have := mul_le_mul_of_nonneg_left (abs_add_le (b*((M*M) (.inl i) (.inl i)).re)
      (a*((M*M) (.inr j) (.inr j)).re)) he.le
    rw [abs_mul, abs_of_pos (half_pos he)]
    linarith [t (.inl i) (.inr j), t (.inr j) (.inl i)]
  have im (z : ℂ) : |η*(z*c).im| ≤ ‖z‖*x := by
    have := Complex.abs_im_le_norm (z*c)
    rw [norm_mul] at this
    rw [abs_mul, abs_of_pos he]
    nlinarith [mul_le_mul_of_nonneg_left this he.le, mul_le_mul_of_nonneg_left c1 (norm_nonneg z)]
  have r : M (.inl i) (.inr j) = conj s := res_cross Q i j he
  have ra : M (.inl i) (.inl i) = Complex.I*a := res_diag Q he _
  have rb : M (.inr j) (.inr j) = Complex.I*b := res_diag Q he _
  have cr : (M*M) (.inl i) (.inr j) = -conj c := square_cross Q i j he
  have i1 := im 1; have i2 := im (conj s); have i3 := im (1+v*conj s)
  rw [norm_one] at i1; rw [RCLike.norm_conj] at i2
  refine ⟨-(v*(η*(1*c).im)), -(v^2*(η*(conj s*c).im))+v^2*D, 2*(v*s.re), ‖(1+v*conj s:ℂ)‖, ?_, ?_, ?_, ?_, ?_, ?_,
    norm_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [slope_entry Q i j he, one_mul, Complex.im_ofReal_mul]; ring
  · have := Complex.im_ofReal_mul (v^2) (s*c)
    rw [curve_entry Q i j he, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hM, ← hs, ← hc, ra, rb]
    push_cast at this
    simp only [D, this]
    simp; ring
  · have ex := congrArg Complex.im (entry_exact Q i j he v)
    rw [← hM, ← hs, ← hc, r, cr, ra, rb] at ex
    have f : ((1+v*s)*(1+v*conj s)-v^2*(Complex.I*a*(Complex.I*b)) : ℂ) =
        ((‖(1+v*conj s:ℂ)‖^2+(x*|v|)^2 : ℝ) : ℂ) := by
      rw [mul_pow, sq_abs, xs]; push_cast
      rw [← Complex.mul_conj']
      simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      linear_combination -(v^2*(a:ℂ)*b)*Complex.I_sq
    rw [f, Complex.im_ofReal_mul, Complex.sub_im] at ex
    have e : reg η (Q+single i j (v:ℂ))-reg η Q = -(η/2)*(M.trace.im-(res η (Q+single i j (v:ℂ))).trace.im) := by
      unfold reg; rw [hM]; ring
    rw [e, mul_left_comm, ex]
    simp [D, pow_two]; ring
  · have := mul_le_mul_of_nonneg_left i1 (abs_nonneg v)
    rw [abs_neg, abs_mul]; linarith
  · have := mul_le_mul_of_nonneg_left (add_le_add i2 hD) (sq_nonneg |v|)
    size [i2, hD]
    change _ ≤ x*|v| *(‖s‖*|v|+x*|v|)
    linarith
  · have := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm s) (abs_nonneg v)
    rw [abs_mul, abs_two, abs_mul]; change _ ≤ 2*(‖s‖*|v|); linarith
  · have := norm_sub_norm_le (1:ℂ) (-(v*conj s))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, sub_neg_eq_add, norm_one] at this
    change 1-‖s‖*|v| ≤ _; linarith
  · change _ = 1+2*(v*s.re)+(‖s‖*|v|)^2
    rw [mul_pow, sq_abs, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  · have e : -(v*(η*(1*c).im))+(-(v^2*(η*(conj s*c).im))+v^2*D) = -(v*(η*((1+v*conj s)*c).im))+v^2*D := by
      simp; ring
    rw [e]
    size [i3, hD]
    exact le_of_eq (by ring)
  · rcases eq_or_ne v 0 with h | h
    · simp [h]
    · have : 0 < x := Real.sqrt_pos.2 (mul_pos a0 b0)
      positivity

/-- The change of the count is bounded. It is of size x away from the resonance. -/
theorem entry_bound (v : ℝ) : |reg η (Q+single i j (v:ℂ))-reg η Q| ≤ 2 ∧
    (sizeT η Q i j*|v| ≤ 1/2 → |reg η (Q+single i j (v:ℂ))-reg η Q| ≤ 3*(sizeX η Q i j*|v|)) := by
  obtain ⟨A, B, l, g, -, -, h, -, -, -, g0, g1, -, hAB, G⟩ := entry_form Q i j he v
  have x0 : 0 ≤ sizeX η Q i j*|v| := by positivity
  set x := sizeX η Q i j*|v|
  have k : |reg η (Q+single i j (v:ℂ))-reg η Q| ≤ (g*x+x^2)/(g^2+x^2) := by
    rw [le_div_iff₀ G, mul_comm]; nth_rw 1 [← abs_of_pos G]; rwa [← abs_mul, h]
  refine ⟨k.trans ((div_le_iff₀ G).2 (by nlinarith [sq_nonneg (g-x)])), fun ht => k.trans ((div_le_iff₀ G).2 ?_)⟩
  have g2 : 1/2 ≤ g := by linarith
  nlinarith [mul_nonneg x0 (mul_nonneg g0 (sub_nonneg.2 g2)), mul_nonneg x0 (sq_nonneg (1-2*x)),
    mul_nonneg x0 (mul_nonneg (sub_nonneg.2 g2) (sub_nonneg.2 g2)), mul_nonneg x0 (sq_nonneg x)]

/-- The first two terms. -/
theorem entry_terms (v : ℝ) : |d₁ η Q (single i j (v:ℂ))| ≤ sizeX η Q i j*|v| ∧
    |d₂ η Q (single i j (v:ℂ)) (single i j (v:ℂ))| ≤
      3*(sizeX η Q i j*|v|)*(sizeT η Q i j*|v|+sizeX η Q i j*|v|) := by
  obtain ⟨A, B, l, g, h1, h2, -, hA, hB, hl, -⟩ := entry_form Q i j he v
  have : 0 ≤ (sizeX η Q i j*|v|)*(sizeX η Q i j*|v|) := by positivity
  refine ⟨h1 ▸ hA, ?_⟩
  rw [h2]; size; nlinarith

/-- **The third-order remainder.** The constant does not depend on the matrix. -/
theorem entry_taylor {v : ℝ} (hs : sizeT η Q i j*|v|+sizeX η Q i j*|v| ≤ 1/2) :
    |reg η (Q+single i j (v:ℂ))-reg η Q-d₁ η Q (single i j (v:ℂ))-d₂ η Q (single i j (v:ℂ)) (single i j (v:ℂ))|
      ≤ 40*(sizeX η Q i j*|v|)*(sizeT η Q i j*|v|+sizeX η Q i j*|v|)^2 := by
  obtain ⟨A, B, l, g, h1, h2, h, hA, hB, hl, g0, g1, gl, -, -⟩ := entry_form Q i j he v
  have x0 : 0 ≤ sizeX η Q i j*|v| := by positivity
  have t0 : 0 ≤ sizeT η Q i j*|v| := by positivity
  rw [h1, h2]
  set x := sizeX η Q i j*|v|
  set t := sizeT η Q i j*|v|
  set D := reg η (Q+single i j (v:ℂ))-reg η Q
  have e : (g^2+x^2)*(D-A-(B-l*A)) = -(l*B)+l^2*A-(t^2+x^2)*(A+B-l*A) := by
    rw [mul_sub, mul_sub, h, gl]; ring
  have top : |(g^2+x^2)*(D-A-(B-l*A))| ≤ 10*(x*(t+x)^2) := by
    have ty : t ≤ t+x := by linarith
    have sq : t^2+x^2 ≤ (t+x)^2 := by nlinarith [mul_nonneg t0 x0]
    rw [e]; size
    calc _ ≤ 2*(t+x)*(x*(t+x))+(2*(t+x))^2*x+(t+x)^2*(x+x*(t+x)+2*(t+x)*x) := by gcongr
      _ = x*(t+x)^2*(7+3*(t+x)) := by ring
      _ ≤ x*(t+x)^2*10 := by gcongr; linarith
      _ = _ := by ring
  have G : 1/4 ≤ g^2+x^2 := by nlinarith [sq_nonneg x]
  rw [abs_mul, abs_of_pos (by linarith)] at top
  nlinarith [mul_le_mul_of_nonneg_right G (abs_nonneg (D-A-(B-l*A)))]

end entries
end SparseEdge.MicroLaw.Replace
