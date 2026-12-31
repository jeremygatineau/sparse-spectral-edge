module

public import SparseEdge.Coarse.Balance
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # the slope at the edge on a logarithmic scale

Let `q = eˣ` with `|x| ≤ 4h` and let the regularizer satisfy `η ≤ h³`. The mean equations of `Coarse/Balance`
then give `b² ≤ K h` (`Response.size`), `b² ≈ (1-a) max(-x,0)`, and for the mean radial derivative

  `j = 1 + (1-a) min(x,0) + O(h^{3/2})`   (`Response.logarithmic`).

This is the calculation with real numbers only. The slope jumps by `1-a = 1-1/d` at the edge `x = 0`. -/
noncomputable section
namespace SparseEdge.Green
open Real
variable {q b η j h C a x : ℝ}

/-- Taylor expansion of `q = eˣ` in the band. -/
lemma exp_band (hh : 0 < h) (hl : h ≤ 1/8) (hx : |x| ≤ 4*h) :
    1/2 ≤ exp x ∧ exp x ≤ 2 ∧ |exp x-1| ≤ 8*h ∧ |exp x-1-x| ≤ 32*h^2 := by
  have x1 : |x| ≤ 1 := by linarith
  have m : |exp x-1| ≤ 8*h := (abs_exp_sub_one_le x1).trans (by linarith)
  have s : |exp x-1-x| ≤ 32*h^2 := (abs_exp_sub_one_sub_id_le x1).trans (by
    rw [← sq_abs]; nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2, sq_nonneg h])
  exact ⟨by linarith [add_one_le_exp x, (abs_le.mp hx).1], by linarith [(abs_le.mp m).2], m, s⟩

/-- The constant in `b² ≤ K h`. -/
def slopeSize (C : ℝ) := 2*C*(10+C)+1

/-- The size `b` is at most a multiple of `√h` in the band. -/
lemma Response.size (s : Response a C q η b j) (cp : 1 ≤ C)
    (hp : 0 < h) (hl : h ≤ 1) (he : η ≤ h^3) (hu : slopeSize C*h ≤ 1)
    (hq : q ≤ 2) (hq' : |q-1| ≤ 8*h) :
    b^2 ≤ slopeSize C*h := by
  have ep := s.pos
  have bp := ep.trans_le s.lower
  have c := zero_lt_one.trans_le cp
  unfold slopeSize at *
  rcases lt_or_ge b h with z | bh
  · nlinarith [mul_le_mul z.le (z.le.trans hl) bp.le hp.le, show 0 ≤ C*(10+C)*h by positivity]
  have e : η ≤ h*b := by
    nlinarith [mul_le_mul_of_nonneg_left bh hp.le, pow_le_of_le_one hp.le hl two_ne_zero, sq_nonneg h]
  have es : η^4 ≤ h*b := (pow_le_of_le_one ep.le (he.trans (pow_le_one₀ hp.le hl)) (by decide)).trans e
  have l : (1-q)*b+q*η+C*η^4 ≤ (10+C)*h*b := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hq').1 bp.le, mul_le_mul_of_nonneg_right hq ep.le,
      e, mul_le_mul_of_nonneg_left es c.le]
  have t : b^2 ≤ (1+b^2)*(C*(10+C)*h) := by
    apply le_of_mul_le_mul_right _ bp
    exact s.small.trans ((mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by ring))
  linarith only [t, hp, mul_le_mul_of_nonneg_left (show C*(10+C)*h ≤ 1/2 by linarith) (sq_nonneg b)]

/-- The term `q η/b` of the cubic equation is negligible: either `b ≤ h`, or it is at most `2h²`. -/
private lemma Response.approx (s : Response a C q η b j) (cp : 0 ≤ C) (he : η ≤ h^3) (bl : b ≤ 1)
    (qp : 0 < q) (ql : q ≤ 2) (lo : 0 ≤ (q^2-a)/q) (hi : (q^2-a)/q ≤ 2) :
    |b^2-(q^2-a)/q*max (1-q) 0| ≤ C*b^3+4*h^2 := by
  have ep := s.pos
  have bp := ep.trans_le s.lower
  have r := s.cubic bl
  set u := (q^2-a)/q
  have l : 0 ≤ u*(q*η/b) := by positivity
  have c : 0 ≤ C*b^3 := by positivity
  rw [mul_max_of_nonneg _ _ lo, mul_zero, abs_le, le_sub_comm, max_le_iff]
  rw [abs_le, mul_add] at r
  refine ⟨⟨by linarith [sq_nonneg h], by linarith [sq_nonneg h, sq_nonneg b]⟩, ?_⟩
  rcases le_total b h with z | z
  · linarith only [pow_le_pow_left₀ bp.le z 2, le_max_right (u*(1-q)) 0, c, sq_nonneg h]
  have eb : η/b ≤ h^2 := (div_le_iff₀ bp).mpr (by nlinarith only [he, mul_le_mul_of_nonneg_left z (sq_nonneg h)])
  have : u*(q*η/b) ≤ 2*(2*h^2) := by rw [mul_div_assoc]; gcongr
  linarith only [r.2, this, le_max_left (u*(1-q)) 0]

/-- **The slope on the logarithmic scale**, with an explicit error. -/
theorem Response.logarithmic (s : Response a C (exp x) η b j) (cp : 1 ≤ C) (ap : 0 ≤ a) (hp : 0 < h) (hl : h ≤ 1/8)
    (he : η ≤ h^3) (hs : slopeSize C*h ≤ 1) (ha : 24*h ≤ 1-a) (hx : |x| ≤ 4*h) :
    b ≤ 1 ∧ |j-(1+(1-a)*min x 0)| ≤ 4*(C*slopeSize C^2+150)*(√h*h) := by
  obtain ⟨l, r, t, y⟩ := exp_band hp hl hx
  have qp := exp_pos x
  have bp := s.pos.trans_le s.lower
  have bb : b^2 ≤ slopeSize C*h := s.size cp hp (by linarith) he hs r t
  have bl : b ≤ 1 := by nlinarith [bb.trans hs]
  have mid := s.approx (by linarith) he bl qp r
  have sig := s.slope
  have k1 : 1 ≤ slopeSize C := by unfold slopeSize; nlinarith
  set q := exp x
  set u := (q^2-a)/q
  set K := slopeSize C
  have a1 : |1-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have d : |u-(1-a)| ≤ 24*h := by
    have f : 1+a/q ≤ 3 := by linarith [show a/q ≤ 2 from (div_le_iff₀ qp).mpr (by linarith)]
    rw [show u-(1-a) = (q-1)*(1+a/q) by unfold u; field_simp; ring]
    size [t, (abs_of_nonneg (by positivity : 0 ≤ 1+a/q)).trans_le f]
    linarith
  replace mid := mid (by linarith [(abs_le.mp d).1]) ((div_le_iff₀ qp).mpr (by nlinarith))
  have low : |min x 0| ≤ 4*h := (abs_min_le_max_abs_abs).trans (max_le hx (by simp; positivity))
  have high : |max (1-q) 0| ≤ 8*h :=
    (abs_max_le_max_abs_abs).trans (max_le (by rwa [abs_sub_comm]) (by simp; positivity))
  have both : |max (1-q) 0+min x 0| ≤ 32*h^2 := by
    have := abs_max_sub_max_le_abs (1-q) (-x) 0
    rw [show max (-x) 0 = -min x 0 by rw [← neg_zero, max_neg_neg, neg_zero], sub_neg_eq_add] at this
    exact this.trans (by rwa [show 1-q- -x = -(q-1-x) by ring, abs_neg])
  -- all errors are at most a multiple of `√h h`
  have small : h^2 ≤ √h*h := by nlinarith [Real.le_sqrt_of_sq_le (show h^2 ≤ h by nlinarith)]
  have b3 : b^3 ≤ K^2*(√h*h) := by
    have root : √(K*h) ≤ K*√h := by
      rw [Real.sqrt_mul (by linarith)]
      gcongr
      exact Real.sqrt_le_left (by linarith) |>.2 (by nlinarith)
    have := mul_le_mul ((Real.le_sqrt_of_sq_le bb).trans root) bb (sq_nonneg b) (by positivity)
    linarith
  have b4 : b^4 ≤ K^2*(√h*h) := by
    have := (pow_le_pow_left₀ (sq_nonneg b) bb 2).trans_eq (mul_pow K h 2)
    linarith [mul_le_mul_of_nonneg_left small (sq_nonneg K)]
  have main : |q*(j-(1+(1-a)*min x 0))| ≤ 2*(C*K^2+150)*(√h*h) := by
    rw [show q*(j-(1+(1-a)*min x 0)) = -(q*(1-j)-b^2)-(b^2-u*max (1-q) 0)-(u-(1-a))*max (1-q) 0
      -(1-a)*(max (1-q) 0+min x 0)-(1-a)*((q-1)*min x 0) by ring]
    size [sig, mid, a1, d, low, high, both, t]
    grw [b3, b4]
    linarith only [small, sq_nonneg h]
  refine ⟨bl, ?_⟩
  rw [abs_mul, abs_of_pos qp] at main
  linarith only [main, mul_le_mul_of_nonneg_right l (abs_nonneg (j-(1+(1-a)*min x 0)))]

end SparseEdge.Green
