module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import SparseEdge.Process.GinibreEdge

@[expose] public section


/-! # The regularized count of a Ginibre edge configuration: the pointwise inequality

Let R(κ) = Σ κ²/(s_j²+κ²) for a configuration with the Ginibre edge law of parameter θ, real or complex. This is
`concentration` in the next file:

  E (R(κ) - κ^(4/3) - θ κ^(2/3)/3)² ≤ C   for κ ≥ 1 and |θ|³ ≤ κ^(2/3), with an absolute constant C.

Put κ = t³, M = t⁴ and x = R(κ). The loop equation reads E e^(-λx) (g(x)+Err) = 0 with g(x) = M³+t⁶θx-x³, where Err
is at most 7x² for λ = 0 and changes by at most 20λx² for 0 < λ ≤ 1 (`free_bound`, `tilt_bound`). Let x₀ = M+θt²/3.
This is almost the zero of g, g(x) = -(x-x₀)D - θ³t⁶/27 with D ≥ x²+3M²/4. Subtract the equation for λ = 0, times
e^(-λx₀), from the one for λ = 1/M. The factor e^(-λx)-e^(-λx₀) has the sign of -(x-x₀), so all of the main term is
positive, and it is at least (x-x₀)²M/16. The errors are of order x²/M, and E x² = O(M²) by the equation for λ = 0.
All this is one inequality between functions of the configuration, `pointwise`. -/
open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Radius
open MicroLaw MicroLaw.Process MicroLaw.Replace

/-! ### The loop equation with its error terms -/
section algebra
variable {N : Noise} {ϑ : ℝ}

/-- Without the parameter λ the loop equation is a cubic up to 7x². -/
lemma free_bound (h : Kind N ϑ) (a q κ : ℝ) (w : Cloud) :
    |loopPoly ϑ a q 0 0 (w.power κ)-(a+q*w.trace κ-w.trace κ^3)| ≤ 7*w.trace κ^2 := by
  obtain ⟨x0, -, -⟩ := w.power_facts κ 0
  obtain ⟨p2, l2, s2⟩ := w.power_facts κ 1
  obtain ⟨p3, l3, s3⟩ := w.power_facts κ 2
  have s2' := (w.power_facts κ 0).2.2
  simp only [loopPoly, Nat.reduceAdd, zero_add, ← w.power_one] at *
  generalize w.power κ 1 = x, w.power κ 2 = y, w.power κ 3 = z at *
  have a1 := mul_nonneg x0 p2
  have a2 := mul_nonneg x0 (sub_nonneg.2 l2)
  rw [abs_le]
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> nlinarith

/-- The terms with λ. -/
lemma tilt_bound (h : Kind N ϑ) (a q κ : ℝ) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (w : Cloud) :
    |loopPoly ϑ a q 0 l (w.power κ)-loopPoly ϑ a q 0 0 (w.power κ)| ≤ 20*l*w.trace κ^2 := by
  obtain ⟨x0, -, s2⟩ := w.power_facts κ 0
  obtain ⟨p2, l2, s3⟩ := w.power_facts κ 1
  obtain ⟨p3, l3, s4⟩ := w.power_facts κ 2
  obtain ⟨p4, l4, s5⟩ := w.power_facts κ 3
  obtain ⟨p5, l5, -⟩ := w.power_facts κ 4
  simp only [loopPoly, Nat.reduceAdd, zero_add, ← w.power_one] at *
  generalize w.power κ 1 = x, w.power κ 2 = y, w.power κ 3 = z, w.power κ 4 = u, w.power κ 5 = v at *
  have b1 : |x*(y-z)| ≤ x*x := by
    rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul_of_nonneg_left (abs_sub_le_of_nonneg_of_le p2 l2 p3 l3) x0
  have b2 : |z-u| ≤ x*x := abs_sub_le_of_nonneg_of_le p3 s3 p4 s4
  have b3 : |(x-y)*y| ≤ x*x := by
    rw [abs_mul, abs_of_nonneg p2]
    exact mul_le_mul (abs_sub_le_of_nonneg_of_le x0 le_rfl p2 l2) l2 p2 x0
  have b4 : |x*z| ≤ x*x := by rw [abs_mul, abs_of_nonneg x0, abs_of_nonneg p3]; gcongr
  have b5 : |l*(u-v)| ≤ x*x := by
    rw [abs_mul, abs_of_nonneg l0]
    exact (mul_le_of_le_one_left (abs_nonneg _) l1).trans (abs_sub_le_of_nonneg_of_le p4 s4 p5 s5)
  have key (E : ℝ) (hE : |E| ≤ 20*(x*x)) : |l*E| ≤ 20*l*x^2 := by
    rw [abs_mul, abs_of_nonneg l0]; nlinarith [mul_le_mul_of_nonneg_left hE l0]
  rw [abs_le] at b1 b2 b3 b4 b5
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine le_of_eq_of_le (congrArg _ ?_) (key (-(2*(x*(y-z))+(x-y)*y-x*z)+l*(u-v)) (abs_le.2 ?_))
    · ring
    · constructor <;> linarith [b1.1, b1.2]
  · refine le_of_eq_of_le (congrArg _ ?_) (key (-(2*(2*(x*(y-z))+4*(z-u)+(x-y)*y-x*z))+4*(l*(u-v))) (abs_le.2 ?_))
    · ring
    · constructor <;> linarith [b1.1, b1.2]

/-- **The difference of two exponentials** against the main term -(x-x₀)D, from below. -/
lemma main_lower {M x x₀ D : ℝ} (M0 : 0 < M) (hx : 0 ≤ x) (h0 : 0 ≤ x₀) (h1 : x₀ ≤ 4/3*M) (hD : x^2+3/4*M^2 ≤ D) :
    (x-x₀)^2*M/16 ≤ (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)*D) := by
  have D0 : 0 < D := by nlinarith [sq_nonneg x, pow_pos M0 2]
  -- e^(-λx)-e^(-λx₀) has size at least e^(-λx₀) λ|x-x₀|/(1+λ|x-x₀|)
  have e4 : 1/4 ≤ Real.exp (-(1/M)*x₀) := by
    have a : -(4/3) ≤ -(1/M)*x₀ := by
      have : 1/M*x₀ ≤ 1/M*(4/3*M) := by gcongr
      have e : 1/M*(4/3*M) = 4/3 := by field_simp
      linarith
    refine le_trans ?_ (Real.exp_le_exp.2 a)
    rw [Real.exp_neg, one_div]
    gcongr
    have b := Real.exp_one_lt_d9
    have c : Real.exp (4/3)^3 ≤ 4^3 := by
      rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ)*(4/3) = (4:ℕ)*1 by norm_num, Real.exp_nat_mul]
      calc _ ≤ (2.7182818286:ℝ)^4 := by gcongr
        _ ≤ _ := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) c
  have size : M*(M+|x-x₀|) ≤ 4*D := by
    have : |x-x₀| ≤ x+4/3*M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left this M0.le, sq_nonneg (x-M)]
  have frac {s : ℝ} (hs : 0 ≤ s) : s/(M+s) ≤ 1-Real.exp (-(1/M)*s) := by
    have a := Real.add_one_le_exp (1/M*s)
    have e : Real.exp (-(1/M)*s) ≤ M/(M+s) := by
      rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      refine le_trans (le_of_eq ?_) a
      field_simp; ring
    have : s/(M+s) = 1-M/(M+s) := by field_simp; ring
    linarith
  -- both signs of x-x₀ give the same bound
  have low : |x-x₀|/(M+|x-x₀|)/4*|x-x₀| ≤ (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)) := by
    have split (y s : ℝ) : Real.exp (-(1/M)*(y+s)) = Real.exp (-(1/M)*y)*Real.exp (-(1/M)*s) := by
      rw [← Real.exp_add]; congr 1; ring
    rcases le_total x₀ x with l | l
    · have s := sub_nonneg.2 l
      have f := frac s
      have p : 0 ≤ (x-x₀)/(M+(x-x₀)) := by positivity
      have := split x₀ (x-x₀)
      rw [add_sub_cancel] at this
      rw [abs_of_nonneg s, this]
      have : (x-x₀)/(M+(x-x₀))/4 ≤ Real.exp (-(1/M)*x₀)*(1-Real.exp (-(1/M)*(x-x₀))) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this s]
    · have s := sub_nonneg.2 l
      have f := frac s
      have p : 0 ≤ (x₀-x)/(M+(x₀-x)) := by positivity
      have q := split x (x₀-x)
      rw [add_sub_cancel] at q
      have e4' : 1/4 ≤ Real.exp (-(1/M)*x) :=
        e4.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (neg_nonpos.2 (by positivity))))
      rw [abs_sub_comm, abs_of_nonneg s, q]
      have : (x₀-x)/(M+(x₀-x))/4 ≤ Real.exp (-(1/M)*x)*(1-Real.exp (-(1/M)*(x₀-x))) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this s]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right low D0.le).trans_eq (by ring))
  have q0 : 0 < M+|x-x₀| := by positivity
  rw [← sq_abs (x-x₀)]
  have : |x-x₀|/(M+|x-x₀|)/4*|x-x₀| *D = |x-x₀|^2*D/(4*(M+|x-x₀|)) := by field_simp
  rw [this, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left size (sq_nonneg |x-x₀|)]

/-- The errors are half of the main term, up to O((x²+M²)/M). -/
lemma main_upper {M x x₀ D : ℝ} (M0 : 0 < M) (hx : 0 ≤ x) (h0 : 0 ≤ x₀) (hD : x^2+3/4*M^2 ≤ D) :
    |Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀)| *(7*x^2+M^2/27) ≤
      (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)*D)/2+14*(7*x^2+M^2/27)/M := by
  have D0 : 0 < D := by nlinarith [sq_nonneg x, pow_pos M0 2]
  have sgn : (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)) =
      |Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀)| *|x-x₀| := by
    have m {a b : ℝ} (h : a ≤ b) : Real.exp (-(1/M)*b) ≤ Real.exp (-(1/M)*a) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 (by positivity)))
    rcases le_total x₀ x with l | l
    · rw [abs_of_nonpos (sub_nonpos.2 (m l)), abs_of_nonneg (sub_nonneg.2 l)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 (m l)), abs_of_nonpos (sub_nonpos.2 l)]
  have lip : |Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀)| ≤ |x-x₀|/M := by
    have one {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : Real.exp (-(1/M)*a)-Real.exp (-(1/M)*b) ≤ (b-a)/M := by
      have e : Real.exp (-(1/M)*b) = Real.exp (-(1/M)*a)*Real.exp (-((b-a)/M)) := by
        rw [← Real.exp_add]; congr 1; ring
      have l1 : Real.exp (-(1/M)*a) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (by positivity)) ha)
      have l2 := Real.add_one_le_exp (-((b-a)/M))
      have l3 : 0 ≤ (b-a)/M := div_nonneg (sub_nonneg.2 h) M0.le
      rw [e]
      nlinarith [Real.exp_pos (-(1/M)*a)]
    have m {a b : ℝ} (h : a ≤ b) : Real.exp (-(1/M)*b) ≤ Real.exp (-(1/M)*a) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 (by positivity)))
    rcases le_total x₀ x with l | l
    · rw [abs_of_nonpos (sub_nonpos.2 (m l)), abs_of_nonneg (sub_nonneg.2 l), neg_sub]; exact one h0 l
    · rw [abs_of_nonneg (sub_nonneg.2 (m l)), abs_of_nonpos (sub_nonpos.2 l), neg_sub]; exact one hx l
  rw [show (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)*D) =
    (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀))*D by ring, sgn]
  have H0 := abs_nonneg (Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))
  generalize |Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀)| = H at *
  have B0 : 0 ≤ 7*x^2+M^2/27 := by positivity
  rcases le_total 14 |x-x₀| with l | l
  · have a : 7*x^2+M^2/27 ≤ |x-x₀| *D/2 := by nlinarith [mul_le_mul l hD (by positivity) (abs_nonneg _), sq_nonneg M]
    have b : 0 ≤ 14*(7*x^2+M^2/27)/M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a H0]
  · have a : H ≤ 14/M := lip.trans (by gcongr)
    have b : 0 ≤ H*|x-x₀| *D/2 := by positivity
    have c : H*(7*x^2+M^2/27) ≤ 14/M*(7*x^2+M^2/27) := by gcongr
    rw [show 14*(7*x^2+M^2/27)/M = 14/M*(7*x^2+M^2/27) by ring]
    linarith

/-- The cubic at λ = 0 bounds x². -/
lemma square_bound {M x q P : ℝ} (M1 : 1 ≤ M) (hx : 0 ≤ x) (hq : q ≤ M^2)
    (hP : P ≤ M^3+q*x-x^3+7*x^2) : x^2*M ≤ 92*M^3-P := by
  have M0 : 0 < M := one_pos.trans_le M1
  have key : 0 ≤ (x-11/2*M)^2*(x+3*M) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hq hx, mul_nonneg (sq_nonneg x) (sub_nonneg.2 M1),
    mul_nonneg hx (sq_nonneg M)]

/-- **The pointwise inequality.** Both integrands of the loop equation on the right have mean zero. -/
lemma pointwise (h : Kind N ϑ) {t θ : ℝ} (ht : 1 ≤ t) (hθ : |θ|^3 ≤ t^2) (w : Cloud) :
    (w.trace (t^3)-(t^4+θ*t^2/3))^2*t^4 ≤ 32*(loop ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 (1/t^4) (w.power (t^3))-
      (Real.exp (-(1/t^4)*(t^4+θ*t^2/3))+118/(t^4)^2)*loopPoly ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 0 (w.power (t^3)))
      +350000*t^4 := by
  have t0 : 0 < t := one_pos.trans_le ht
  have M1 : 1 ≤ t^4 := one_le_pow₀ ht
  have θ1 : |θ| ≤ t^2 := by
    rcases le_total |θ| 1 with l | l
    · exact l.trans (one_le_pow₀ ht)
    · exact (le_self_pow₀ l three_ne_zero).trans hθ
  have θt : |θ*t^2| ≤ t^4 := by
    rw [abs_mul, abs_of_pos (pow_pos t0 2), show t^4 = t^2*t^2 by ring]; gcongr
  have x0 : 0 ≤ w.trace (t^3) := by rw [← w.power_one]; exact (w.power_facts (t^3) 0).1
  have free := free_bound h ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) (t^3) w
  have tilt := tilt_bound h ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) (t^3) (l := 1/t^4) (by positivity)
    (by rw [div_le_one (by positivity)]; exact M1) w
  rw [loop, w.power_one]
  generalize loopPoly ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 (1/t^4) (w.power (t^3)) = Pl,
    loopPoly ϑ ((t^3)^4*(1/1)) ((t^3)^2*(θ/1)) 0 0 (w.power (t^3)) = P0, w.trace (t^3) = x at *
  have hx₀ : 2/3*t^4 ≤ t^4+θ*t^2/3 ∧ t^4+θ*t^2/3 ≤ 4/3*t^4 := by
    rw [abs_le] at θt; constructor <;> linarith
  set x₀ := t^4+θ*t^2/3 with hx₀'
  have x₀0 : 0 ≤ x₀ := le_trans (by positivity) hx₀.1
  let D := x^2+x*x₀+x₀^2-t^6*θ
  have hD : x^2+3/4*(t^4)^2 ≤ D := by
    have : x₀^2-t^6*θ-3/4*(t^4)^2 = (t^4/2-θ*t^2/3)^2 := by rw [hx₀']; ring
    simp only [D]
    nlinarith [mul_nonneg x0 x₀0, sq_nonneg (t^4/2-θ*t^2/3)]
  have cubic : (t^3)^4*(1/1)+(t^3)^2*(θ/1)*x-x^3 = -(x-x₀)*D-θ^3*t^6/27 := by simp only [D, hx₀']; ring
  have rest : |θ^3*t^6/27| ≤ (t^4)^2/27 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (pow_pos t0 6), abs_of_pos (by norm_num : (0:ℝ) < 27),
      show (t^4)^2 = t^2*t^6 by ring]
    gcongr
  have lower := main_lower (pow_pos t0 4) x0 x₀0 hx₀.2 hD
  have upper := main_upper (pow_pos t0 4) x0 x₀0 hD
  have sq := square_bound (P := P0) (q := (t^3)^2*(θ/1)) M1 x0 (by
      have := (le_abs_self _).trans θt
      calc (t^3)^2*(θ/1) = t^4*(θ*t^2) := by ring
        _ ≤ t^4*t^4 := by gcongr
        _ = _ := by ring) (by
      have := (abs_le.1 free).2
      calc P0 ≤ (t^3)^4*(1/1)+(t^3)^2*(θ/1)*x-x^3+7*x^2 := by linarith
        _ = _ := by ring)
  rw [cubic] at free
  generalize t^4 = M at *
  have M0 : 0 < M := one_pos.trans_le M1
  have e1 : Real.exp (-(1/M)*x) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) x0)
  have e0 := Real.exp_pos (-(1/M)*x)
  -- the two error terms
  have E1 : |Real.exp (-(1/M)*x)*(Pl-P0)| ≤ 20*x^2/M := by
    rw [abs_mul, abs_of_pos e0]
    calc _ ≤ 1*(20*(1/M)*x^2) := by gcongr
      _ = _ := by ring
  have E2 : |(Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(P0-(-(x-x₀)*D))| ≤
      |Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀)| *(7*x^2+M^2/27) := by
    rw [abs_mul]
    gcongr
    calc _ = |(P0-(-(x-x₀)*D-θ^3*t^6/27))+-(θ^3*t^6/27)| := by congr 1; ring
      _ ≤ 7*x^2+M^2/27 := (abs_add_le _ _).trans (add_le_add free (by rwa [abs_neg]))
  have sq' : 118*x^2/M ≤ 118/M^2*(92*M^3-P0) := by
    calc _ = 118/M^2*(x^2*M) := by field_simp
      _ ≤ _ := by gcongr
  have big : 118/M^2*(92*M^3-P0) = 10856*M-118/M^2*P0 := by field_simp; ring
  have split : 14*(7*x^2+M^2/27)/M = 98*x^2/M+14/27*M := by field_simp; ring
  have split' : 118*x^2/M = 98*x^2/M+20*x^2/M := by ring
  have E1' := (abs_le.1 E1).1
  have E2' := (abs_le.1 E2).1
  have id : Real.exp (-(1/M)*x)*Pl-(Real.exp (-(1/M)*x₀)+118/M^2)*P0 =
      Real.exp (-(1/M)*x)*(Pl-P0)+(Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(P0-(-(x-x₀)*D))
      +(Real.exp (-(1/M)*x)-Real.exp (-(1/M)*x₀))*(-(x-x₀)*D)-118/M^2*P0 := by ring
  rw [id]
  linarith

end algebra

end SparseEdge.Radius
