module

public import SparseEdge.Tools.Scale
public import SparseEdge.Vertex.Scalar
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # One deleted vertex: the scalar expansion

Let `X = C/(|z-e|²+AC)` be the diagonal entry at the deleted vertex and let `b-B` be the increment of the trace. The
product `f(b) (X-b)` is expanded around `B`, with the value `F` and the slope `p` of `f` at `B`. The result
`opening` is linear in the mixed forms `e` and `v`, up to the term `A C²`. The remainder is quadratic in the mixed
forms and linear in the product `AC` (`opening_error`). The square of `X` is compared with `C²` in `square_error`. -/
noncomputable section
open scoped ComplexConjugate
namespace SparseEdge.TraceLaw
open MicroLaw.Balance

/-- The expansion of `f(b) (X-b)` with the value `F` and the slope `p` of `f` at `B`. -/
def opening (z : ℂ) (h B F p A C : ℝ) (e v : ℂ) : ℝ :=
  F*(C/‖z‖^2-B+C*((2*(conj z*e).re-A*C)/(‖z‖^2)^2)+h*((conj z*v).re/‖z‖^2))-
    p*(h*((conj z*v).re/‖z‖^2))*(C/‖z‖^2-B)

variable {z e v : ℂ} {A C Θ B X b h s F F' p a : ℝ}

/-- **The expansion at a regular vertex.** -/
theorem opening_error (hz : |‖z‖^2-1| ≤ 1/4) (he : ‖e‖ ≤ 1/4) (A0 : 0 ≤ A) (C0 : 0 ≤ C) (P1 : A*C ≤ 1)
    (hΘ : |Θ| ≤ A*C) (hX : X = C/(‖z-e‖^2+A*C)) (hb : b-B = h*jump z e v (A*C) Θ) (h0 : 0 < h) (hs : h ≤ s)
    (B0 : 0 ≤ B) (Bs : B ≤ s) (gap : |b-B| ≤ s/2) (hF : |F| ≤ a*s) (hp : |p| ≤ a)
    (rem : |F'-F-p*(b-B)| ≤ a*(|b-B|^2/s)) :
    |F'*(X-b)-opening z h B F p A C e v| ≤
      200*(|F| *(C*(‖e‖^2+(A*C)^2)))+1100*(a*h*((C+s)*(‖e‖^2+‖v‖^2+A*C))) := by
  have P0 : 0 ≤ A*C := mul_nonneg A0 C0
  have s0 : 0 < s := h0.trans_le hs
  have a0 : 0 ≤ a := (abs_nonneg _).trans hp
  obtain ⟨-,q1,-⟩ := unit_norm hz
  have q0 : 0 < ‖z‖^2 := by linarith
  have e0 := norm_nonneg e
  have v0 := norm_nonneg v
  obtain ⟨j1,j2⟩ := jump_bounds (v := v) hz he P0 hΘ
  obtain ⟨i1,i2⟩ := reciprocal hz he P0
  have den := (denom hz he P0).1
  unfold cost at j2
  generalize hP : A*C = P at *
  -- the increment `δ` with its linear part `τ`, and the increment `w` of the entry with its linear part `l`
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = b-B := ⟨_,rfl⟩
  obtain ⟨τ,hτ⟩ : ∃ τ, τ = h*((conj z*v).re/‖z‖^2) := ⟨_,rfl⟩
  obtain ⟨w,hw⟩ : ∃ w, w = X-C/‖z‖^2 := ⟨_,rfl⟩
  obtain ⟨l,hl⟩ : ∃ l, l = C*((2*(conj z*e).re-P)/(‖z‖^2)^2) := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m, m = C/‖z‖^2-B := ⟨_,rfl⟩
  rw [← hδ] at rem gap hb
  have PP : P^2 ≤ P := pow_le_of_le_one P0 P1 two_ne_zero
  have δ1 : |δ| ≤ 6*h*(P+‖v‖) := by
    rw [hb]; exact (Size.mul (abs_of_pos h0).le j1).trans_eq (by ring)
  have δ2 : |δ+τ| ≤ 102*h*(‖e‖^2+‖v‖^2+P) := by
    have t : |Θ/‖z‖^2| ≤ 4/3*P := by
      rw [abs_div,abs_of_pos q0,div_le_iff₀ q0]; linarith only [mul_le_mul_of_nonneg_left q1 P0,hΘ]
    rw [hb,hτ,show h*jump z e v P Θ+h*((conj z*v).re/‖z‖^2) =
      h*(jump z e v P Θ-(Θ-(conj z*v).re)/‖z‖^2+Θ/‖z‖^2) by ring,mul_comm 102 h,mul_assoc]
    refine Size.mul (abs_of_pos h0).le ((Size.add j2 t).trans ?_)
    linarith only [PP,P0,sq_nonneg ‖e‖,sq_nonneg ‖v‖]
  have w1 : |w| ≤ 16*C*(‖e‖+P) := by
    rw [hw,hX,show C/(‖z-e‖^2+P)-C/‖z‖^2 = C*(1/(‖z-e‖^2+P)-1/‖z‖^2) by ring]
    exact (Size.mul (abs_of_nonneg C0).le i1).trans_eq (by ring)
  have w2 : |w-l| ≤ 200*(C*(‖e‖^2+P^2)) := by
    rw [hw,hl,hX,show C/(‖z-e‖^2+P)-C/‖z‖^2-C*((2*(conj z*e).re-P)/(‖z‖^2)^2) =
      C*(1/(‖z-e‖^2+P)-1/‖z‖^2-(2*(conj z*e).re-P)/(‖z‖^2)^2) by ring]
    exact (Size.mul (abs_of_nonneg C0).le i2).trans_eq (by ring)
  have m1 : |m| ≤ 2*(C+s) := by
    have : C/‖z‖^2 ≤ 2*C := by rw [div_le_iff₀ q0]; linarith only [mul_le_mul_of_nonneg_left q1 C0,C0]
    have : 0 ≤ C/‖z‖^2 := by positivity
    rw [hm,abs_le]; constructor <;> linarith
  have x1 : |m+w-δ| ≤ 6*(C+s) := by
    have : 0 ≤ X := by rw [hX]; positivity
    have : X ≤ 4*C := by rw [hX,div_le_iff₀ (by linarith)]; linarith only [mul_le_mul_of_nonneg_left den C0]
    have := abs_le.1 gap
    rw [hm,hw,abs_le]; constructor <;> linarith
  have split : F'*(X-b)-opening z h B F p A C e v =
      F*(w-l)-F*(δ+τ)+p*(δ+τ)*m+p*δ*(w-δ)+(F'-F-p*δ)*(m+w-δ) := by
    rw [opening,hP,← hτ,← hl,← hm,show X-b = m+w-δ by rw [hm,hw,hδ]; ring]; ring
  -- products of two small quantities
  have E0 : 0 ≤ ‖e‖^2+‖v‖^2+P := by positivity
  have sq1 : (P+‖v‖)^2 ≤ 2*(‖e‖^2+‖v‖^2+P) := by linarith only [sq_nonneg (P-‖v‖),sq_nonneg ‖e‖,PP]
  have sq2 : (P+‖v‖)*(‖e‖+P) ≤ 2*(‖e‖^2+‖v‖^2+P) := by
    linarith only [sq_nonneg (‖v‖-‖e‖),sq_nonneg (P-‖v‖),sq_nonneg (P-‖e‖),PP,sq_nonneg ‖e‖,
      sq_nonneg ‖v‖]
  rw [split]
  generalize ‖e‖^2+‖v‖^2+P = E at *
  have CS : C ≤ C+s := by linarith
  have sS : s ≤ C+s := by linarith
  have hS := hs.trans sS
  have S0 : 0 < C+s := by linarith
  have t2 : |F*(δ+τ)| ≤ 102*(a*h*((C+s)*E)) := by
    calc _ ≤ a*s*(102*h*E) := Size.mul hF δ2
      _ = 102*(a*h*(s*E)) := by ring
      _ ≤ _ := by gcongr
  have t3 : |p*(δ+τ)*m| ≤ 204*(a*h*((C+s)*E)) :=
    (Size.mul (Size.mul hp δ2) m1).trans_eq (by ring)
  have t4 : |p*δ*(w-δ)| ≤ 264*(a*h*((C+s)*E)) := by
    calc _ ≤ a*(6*h*(P+‖v‖))*(16*C*(‖e‖+P)+6*h*(P+‖v‖)) := Size.mul (Size.mul hp δ1) (Size.sub w1 δ1)
      _ ≤ a*(6*h*(P+‖v‖))*(16*(C+s)*(‖e‖+P)+6*(C+s)*(P+‖v‖)) := by gcongr
      _ = a*h*(C+s)*(96*((P+‖v‖)*(‖e‖+P))+36*(P+‖v‖)^2) := by ring
      _ ≤ a*h*(C+s)*(96*(2*E)+36*(2*E)) := by gcongr
      _ = _ := by ring
  have t5 : |(F'-F-p*δ)*(m+w-δ)| ≤ 432*(a*h*((C+s)*E)) := by
    calc _ ≤ a*((6*h*(P+‖v‖))^2/s)*(6*(C+s)) := Size.mul (rem.trans (by gcongr)) x1
      _ = 216*(a*h*(C+s)*(h/s*(P+‖v‖)^2)) := by ring
      _ ≤ 216*(a*h*(C+s)*(1*(2*E))) := by gcongr; exact (div_le_one s0).2 hs
      _ = _ := by ring
  have t0 : 0 ≤ a*h*((C+s)*E) := by positivity
  refine (Size.add (Size.add (Size.add (Size.sub (Size.mul le_rfl w2) t2) t3) t4) t5).trans ?_
  linarith only [t0]

/-- The opening at an arbitrary vertex, for forms up to `N s`. -/
lemma opening_crude {N : ℝ} (hz : |‖z‖^2-1| ≤ 1/4) (N1 : 1 ≤ N) (s0 : 0 < s) (s1 : s ≤ 1) (A0 : 0 ≤ A)
    (AN : A ≤ N*s) (C0 : 0 ≤ C) (CN : C ≤ N*s) (hv : ‖v‖ ≤ N*s) (h0 : 0 ≤ h) (hs : h ≤ s) (B0 : 0 ≤ B)
    (Bs : B ≤ s) (hF : |F| ≤ a*s) (hp : |p| ≤ a) : |opening z h B F p A C e v| ≤ 30*(a*s^2*N^3*(1+‖e‖)) := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans hp
  obtain ⟨z1,q1,-⟩ := unit_norm hz
  have q0 : 0 < ‖z‖^2 := by linarith
  have e0 := norm_nonneg e
  have re (w : ℂ) : |(conj z*w).re| ≤ 9/8*‖w‖ := (re_conj_le z w).trans (by gcongr)
  have i1 : |1/‖z‖^2| ≤ 4/3 := by rw [abs_of_pos (by positivity),div_le_iff₀ q0]; linarith
  have P : |A*C| ≤ N^2 := by
    calc _ ≤ N*s*(N*s) := Size.mul (by rwa [abs_of_nonneg A0]) (by rwa [abs_of_nonneg C0])
      _ = N^2*s^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ s0.le s1)
  have m : |C/‖z‖^2-B| ≤ 3*(N*s) := by
    rw [div_eq_mul_one_div]
    calc _ ≤ N*s*(4/3)+N*s := Size.sub (Size.mul (by rwa [abs_of_nonneg C0]) i1)
          ((abs_of_nonneg B0).trans_le (Bs.trans (le_mul_of_one_le_left s0.le N1)))
      _ ≤ _ := by linarith only [mul_nonneg (zero_le_one.trans N1) s0.le]
  have t : |h*((conj z*v).re/‖z‖^2)| ≤ 2*(N*s) := by
    rw [div_eq_mul_one_div]
    calc _ ≤ 1*(9/8*(N*s)*(4/3)) := Size.mul ((abs_of_nonneg h0).trans_le (hs.trans s1))
          (Size.mul ((re v).trans (by gcongr)) i1)
      _ ≤ _ := by linarith only [mul_nonneg (zero_le_one.trans N1) s0.le]
  have t' : |h*((conj z*v).re/‖z‖^2)| ≤ 2*(N*s)*s := by
    rw [div_eq_mul_one_div]
    calc _ ≤ s*(9/8*(N*s)*(4/3)) := Size.mul ((abs_of_nonneg h0).trans_le hs)
          (Size.mul ((re v).trans (by gcongr)) i1)
      _ ≤ _ := by linarith only [mul_nonneg s0.le (mul_nonneg (zero_le_one.trans N1) s0.le)]
  have l : |C*((2*(conj z*e).re-A*C)/(‖z‖^2)^2)| ≤ N*s*((9/4*‖e‖+N^2)*(16/9)) := by
    rw [show (2*(conj z*e).re-A*C)/(‖z‖^2)^2 = (2*(conj z*e).re-A*C)*(1/‖z‖^2)^2 by ring]
    refine Size.mul (by rwa [abs_of_nonneg C0]) (Size.mul (Size.sub ?_ P) ((Size.pow i1 2).trans_eq (by norm_num)))
    exact (Size.mul abs_two.le (re e)).trans_eq (by ring)
  have N0 : 0 < N := by linarith
  have N3 : N ≤ N^3 := le_self_pow₀ N1 (by decide)
  have N2 : N^2 ≤ N^3 := pow_le_pow_right₀ N1 (by decide)
  unfold opening
  refine (Size.sub (Size.mul hF (Size.add (Size.add m l) t)) (Size.mul (Size.mul hp t') m)).trans ?_
  calc _ = a*s^2*(5*N+4*(N*‖e‖)+16/9*N^3+6*(N^2*s)) := by ring
    _ ≤ a*s^2*(5*N^3+4*(N^3*‖e‖)+16/9*N^3+6*(N^3*1)) := by gcongr
    _ ≤ a*s^2*(30*(N^3*(1+‖e‖))) := by
      gcongr; linarith only [pow_pos N0 3,mul_nonneg (pow_pos N0 3).le e0]
    _ = _ := by ring

/-- The square of the diagonal entry at a regular vertex. -/
theorem square_error {τ : ℝ} (hz : |‖z‖^2-1| ≤ τ) (hτ : τ ≤ 1/4) (he : ‖e‖ ≤ 1/4) (A0 : 0 ≤ A) (C0 : 0 ≤ C)
    (hX : X = C/(‖z-e‖^2+A*C)) : |X^2-C^2| ≤ 80*C^2*(‖e‖+A*C+τ) := by
  have P0 : 0 ≤ A*C := mul_nonneg A0 C0
  have z4 := hz.trans hτ
  obtain ⟨-,q1,-⟩ := unit_norm z4
  have q0 : 0 < ‖z‖^2 := by linarith
  have i1 := (reciprocal z4 he P0).1
  have den := (denom z4 he P0).1
  have u : |1/‖z‖^2-1| ≤ 2*τ := by
    rw [div_sub_one q0.ne',abs_div,abs_sub_comm,abs_of_pos q0,div_le_iff₀ q0]
    linarith only [mul_le_mul_of_nonneg_left q1 ((abs_nonneg _).trans hz),hz,(abs_nonneg _).trans hz]
  have X1 : |X+C| ≤ 5*C := by
    have : 0 ≤ X := by rw [hX]; positivity
    rw [abs_of_nonneg (by linarith),hX,← le_sub_iff_add_le,div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left den C0]
  have X2 : |X-C| ≤ C*(16*(‖e‖+A*C)+2*τ) := by
    rw [show X-C = C*((1/(‖z-e‖^2+A*C)-1/‖z‖^2)+(1/‖z‖^2-1)) by rw [hX]; ring]
    exact Size.mul (abs_of_nonneg C0).le (Size.add i1 u)
  rw [show X^2-C^2 = (X+C)*(X-C) by ring]
  refine (Size.mul X1 X2).trans ?_
  have : 0 ≤ C^2*τ := mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hz)
  linarith only [this]

/-! ### The two errors for small forms

The forms are at most `L³s`, where the slack `L` is large and `s` is much smaller than every power of `1/L`. -/

section small
variable {L θ E V : ℝ} (L1 : 100 ≤ L) (s0 : 0 < s) (small : s ≤ 1/L^38) (C0 : 0 ≤ C) (C1 : C ≤ L^3*s)
include L1 s0 small C0 C1

/-- The error of `opening_error`, with the factor `1/s³` of the test. -/
lemma first_small (a0 : 0 ≤ a) (hθ : h ≤ θ*s) (A0 : 0 ≤ A) (A1 : A ≤ L^3*s) (E0 : 0 ≤ E) (V0 : 0 ≤ V)
    (hF : |F| ≤ a/s^3) :
    200*(|F| *(C*(E+(A*C)^2)))+1100*(a/s^4*h*((C+s)*(E+V+A*C))) ≤
      a/s^3*(200*(C*(E+V))+1100*(θ*((C+s)*(E+V+A*C))))+1/L*(|F| *s^3) := by
  have L0 : 0 < L := by linarith
  have m1 : |F| *(C*E) ≤ a/s^3*(C*(E+V)) := by gcongr; linarith
  have m2 : 200*(|F| *(C*(A*C)^2)) ≤ 1/L*(|F| *s^3) := by
    calc _ ≤ 200*(|F| *(L^3*s*(L^3*s*(L^3*s))^2)) := by gcongr
      _ = |F| *s^3*(200*L^15*s^2) := by ring
      _ ≤ |F| *s^3*(1/L) := by gcongr; scale
      _ = _ := by ring
  have m3 : a/s^4*h*((C+s)*(E+V+A*C)) ≤ a/s^3*(θ*((C+s)*(E+V+A*C))) := by
    calc _ ≤ a/s^4*(θ*s)*((C+s)*(E+V+A*C)) := by gcongr
      _ = _ := by field_simp
  linarith only [m1,m2,m3]

/-- The error of the second test, in terms of the bounds for each difference. -/
lemma second_small {Ψ Ψ' D D' ε δ P τ : ℝ} (ε0 : 0 ≤ ε) (P0 : 0 ≤ P) (τ0 : 0 ≤ τ) (hΨ : |Ψ| ≤ L/s^2)
    (hδ : δ ≤ 12*L^3*h*s) (h0 : 0 ≤ h) (lip : |Ψ'-Ψ| ≤ 2*(L/s^2*(δ/s))) (cap : |D'-X^2| ≤ (L*s)^2)
    (diag : |D'-D| ≤ L^4*h*s^2) (hτ : τ ≤ 1/L^100) (P1 : P ≤ L^6*s^2)
    (square : |X^2-C^2| ≤ 80*C^2*(ε+P+τ)) :
    |Ψ'*(D'-X^2)-Ψ*(D-C^2)| ≤ 1/L*(|Ψ| *s^2)+L^17*ε^2+L^8*h := by
  have L0 : 0 < L := by linarith
  have t1 : |(Ψ'-Ψ)*(D'-X^2)| ≤ 24*L^6*h := by
    calc _ ≤ 2*(L/s^2*(12*L^3*h*s/s))*(L*s)^2 := Size.mul (lip.trans (by gcongr)) cap
      _ = _ := by field_simp; ring
  have t2 : |Ψ*(D'-D)| ≤ L^5*h := (Size.mul hΨ diag).trans_eq (by field_simp)
  have t3 : |Ψ*(X^2-C^2)| ≤ 1/L*(|Ψ| *s^2)+L^17*ε^2 := by
    have fine : 80*L^6*(P+τ) ≤ 1/(2*L) := by
      calc _ ≤ 80*L^6*(L^6*s^2+1/L^100) := by gcongr
        _ = 80*L^12*s^2+80*L^6/L^100 := by ring
        _ ≤ 1/(4*L)+1/(4*L) := by gcongr ?_+?_ <;> scale
        _ = _ := by ring
    have mixed : 80*L^6*ε ≤ 1/(2*L)+3200*L^13*ε^2 := by
      have : 0 ≤ (1/L-80*L^6*ε)^2*L/2 := by positivity
      have e : (1/L-80*L^6*ε)^2*L/2 = 1/(2*L)+3200*L^13*ε^2-80*L^6*ε := by field_simp; ring
      linarith
    have total : |X^2-C^2| ≤ s^2*(1/L+3200*L^13*ε^2) := by
      calc _ ≤ 80*(L^3*s)^2*(ε+P+τ) := square.trans (by gcongr)
        _ = s^2*(80*L^6*ε+80*L^6*(P+τ)) := by ring
        _ ≤ s^2*(1/(2*L)+3200*L^13*ε^2+1/(2*L)) := by gcongr
        _ = _ := by ring
    have big : L*(3200*L^13*ε^2) ≤ L^17*ε^2 := by
      calc _ = 3200*L^14*ε^2 := by ring
        _ ≤ L^2*L^14*ε^2 := by gcongr; nlinarith
        _ = L^16*ε^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) (sq_nonneg ε)
    calc _ ≤ |Ψ| *(s^2*(1/L+3200*L^13*ε^2)) := Size.mul le_rfl total
      _ = 1/L*(|Ψ| *s^2)+|Ψ| *s^2*(3200*L^13*ε^2) := by ring
      _ ≤ 1/L*(|Ψ| *s^2)+L/s^2*s^2*(3200*L^13*ε^2) := by gcongr
      _ = 1/L*(|Ψ| *s^2)+L*(3200*L^13*ε^2) := by field_simp
      _ ≤ _ := by gcongr
  have pay : 24*L^6*h+L^5*h ≤ L^8*h := by
    have : L^5 ≤ L^6 := pow_le_pow_right₀ (by linarith) (by decide)
    calc _ ≤ 24*L^6*h+L^6*h := by gcongr
      _ = 25*(L^6*h) := by ring
      _ ≤ L^2*(L^6*h) := by gcongr; nlinarith
      _ = _ := by ring
  rw [show Ψ'*(D'-X^2)-Ψ*(D-C^2) = (Ψ'-Ψ)*(D'-X^2)+Ψ*(D'-D)-Ψ*(X^2-C^2) by ring]
  refine (Size.sub (Size.add t1 t2) t3).trans ?_
  linarith only [pay]
end small

end SparseEdge.TraceLaw
