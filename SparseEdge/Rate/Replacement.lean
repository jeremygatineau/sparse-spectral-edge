module

public import SparseEdge.Noise.Generator
public import SparseEdge.Noise.TypicalRates
public import SparseEdge.Process.Endpoint
public import SparseEdge.Rows.Correlation

@[expose] public section


/-! # The replacement of the sparse entries with a rate

The comparison of `Noise/Replace` and the decorrelation of `Rows/Correlation` have explicit errors. Here they are used at
all times T ≤ n^(1/8) for the widths tη, uniformly for n^(-1/64) ≤ t ≤ 1. The constant of the comparison grows at most
like t⁻². In the decorrelation the inverse width U = 1/t costs three powers (`correlation_rate`). Resonant entries are controlled at the
auxiliary width aυ with υ = t^(3/2) n^(3/8) w⁻⁶, where w = n^ζ is a small power of n. Up to powers of w this is the largest
width at which a resonant entry at the width taη is still large, and it gives the error n^(-1/4)/t per unit time.

* `wide_rate`: the count with noise at the auxiliary width.
* `replacement_rate`: the error of the replacement is at most C t⁻⁵ T w⁴⁷ n^(-1/4). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff ComplexConjugate NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Green Resolvent Drift Replace
open SingularValues hiding scale
open Closing hiding rate
open Replace.Decor hiding mass

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-- A subpower function is at most n^ζ. -/
lemma subpower_small {c : ℕ → ℝ} (hc : Micro.Subpower c) {ζ : ℝ} (hζ : 0 < ζ) : ∀ᶠ n : ℕ in atTop, c n ≤ (n:ℝ)^ζ := by
  filter_upwards [(hc ζ hζ).eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n h hn
  exact (div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).1 h

/-- **The weighted correlation at the widths tη.** -/
theorem correlation_rate {d : ℝ} (hd : 1 < d) (he : ∀ r j, 0 < η r j) {z : Γ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ}
    (A : Apart z Z α g) : ∃ D : ℕ → ℝ, Micro.Subpower D ∧ (∀ n, 0 ≤ D n) ∧ ∀ᶠ n : ℕ in atTop, ∀ t,
    (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 → ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)),
      noisy d (((n:ℝ)^(-(1/4):ℝ))^3) (fun r => z r n) Z n s (skew (fun r j => t*η r j) Z) ≤
        (Fintype.card (Σ r, J r))^2*(2*(D n^47/t^3*(n:ℝ)^(-(1/4):ℝ))) := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨c, hc, hb⟩ := noisy_diagonals hd A.pos
  obtain ⟨D, sD, D1, hD⟩ := exists_large hd A.gap hc (hb.mono fun n h => h.1)
    (H := fun l : Σ r, J r => η l.1 l.2) fun l => he l.1 l.2
  refine ⟨D, sD, fun n => by linarith [D1 n], ?_⟩
  have kd : ∀ᶠ n in atTop, ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖z r n^2-1‖ := eventually_all.2 fun r => by
    rcases A.kind r with k | ⟨k, h⟩
    · exact Eventually.of_forall fun n => .inl k
    · filter_upwards [h] with n h using .inr ⟨k, h⟩
  filter_upwards [hb, hD, (Micro.sp_const 1 α A.pos).eventually_le_const (half_pos sd), A.circle, A.pair, kd,
    eventually_gt_atTop 0, subpower_small sD (by norm_num : (0:ℝ) < 1/64)]
    with n hb ⟨L, W⟩ near hz hp hk hn Dx t t0 t1 s hs
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have D0 : 0 < D n := by linarith [D1 n]
  have narrow : D n^9*(n:ℝ)^(-(1/4):ℝ)*(1/t) ≤ 1 := by scale [n1, Dx, t0, D0]
  have W' (l : Σ r, J r) : t*η l.1 l.2*(1/t) ≤ D n ∧ 1 ≤ D n*(1/t)*(t*η l.1 l.2) := by
    exact ⟨le_trans (le_of_eq (by field_simp)) (W l).1, (W l).2.trans_eq (by field_simp)⟩
  have sν : s*(n:ℝ)^(-(1/4):ℝ) ≤ 1 := by
    calc _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(-(1/4):ℝ) := by have := hs.2; gcongr
      _ ≤ 1 := by scale [n1]
  choose v hv hzv using hz
  rw [show D n^47/t^3 = D n^47*(1/t)^3 by rw [div_pow,one_pow]; ring]
  refine corr_finite_at (η := fun r j => t*η r j) L hn (fun r j => mul_pos tp (he r j)) ((one_le_div tp).2 t1) narrow W' hs.1 sν (fun r => ?_)
    (fun l => ?_) hp hk
  · have t := norm_le_insert' (z r n) (v r)
    have := hzv r
    rw [hv] at t; linarith
  · exact diagonal_of_noisy L hs.1 sν (hb.2 s hs.1 (z l.1 n) (v l.1) (hv _) (hzv _) _
      (mul_pos (pow_pos L.hν 3) (mul_pos tp (he _ _))) (Z l.1) (_*√s) 7)

/-- The constant of the comparison grows at most like t⁻². -/
lemma rate_scaled (he : ∀ r j, 0 < η r j) {L ρ t : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (ht : 0 < t) (t1 : t ≤ 1) :
    rate (fun r j => t*η r j) L ρ ≤ rate η L ρ/t^2 := by
  have t2 : t^2 ≤ 1 := pow_le_one₀ ht.le t1
  have m : mass (fun r j => t*η r j) ρ ≤ mass η ρ/t^2 := by
    unfold mass
    rw [add_div, sum_div]
    refine add_le_add ((one_le_div (by positivity)).2 t2) (sum_le_sum fun l _ => ?_)
    have h := he l.1 l.2
    dsimp only
    generalize η l.1 l.2 = w at h
    have e1 : (2*(ρ+2)/(t*w))^2+2*(ρ+2)/(t*w)^2 = ((2*(ρ+2)/w)^2+2*(ρ+2)/w^2)/t^2 := by field_simp
    have e2 : 4*ρ/(t*w) ≤ 4*ρ/w/t^2 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [mul_comm t, sq]; gcongr; exact mul_le_of_le_one_left ht.le t1
    have e3 : (128:ℝ) ≤ 128/t^2 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [e1, add_div _ (128:ℝ), add_div _ (4*ρ/w)]
    linarith
  unfold rate
  calc _ ≤ 10^9*L*((1+2*ρ)^8*(mass η ρ/t^2)) := by gcongr
    _ = _ := by ring

/-- The auxiliary width, in units of a = n^(-3/4). -/
def auxWidth (n t w : ℝ) : ℝ := t^(3/2:ℝ)*n^(3/8:ℝ)/w^6
/-- The bound for the count there. -/
def auxCount (n t w : ℝ) : ℝ := t^2*n^(1/2:ℝ)/w^6
/-- The error per unit time, up to constants and the factor t⁻² of the comparison. -/
def unitError (n t w : ℝ) : ℝ := w^47/t^3*n^(-(1/4):ℝ)

/-- The diagonal bound at the widths tη. -/
lemma diag_low {n : ℕ} {t w c x ρ : ℝ} (n1 : 1 ≤ (n:ℝ)) (tp : 0 < t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (x0 : 0 < x)
    (b : c*((1+(ρ+3))/x+x) ≤ w) : diagLimit n (((n:ℝ)^(-(1/4):ℝ))^3) (t*x) c (ρ+3) ≤ w/(t*n) := by
  have n0 : (0:ℝ) < n := by linarith
  unfold diagLimit
  have a1 : (((n:ℝ)^(-(1/4):ℝ))^3)^2*(t*x) ≤ x/(t*n) := by
    have : (((n:ℝ)^(-(1/4):ℝ))^3)^2*t ≤ 1/(t*n) := by scale [n1, t1, tp]
    calc _ = (((n:ℝ)^(-(1/4):ℝ))^3)^2*t*x := by ring
      _ ≤ 1/(t*n)*x := by gcongr
      _ = _ := by ring
  calc _ ≤ c*((1+(ρ+3))/(n*(t*x))+x/(t*n)) := by gcongr
    _ = c*((1+(ρ+3))/x+x)/(t*n) := by field_simp
    _ ≤ _ := by gcongr

/-- The diagonal bound at the auxiliary width. -/
lemma diag_aux {n : ℕ} {t w c : ℝ} (n1 : 1 ≤ (n:ℝ)) (w1 : 1 ≤ w) (tp : 0 < t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (c3 : c*3 ≤ w)
    (R1 : 1 ≤ auxCount n t w) : diagLimit n (((n:ℝ)^(-(1/4):ℝ))^3) (auxWidth n t w) c (auxCount n t w) ≤
      w*t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ) := by
  have n0 : (0:ℝ) < n := by linarith
  have w0 : 0 < w := by linarith
  have υ0 : 0 < auxWidth n t w := by unfold auxWidth; positivity
  unfold diagLimit
  have b1 : auxCount n t w/(n*auxWidth n t w) = t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ) := by unfold auxCount auxWidth; scale []
  have b2 : (((n:ℝ)^(-(1/4):ℝ))^3)^2*auxWidth n t w ≤ t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ) := by
    unfold auxWidth; scale [n1, w1, t1, tp]
  calc _ ≤ c*((auxCount n t w+auxCount n t w)/(n*auxWidth n t w)+t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ)) := by gcongr
    _ = c*3*(t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ)) := by rw [add_div, b1]; ring
    _ ≤ w*(t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ)) := by gcongr
    _ = _ := by ring

lemma unit_large {n t w : ℝ} (n1 : 1 ≤ n) (w1 : 1 ≤ w) (tp : 0 < t) (t1 : t ≤ 1) : n^(-(1/4):ℝ) ≤ unitError n t w := by
  unfold unitError; scale [n1, w1, t1, tp]

/-- The probability that a diagonal bound fails. -/
lemma risk_small {n : ℕ} {t w c s : ℝ} (n1 : 1 ≤ (n:ℝ)) (w1 : 1 ≤ w) (wn : w ≤ (n:ℝ)^(1/1000:ℝ)) (tp : 0 < t) (t1 : t ≤ 1)
    (c1 : c ≤ w) (s0 : 0 ≤ s) (s8 : s ≤ (n:ℝ)^(1/8:ℝ)) :
    diagRisk n c (((n:ℝ)^(-(1/4):ℝ))^3*√s) 5 ≤ (2+2*momC 6)*unitError n t w := by
  have nE := unit_large n1 w1 tp t1
  have n0 : (0:ℝ) < n := by linarith
  have mC := momC_nonneg 6
  unfold diagRisk
  rw [mul_pow (((n:ℝ)^(-(1/4):ℝ))^3), Real.sq_sqrt s0, add_mul]
  have e1 : w/n ≤ (n:ℝ)^(-(1/4):ℝ) := by scale [n1, w1, wn]
  have e2 : (n:ℝ)*(n*((((n:ℝ)^(-(1/4):ℝ))^3)^2*(n:ℝ)^(1/8:ℝ)))^(5+1) ≤ (n:ℝ)^(-(1/4):ℝ) := by scale [n1]
  refine add_le_add ?_ ?_
  · calc _ ≤ 2*(w/n) := by rw [← mul_div_assoc]; gcongr
      _ ≤ _ := by gcongr; exact e1.trans nE
  · calc _ ≤ 2*(n*(momC 6*(n*((((n:ℝ)^(-(1/4):ℝ))^3)^2*(n:ℝ)^(1/8:ℝ)))^(5+1))) := by gcongr
      _ = 2*momC 6*(n*(n*((((n:ℝ)^(-(1/4):ℝ))^3)^2*(n:ℝ)^(1/8:ℝ)))^(5+1)) := by ring
      _ ≤ _ := by gcongr; exact e2.trans nE

/-- The sum of all errors per unit time. -/
lemma budget {n : ℕ} {t w L ρ d T D I N : ℝ} (he : ∀ r j, 0 < η r j) (L0 : 0 ≤ L) (hρ : 0 ≤ ρ) (d0 : 0 < d) (n1 : 1 ≤ (n:ℝ))
    (w1 : 1 ≤ w) (tp : 0 < t) (t1 : t ≤ 1) (T0 : 0 < T) (T8 : T ≤ (n:ℝ)^(1/8:ℝ)) (D0 : 0 ≤ D)
    (Dw : D ≤ w) (I0 : 0 ≤ I) (N0 : 0 ≤ N) :
    T*(rate (fun r j => t*η r j) L ρ*(I*(2*(D^47/t^3*(n:ℝ)^(-(1/4):ℝ)))+((n:ℝ)^(-(1/4):ℝ))^3*√n+(T/√n+(T^2+2*d)/n)+
      (1+d^2)*(w/t*(n:ℝ)^(-(1/4):ℝ))+auxCount n t w/auxWidth n t w^2+N*unitError n t w)) ≤
      rate η L ρ*(I*2+1+(2+2*d)+(1+d^2)+1+N)/t^2*(T*unitError n t w) := by
  have n0 : (0:ℝ) < n := by linarith
  have w0 : 0 < w := by linarith
  have nE := unit_large n1 w1 tp t1
  have K0 : 0 ≤ rate η L ρ := by have := (mass_le he hρ).1; unfold rate; positivity
  have kt := rate_scaled he L0 hρ tp t1
  set E := unitError n t w with hE
  have E0 : 0 ≤ E := by rw [hE]; unfold unitError; positivity
  have b1 : I*(2*(D^47/t^3*(n:ℝ)^(-(1/4):ℝ))) ≤ I*2*E := by
    have : D^47/t^3 ≤ w^47/t^3 := by gcongr
    rw [hE, unitError, mul_assoc]; gcongr
  have b2 : ((n:ℝ)^(-(1/4):ℝ))^3*√n ≤ E := le_trans (by scale [n1]) nE
  have b3 : T/√n+(T^2+2*d)/n ≤ (2+2*d)*E := by
    have e1 : T/√n ≤ (n:ℝ)^(-(1/4):ℝ) := by scale [n1, T0, T8]
    have e2 : T^2/n ≤ (n:ℝ)^(-(1/4):ℝ) := by scale [n1, T0, T8]
    have e3 : 1/(n:ℝ) ≤ (n:ℝ)^(-(1/4):ℝ) := by scale [n1]
    have := mul_le_mul_of_nonneg_left (e3.trans nE) (by positivity : 0 ≤ 2*d)
    rw [add_div, div_eq_mul_one_div (2*d)]; linarith
  have b4 : (1+d^2)*(w/t*(n:ℝ)^(-(1/4):ℝ)) ≤ (1+d^2)*E := by
    gcongr; rw [hE]; unfold unitError; scale [n1, w1, t1, tp]
  have b5 : auxCount n t w/auxWidth n t w^2 ≤ E := by
    rw [hE]; unfold auxCount auxWidth unitError; scale [n1, w1, t1, tp]
  have p5 : 0 ≤ auxCount n t w/auxWidth n t w^2 := by unfold auxCount; positivity
  calc _ ≤ T*(rate η L ρ/t^2*(I*2*E+E+(2+2*d)*E+(1+d^2)*E+E+N*E)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul kt ?_ (by positivity) (by positivity)) T0.le
        linarith
    _ = _ := by ring

/-- The diagonal bounds exclude resonances up to the sizes at the auxiliary width. -/
lemma resonance_small {ι : Type*} [Fintype ι] {n d t w a : ℝ} (n1 : 1 ≤ n) (w1 : 1 ≤ w) (wn : w ≤ n^(1/1000:ℝ))
    (t0 : n^(-(1/64):ℝ) ≤ t) (hd : 0 < d) (ha : a = (n^(-(1/4):ℝ))^3) {η : ι → ℝ} (he : ∀ l, 0 < η l)
    (h : 32*(1/d*(1+∑ l, (1+2/η l))) ≤ w) :
    1/(d*a^2)*(a^2/n+∑ l, ((w/(t*n))^2+2*(auxWidth n t w/(t*η l)*(w/(t*n)*(w*t^(1/2:ℝ)*n^(-(7/8):ℝ)))))) ≤ 1/32 := by
  have n0 : 0 < n := by linarith
  have w0 : 0 < w := by linarith
  have tp : 0 < t := (by positivity : 0 < n^(-(1/64):ℝ)).trans_le t0
  have a0 : 0 < a := by rw [ha]; positivity
  have b1 : 1/a^2*(a^2/n) ≤ 1/w := by
    rw [show 1/a^2*(a^2/n) = 1/n by field_simp]; scale [n1, w1, wn]
  have b2 : 1/a^2*(w/(t*n))^2 ≤ 1/w := by rw [ha]; scale [n1, w1, wn, t0]
  have b3 : 1/a^2*(auxWidth n t w/t*(w/(t*n)*(w*t^(1/2:ℝ)*n^(-(7/8):ℝ)))) ≤ 1/w := by
    rw [ha]; unfold auxWidth; scale [n1, w1, t0]
  calc _ = 1/d*(1/a^2*(a^2/n)+∑ l, (1/a^2*(w/(t*n))^2
        +2/η l*(1/a^2*(auxWidth n t w/t*(w/(t*n)*(w*t^(1/2:ℝ)*n^(-(7/8):ℝ))))))) := by
        rw [← one_div_mul_one_div, mul_assoc, mul_add (1/a^2), mul_sum]
        congr 3; funext l
        have := he l
        rw [mul_add, div_mul_eq_div_div]; ring
    _ ≤ 1/d*(1/w+∑ l, (1/w+2/η l*(1/w))) := by
        have := fun l => (he l).le
        gcongr with l
        exact div_nonneg zero_le_two (this l)
    _ = 1/d*(1+∑ l, (1+2/η l))/w := by
        have e : ∑ l, (1/w+2/η l*(1/w)) = (∑ l, (1+2/η l))*(1/w) := by
          rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
        rw [e]; ring
    _ ≤ _ := by rw [div_le_iff₀ w0]; linarith

section
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
include hd ho rad

/-- **The count with noise at the auxiliary width.** -/
theorem wide_marginal {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t,
    (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 → ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)),
      ∀ i (N : Noise), ((bernoulliMatrix n (tilt d s n)).prod (std _)).real
        {x : Sample n × Gauss n N | auxCount n t ((n:ℝ)^ζ) <
          reg ((((n:ℝ)^(-(1/4):ℝ))^3)*auxWidth n t ((n:ℝ)^ζ))
            (tiltedQ d s (z i n) x.1+perturb N ((((n:ℝ)^(-(1/4):ℝ))^3)*√s) x.2)} ≤
          C*unitError n t ((n:ℝ)^ζ) := by
  obtain ⟨C, C0, count⟩ := noisy_count hd ho rad
  let k := ⌈1/(4*ζ)⌉₊
  have hk : 1/4 ≤ ζ*(k+1:ℕ) := by
    have h : 1/(4*ζ) ≤ k := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h
    push_cast; nlinarith
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [count, eventually_gt_atTop 0, subpower_small (Micro.sp_const (5+4*((k+1)*(8*k+18)))) ζ0]
    with n count hn big t t0 t1 s hs i N
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have wn : (n:ℝ)^ζ ≤ (n:ℝ)^(1/1000:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 ζ1
  have wk : 1/((n:ℝ)^ζ)^(k+1) ≤ (n:ℝ)^(-(1/4):ℝ) := by
    rw [← Real.rpow_mul_natCast n0.le, one_div, ← Real.rpow_neg n0.le]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  generalize (n:ℝ)^ζ = w at *
  have k0 : 0 ≤ 4*(((k:ℝ)+1)*(8*k+18)) := by positivity
  have w5 : 5 ≤ w := by linarith
  have w0 : 0 < w := by linarith
  have w1 : 1 ≤ w := by linarith
  have ww : w ≤ w^2 := le_self_pow₀ w1 two_ne_zero
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have υ0 : 0 < auxWidth n t w := by unfold auxWidth; positivity
  have mass : (n:ℝ)*((((n:ℝ)^(-(1/4):ℝ))^3)*auxWidth n t w)^(4/3:ℝ) = t^2*n^(1/2:ℝ)/w^8 := by
    unfold auxWidth; scale []
  have key := count s hs i (((n:ℝ)^(-(1/4):ℝ))^3*auxWidth n t w)
    ⟨by unfold auxWidth; scale [n1, w1, wn, t0, t1], by unfold auxWidth; scale [n1, w1, t1, tp]⟩ N k (w^2)
    (by linarith) (by scale [n1, w1, wn])
  rw [mass, show w^2*(t^2*n^(1/2:ℝ)/w^8) = auxCount n t w by unfold auxCount; field_simp] at key
  refine key.trans ?_
  have e1 : 1/(t^2*n^(1/2:ℝ)/w^8) ≤ unitError n t w := by unfold unitError; scale [n1, w1, t1, tp]
  have e2 : 2^(k+2)*(5/w^2)^(2*(k+1)) ≤ unitError n t w := by
    have a1 : 5/w^2 ≤ 1/w := by rw [div_le_div_iff₀ (by positivity) w0]; nlinarith
    have a2 : (2:ℝ)^(k+2) ≤ w^(k+1) := by
      calc (2:ℝ)^(k+2) = 2^(k+1)*2^1 := by ring
        _ ≤ 2^(k+1)*2^(k+1) := by gcongr <;> norm_num
        _ = 4^(k+1) := by rw [← mul_pow]; norm_num
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ w^(k+1)*(1/w)^(2*(k+1)) := by gcongr
      _ = 1/w^(k+1) := by rw [one_div_pow, two_mul, pow_add]; field_simp; ring
      _ ≤ (n:ℝ)^(-(1/4):ℝ) := wk
      _ ≤ _ := by unfold unitError; scale [n1, w1, t1, tp]
  rw [div_eq_mul_one_div C, add_one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e1 C0) e2

theorem wide_rate {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (Z : Γ → Noise) t,
    (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 → ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)),
      noisy d (((n:ℝ)^(-(1/4):ℝ))^3) (fun r => z r n) Z n s
        ((wideBad Γ n (auxWidth n t ((n:ℝ)^ζ)) (auxCount n t ((n:ℝ)^ζ))).indicator fun _ => 1) ≤
          C*unitError n t ((n:ℝ)^ζ) := by
  obtain ⟨C,C0,h⟩ := wide_marginal hd ho rad ζ0 ζ1
  refine ⟨Fintype.card Γ*C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn Z t t0 t1 s hs
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have tp : 0 < t := lt_of_lt_of_le (by positivity) t0
  rw [mul_assoc]
  exact wide_of_counts (by positivity) (by unfold auxWidth; positivity) _ Z (fun i => h t t0 t1 s hs i _)

omit ho rad in
/-- The estimates depending only on size and widths. Both the independent and correlated
comparisons use these parameters. The two probabilistic inputs are the subpower diagonal
and row constants, and C is the constant for the wide count. -/
theorem comparison_scales {L ρ C ζ : ℝ} (he : ∀ r j, 0 < η r j) (L0 : 0 ≤ L) (hρ : 0 ≤ ρ)
    (C0 : 0 ≤ C) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) {c D : ℕ → ℝ}
    (hc : Micro.Subpower c) (sD : Micro.Subpower D) (D0 : ∀ n, 0 ≤ D n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ c n → ∀ T : ℝ, 0 < T → T ≤ (n:ℝ)^(1/8:ℝ) →
      ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      let w := (n:ℝ)^ζ
      let E := unitError n t w
      let a := ((n:ℝ)^(-(1/4):ℝ))^3
      let υ := auxWidth n t w
      let R := auxCount n t w
      let μ := (Fintype.card (Σ r, J r):ℝ)^2*(2*(D n^47/t^3*(n:ℝ)^(-(1/4):ℝ)))
      let N := Fintype.card (Σ r, J r)+(Fintype.card Γ : ℝ)
      ∃ ε ξ ξ' π : ℝ, 1/√((d:ℝ)*n) ≤ ε ∧ ξ/(√(d:ℝ)*a) ≤ ε ∧ 0 ≤ R ∧ 0 < υ ∧
        (∀ r j, t*η r j ≤ υ) ∧
        1/(d*a^2)*(a^2/n+∑ l : Σ r, J r, (ξ^2+2*(υ/(t*η l.1 l.2)*(ξ*ξ')))) ≤ 1/32 ∧
        (∀ r j, diagLimit n a (t*η r j) (c n) (ρ+3) ≤ ξ) ∧ diagLimit n a υ (c n) R ≤ ξ' ∧
        (∀ s ∈ Set.Icc 0 T, C*E+N*diagRisk n (c n) (a*√s) 5 ≤ π) ∧
        rate (fun r j => t*η r j) L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π)
          +4*L*d^2/√n ≤ K/t^2*E := by
  have d0 : 0 < (d:ℝ) := by linarith
  let N := (Fintype.card (Σ r, J r)+(Fintype.card Γ : ℝ))
  let I : ℝ := (Fintype.card (Σ r, J r))^2
  have mC := momC_nonneg 6
  have M0 : 0 ≤ mass η ρ := by linarith [(mass_le he hρ).1]
  have K0 : 0 ≤ rate η L ρ := by unfold rate; positivity
  let O : ℝ := 32*(1/d*(1+∑ l : Σ r, J r, (1+2/η l.1 l.2)))
  let K := rate η L ρ*(I*2+1+(2+2*d)+(1+d^2)+1+(C+N*(2+2*momC 6)))
  have k0 : 0 ≤ K := by unfold K; positivity
  refine ⟨K+4*L*d^2, by positivity, ?_⟩
  have big (x : ℝ) := subpower_small (Micro.sp_const x) ζ0
  filter_upwards [subpower_small (hc.mul (Micro.sp_const 3)) ζ0, subpower_small sD ζ0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ), big O, big 1,
    eventually_all.2 fun l : Σ r, J r => subpower_small (hc.mul (Micro.sp_const ((1+(ρ+3))/η l.1 l.2+η l.1 l.2))) ζ0,
    eventually_all.2 fun l : Σ r, J r => big (η l.1 l.2)]
    with n c3 Dw hdn wO w1 fn up c0 T T0 T8 t t0 t1
  have hn : 0 < n := by exact_mod_cast d0.trans hdn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have ζn : (n:ℝ)^ζ ≤ (n:ℝ)^(1/1000:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 ζ1
  dsimp only
  generalize (n:ℝ)^ζ = w at *
  have w0 : 0 < w := by linarith
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have het r j : 0 < t*η r j := mul_pos tp (he r j)
  set a := ((n:ℝ)^(-(1/4):ℝ))^3 with ha
  have a0 : 0 < a := by positivity
  set υ := auxWidth n t w with hυ
  set R := auxCount n t w with hR
  set E := unitError n t w with hE
  have υ0 : 0 < υ := by rw [hυ]; unfold auxWidth; positivity
  have R1 : 1 ≤ R := by rw [hR]; unfold auxCount; scale [n1, w1, ζn, t0]
  have c1 : c n ≤ w := by linarith
  have dg (l : Σ r, J r) : diagLimit n a (t*η l.1 l.2) (c n) (ρ+3) ≤ w/(t*n) := diag_low n1 tp t1 c0 (he l.1 l.2) (fn l)
  have dw : diagLimit n a υ (c n) R ≤ w*t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ) := diag_aux n1 w1 tp t1 c0 c3 R1
  have sd : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.2 hd.le
  have hε : 1/√((d:ℝ)*n) ≤ w/t*(n:ℝ)^(-(1/4):ℝ) := by
    refine le_trans ?_ (by scale [n1, w1, t1, tp] : 1/√(n:ℝ) ≤ w/t*(n:ℝ)^(-(1/4):ℝ))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 n0) (Real.sqrt_le_sqrt (le_mul_of_one_le_left n0.le hd.le))
  have hξ : w/(t*n)/(√(d:ℝ)*a) ≤ w/t*(n:ℝ)^(-(1/4):ℝ) := by
    calc _ ≤ w/(t*n)/(1*a) := by gcongr
      _ ≤ _ := by rw [one_mul, ha]; scale [n1, w1, t1, tp]
  have wide (r) (j) : t*η r j ≤ υ := by
    calc _ ≤ w := (mul_le_of_le_one_left (he r j).le t1).trans (up ⟨r, j⟩)
      _ ≤ _ := by rw [hυ]; unfold auxWidth; scale [n1, w1, ζn, t0]
  let π := (C+N*(2+2*momC 6))*E
  let μ := I*(2*(D n^47/t^3*(n:ℝ)^(-(1/4):ℝ)))
  let ξ' := w*t^(1/2:ℝ)*(n:ℝ)^(-(7/8):ℝ)
  let ε := w/t*(n:ℝ)^(-(1/4):ℝ)
  have off := resonance_small n1 w1 ζn t0 d0 ha (fun l : Σ r, J r => he l.1 l.2) wO
  have total : rate (fun r j => t*η r j) L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π) ≤ K/t^2*E := by
    apply le_of_mul_le_mul_left _ T0
    rw [mul_left_comm T (K/t^2)]
    exact budget he L0 hρ d0 n1 w1 tp t1 T0 T8 (D0 n) Dw (sq_nonneg _) (by positivity)
  have e0 : 0 ≤ E := by rw [hE]; unfold unitError; positivity
  have extra : 4*L*d^2/√n ≤ 4*L*d^2/t^2*E := by
    have b : 1/√(n:ℝ) ≤ 1/t^2*E := by rw [hE]; unfold unitError; scale [n1, w1, tp, t1]
    simpa only [← mul_assoc, mul_one_div] using mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*L*d^2)
  refine ⟨ε,w/(t*n),ξ',π,hε,hξ,by linarith,υ0,wide,off,fun r j => dg ⟨r,j⟩,dw,?_,
    (add_le_add total extra).trans_eq (by ring)⟩
  intro s hs
  unfold π
  rw [add_mul C, mul_assoc N]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (risk_small n1 w1 ζn tp t1 c1 hs.1 (hs.2.trans T8)) (by positivity))

/-- The L¹ discrepancy given the retained bits, including the optional score coordinate. -/
def conditionalError (d a T : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ)
    (η : ∀ r, J r → ℝ) (F : (Replace.Slot J → ℝ) → ℝ) : ℝ :=
  avg (tilt d T n) fun A : Fin n × Fin n → Bool =>
    |filling (tilt d T n) (tilt d 0 n) A (fun B =>
      F (coords η (draw d a z Z n 0 (fun i j => B (i,j)) 0))) - noisyMean d a z Z n η F T A|

/-- **Conditional replacement and its generator**, uniformly up to time n^(1/8). The same constant
works for all times, including the generator at zero. The error per unit time is C n^(47ζ-1/4) t⁻⁵. -/
theorem conditional_generator_rate {α g : ℝ} {Z : Γ → Noise} (A : Apart z Z α g)
    (he : ∀ r j, 0 < η r j) {F : (Replace.Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ)
    (tame : Tame F L ρ) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ (n:ℝ)^(1/8:ℝ) → ∀ t,
      (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      conditionalError d (scale n) T (fun r => z r n) Z n (fun r j => t*η r j) F ≤
        C/t^2*(T*unitError n t ((n:ℝ)^ζ)) ∧
      ∀ s ∈ Set.Icc 0 T, ∃ V : (Fin n × Fin n → Bool) → ℝ,
        (∀ B, HasDerivWithinAt (fun u => noisyMean d (scale n) (fun r => z r n) Z n (fun r j => t*η r j) F u B)
          (V B) (Set.Ici 0) s) ∧
        avg (tilt d s n) (fun B => |V B - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
          ∑ k, across (noisyMean d (scale n) (fun r => z r n) Z n (fun r j => t*η r j) F s) k B|) ≤
          C/t^2*unitError n t ((n:ℝ)^ζ) := by
  have L0 := tame.nonneg
  have d0 : 0 < (d:ℝ) := by linarith
  obtain ⟨c, hc, hty⟩ := typical_uniform Γ J hd A.pos
  obtain ⟨D, sD, D0, corr⟩ := correlation_rate hd he A
  obtain ⟨C, C0, wd⟩ := wide_rate hd ho rad ζ0 ζ1
  obtain ⟨K, K0, params⟩ := comparison_scales hd he L0 hρ C0 ζ0 ζ1 hc sD D0
  refine ⟨K, K0, ?_⟩
  filter_upwards [hty, scaling, A.circle, corr, wd, params, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)]
    with n h sc zn cor wn param hdn T T0 T8 t t0 t1
  have hn : 0 < n := by exact_mod_cast d0.trans hdn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have het r j : 0 < t*η r j := mul_pos tp (he r j)
  let a := ((n:ℝ)^(-(1/4):ℝ))^3
  have a0 : 0 < a := by unfold a; positivity
  have sca : a^2*(n*√n) = 1 := by unfold a; scale []
  obtain ⟨ε, ξ, ξ', π, hε, hξ, R0, υ0, wide, off, dg, dw, risk, total⟩ := param h.1 T T0 T8 t t0 t1
  choose v hv hzv using zn
  rw [sc]
  have typical (s) (hs : s ∈ Set.Icc 0 T) :=
    (h.2 _ het _ _ a0 hs.1 _ v hv hzv Z 5 _ (ρ+3) _ _ _ υ0 dg dw).trans
      ((add_le_add (wn Z t t0 t1 s ⟨hs.1,hs.2.trans T8⟩) le_rfl).trans (risk s hs))
  constructor
  · refine (noisy_compare_conditional d0 hdn a0 n1 sca T0 het tame hρ hε hξ R0
      υ0 wide off (fun r => z r n) Z (fun s hs => typical s ⟨hs.1.le, hs.2.le⟩)
      (fun s hs => cor t t0 t1 s ⟨hs.1.le, hs.2.le.trans T8⟩)).trans ?_
    exact (mul_le_mul_of_nonneg_left total T0.le).trans_eq (by ring)
  · intro s hs
    obtain ⟨V, diff, bd⟩ := noisy_generator d0 hdn a0 n1 sca hs het tame hρ hε hξ R0
      υ0 wide off (fun r => z r n) Z (typical s hs) (cor t t0 t1 s ⟨hs.1, hs.2.trans T8⟩)
    exact ⟨V, diff, bd.trans ((le_add_of_nonneg_right (by positivity)).trans total)⟩

omit hd ho rad in
/-- Averaging the conditional error controls the unconditional comparison. -/
lemma drop_conditioning {a T : ℝ} {x : Γ → ℂ} {Z : Γ → Noise} {n : ℕ}
    {F : (Replace.Slot J → ℝ) → ℝ} (h : (tilt d T n : ℝ) < 1) :
    |noisy d a x Z n 0 (fun Q => F (coords η Q))-noisy d a x Z n T (fun Q => F (coords η Q))| ≤
      conditionalError d a T x Z n η F := by
  let f (B : Fin n × Fin n → Bool) := F (coords η (draw d a x Z n 0 (fun i j => B (i,j)) 0))
  have zero : noisy d a x Z n 0 (fun Q => F (coords η Q)) = avg (tilt d 0 n) f := by
    rw [noisy, matrix_avg]
    simp [draw, f]
  rw [zero, ← avg_filling h, noisy, matrix_avg, ← avg_sub]
  exact avg_abs (tilt d T n).2.1 (tilt d T n).2.2 _

/-- **The replacement with a rate**, at the widths tη and at all times T ≤ n^(1/8). -/
theorem replacement_rate {α g : ℝ} {Z : Γ → Noise} (A : Apart z Z α g)
    (he : ∀ r j, 0 < η r j) {F : ∀ r, (J r → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) {f : ℝ → ℝ} (hg : Flat f) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℕ → ℝ, 0 < T n → T n ≤ (n:ℝ)^(1/8:ℝ) → ∀ t,
      (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      |sparseTest d scale z (fun r j => t*η r j) F f n-
        ∫ w, f (S d T n w)*∏ r, smoothMean (Z r) (fun j => t*η r j) (F r) (tiltedQ d (T n) (z r n) w) (scale n)
          (T n) ∂tiltedLaw d T n| ≤ C/t^2*(T n*unitError n t ((n:ℝ)^ζ)) := by
  obtain ⟨L, ρ, hρ, tame⟩ := tame_product hg hF hs
  obtain ⟨C, C0, estimate⟩ := conditional_generator_rate hd ho rad A he hρ tame ζ0 ζ1
  refine ⟨C, C0, ?_⟩
  filter_upwards [estimate, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)]
    with n estimate dn T T0 T8 t t0 t1
  have d0 : 0 < (d:ℝ) := by linarith
  have h := (tilt_le d0 dn.le T0.le).trans_lt ((div_lt_one (d0.trans dn)).2 dn)
  have key := (drop_conditioning h).trans (estimate (T n) T0 T8 t t0 t1).1
  rw [← noisyW_one, ← noisyW_one d _ _ _ n (T n), noisyW_zero d _ _ Z n _ f F d0 dn,
    noisyW_end d _ _ Z n (T n) _ f F] at key
  simp only [one_mul] at key
  exact key
end

end SparseEdge.MicroLaw.Rate
