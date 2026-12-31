module

public import SparseEdge.Noise.Bound
public import SparseEdge.Noise.Law

@[expose] public section


/-! # Replacement of the sparse entries at one matrix size

`noisy_compare_weight` is the comparison of `Noise/Bound` for the interpolated law `noisy`. The edge probability
decreases along the interpolation so that the total variance is nearly constant. The hypotheses are two estimates
under the law `noisy`, the probability of the event which is not regular and the weighted correlation of the lower
rows. `corr_of_square` derives the second one from weighted second moments. The rates of the sparse model are
inserted in `Noise/TypicalRates`. The weight depends on the coins only. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open SingularValues Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-- Weighted second moments control the weighted correlation. -/
theorem corr_of_square {d a s : ℝ} {z : Γ → ℂ} {Z : Γ → Noise} {n : ℕ} (hd : 0 < d) (ha : 0 < a) (hn : 0 < n)
    (he : ∀ r j, 0 < η r j) {x : ℝ} (hx : 0 < x)
    (h : ∀ a' b : Σ r, J r, noisy d a z Z n s (fun Q =>
      (((1+reg (η a'.1 a'.2) (Q.1 a'.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a' b)^2) ≤ x^2) :
    noisy d a z Z n s (skew η Z) ≤ (Fintype.card (Σ r, J r))^2*x := by
  let q (a' b : Σ r, J r) (Q : Space Γ (Fin n)) :=
    ((1+reg (η a'.1 a'.2) (Q.1 a'.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross η Z Q a' b
  simp only [noisy_ev hd ha z Z hn] at h ⊢
  set e := basis (Fin n) Z
  set u := dir (n := Fin n) Γ (1/(√d*a)) (1/(√d*a)*(a/√n))
  have f1 a' b : Fine e u (baseQ d a z n) (tilt d s n) s (q a' b) :=
    .of_cont (weighted_cont he Z a' b) (weighted_bound he Z a' b).choose_spec
  have f2 a' b : Fine e u (baseQ d a z n) (tilt d s n) s fun Q => q a' b Q^2 := by
    obtain ⟨B, hB⟩ := weighted_bound (n := Fin n) he Z a' b
    exact .of_cont ((weighted_cont he Z a' b).pow 2) (B := B^2) fun Q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB Q) 2
  have one a' b : ev e u (baseQ d a z n) (tilt d s n) s (q a' b) ≤ x := by
    refine (ev_le (tilt d s n).2.1 (tilt d s n).2.2 (f1 a' b)
      ((Fine.const (x/2)).add ((f2 a' b).mul (1/(2*x)))) fun Q => ?_).trans ?_
    · have : x/2+1/(2*x)*q a' b Q^2-q a' b Q = (q a' b Q-x)^2/(2*x) := by field_simp; ring
      linarith [show 0 ≤ (q a' b Q-x)^2/(2*x) by positivity]
    · rw [ev_add (Fine.const _) ((f2 a' b).mul _), ev_const, ev_mul]
      have := mul_le_mul_of_nonneg_left (h a' b) (show 0 ≤ 1/(2*x) by positivity)
      have : 1/(2*x)*x^2 = x/2 := by field_simp
      change _+1/(2*x)*ev _ _ _ _ _ _ ≤ _
      linarith
  change ev e u _ _ _ (fun Q => ∑ a', ∑ b, q a' b Q) ≤ _
  rw [ev_fsum _ fun a' => Fine.sum _ fun b => f1 a' b]
  refine (sum_le_sum fun a' _ => (ev_fsum _ fun b => f1 a' b).le.trans (sum_le_sum fun b _ => one a' b)).trans_eq ?_
  simp; ring

/-- **Comparison of the two ends of the interpolation** for one matrix size, at the scale `a = n^(-3/4)`,
with a weight which depends on the coins. -/
theorem noisy_compare_weight {d a T ε υ ξ ξ' R π μ L ρ G δ : ℝ} {n : ℕ}
    {W W' : ℝ → (Fin n × Fin n → Bool) → ℝ} (hd : 0 < d) (hn : d < n) (ha : 0 < a) (n1 : 1 ≤ (n:ℝ))
    (scale : a^2*(n*√n) = 1) (ht : 0 < T) (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (hε : 1/√(d*n) ≤ ε) (hξ : ξ/(√d*a) ≤ ε) (R0 : 0 ≤ R) (υ0 : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : 1/(d*a^2)*(a^2/n+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) (z : Γ → ℂ) (Z : Γ → Noise)
    (typical : ∀ s ∈ Set.Ioo 0 T,
      noisy d a z Z n s ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, noisy d a z Z n s (skew η Z) ≤ μ)
    (weight : Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) T G δ W W') :
    |noisyW d a z Z n 0 (W 0) (fun Q => F (coords η Q))-noisyW d a z Z n T (W T) (fun Q => F (coords η Q))| ≤
      T*(G*(rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π))+L*δ+√δ*((16*L^2*mass η ρ+1)/2)) := by
  have n0 : 0 < (n:ℝ) := by linarith
  have sd := Real.sqrt_pos.2 hd
  have sn := Real.sqrt_pos.2 n0
  have dd := Real.sq_sqrt hd.le
  have nn := Real.sq_sqrt n0.le
  have s1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 n1
  have w2 : (1/(√d*a))^2 = 1/(d*a^2) := by rw [div_pow, mul_pow, dd, one_pow]
  have dP := tilt_deriv hd hn.le
  simp only [noisy_ev hd ha z Z (Nat.cast_pos.1 n0)] at typical corr
  simp only [noisyW_wev hd ha z Z (Nat.cast_pos.1 n0)]
  have hν : a/√n*Fintype.card (Fin n) ≤ a*√n := by
    rw [Fintype.card_fin]; exact le_of_eq (by field_simp; rw [nn])
  have ν1 : a*√n ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, nn, one_pow, ← scale]; gcongr; exact le_mul_of_one_le_right n0.le s1
  have hε' : 1/(√d*a)*(a/√n) ≤ ε := by
    rwa [Real.sqrt_mul hd.le, show 1/(√d*√n) = 1/(√d*a)*(a/√n) by field_simp] at hε
  have hξ' : ξ*(1/(√d*a)) ≤ ε := by rwa [mul_one_div]
  have off' : (1/(√d*a))^2*((a/√n)^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32 := by
    rwa [w2, div_pow, nn]
  refine replacement_bound_weight he hF hρ (n := Fin n) (w := 1/(√d*a)) (σ := a/√n) (g := d*a^2)
    (P := fun s => (tilt d s n : ℝ)) (γ := fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (by positivity) (by positivity)
    hν ν1 hε' hξ' R0 υ0 wide off' Z (baseQ d a z n) ht
    (continuous_iff_continuousAt.2 fun s => (dP s).continuousAt) (fun s _ => dP s) (fun s hs => ?_) typical corr weight
  set q := (tilt d s n : ℝ)
  have q0 : 0 ≤ q := (tilt d s n).2.1
  have q1 : q ≤ 1 := (tilt d s n).2.2
  have hq : q ≤ d/n := tilt_le hd hn.le hs.1.le
  have g0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
  have e : d/n/√n = d*a^2 := by field_simp; linarith
  have g1 : q*(1-q)/√n ≤ d*a^2 := by
    rw [← e]; gcongr; exact (mul_le_of_le_one_right q0 (by linarith)).trans hq
  refine ⟨q0, q1, by positivity, g1, ?_, ?_, ?_⟩
  · rw [w2, mul_one_div]; exact (div_le_one (by positivity)).2 g1
  · have : q*(1-q)/√n*(1/(√d*a))^2 = n*q/d*(1-q) := by
      rw [w2]; field_simp; linear_combination -(q*(1-q))*scale
    rw [this]; exact tilt_match hd hn.le hs.1.le hs.2.le
  · rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc _ ≤ d*a^2*(n*n*(d/n)) := by gcongr
      _ = d^2*(a^2*(n*1)) := by field_simp
      _ ≤ d^2*(a^2*(n*√n)) := by gcongr
      _ = _ := by rw [scale, mul_one]

end SparseEdge.MicroLaw.Replace
