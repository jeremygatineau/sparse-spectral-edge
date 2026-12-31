module

public import SparseEdge.Noise.Conditional
public import SparseEdge.Noise.Replace

@[expose] public section


/-! # Conditional comparison for the sparse model

The Hessian and jump estimates used for weighted replacement control the absolute
generator after averaging the Gaussian noise at each fixed graph. This leaves the
conditional interpolation with only the explicit vacancy correction. -/

open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open SingularValues Resolvent Drift

/-- A sample majorant bounds the L¹ norm of the generator. -/
theorem defect_mean {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {p γ s c K : ℝ} {φ : E → ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (γ0 : 0 ≤ γ) (fine : Fine e u m p s φ)
    (pt : ∀ (A : ι → Bool) Q, |∑ i, q Q (e i) (e i)-γ*∑ k, q Q (u k) (u k)|
      +γ*∑ k, cost f q (u k) (A k) Q ≤ φ Q+c*∑ k, if A k then 1 else 0)
    (mean : ev e u m p s φ+c*(Fintype.card ι*p) ≤ K) :
    avg p (fun A => |∫ g, defect e u f q γ A (point e u m p s A g) ∂std I|) ≤ K := by
  refine (avg_mono p0 p1 (g := fun A => (∫ g, φ (point e u m p s A g) ∂std I) +
    c*∑ k, if A k then 1 else 0) fun A => ?_).trans ?_
  · have h := norm_integral_le_of_norm_le ((fine A).add (integrable_const
      (c*∑ k, if A k then (1:ℝ) else 0)))
      (f := fun g => defect e u f q γ A (point e u m p s A g))
      (.of_forall fun g => by
        rw [Real.norm_eq_abs]
        exact (defect_le e u γ0 A _).trans (pt A _))
    rw [Real.norm_eq_abs, integral_add' (fine A) (integrable_const _)] at h
    simpa using h
  · rw [avg_add, avg_mul, avg_occupied]
    exact mean

section sample
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

variable {w σ υ ξ ξ' R : ℝ} (he : ∀ r j, 0 < η r j) (hF : Tame F L ρ)
  (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
include he hF hρ hw hσ

/-- The two endpoints for matrix directions, under a single retained graph. -/
theorem replacement_bound_conditional {ν ε β π μ T D g H : ℝ} {P γ : ℝ → ℝ}
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Γ n) (hT : 0 < T) (cont : Continuous P)
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s ∧ γ s ≤ g ∧ γ s*w^2 ≤ 1 ∧ |1-γ s*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*P s) ≤ D)
    (typical : ∀ s ∈ Set.Ioo 0 T, ev (basis n Z) (dir Γ w (w*σ)) base (P s) s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, ev (basis n Z) (dir Γ w (w*σ)) base (P s) s (skew η Z) ≤ μ)
    (r0 : 0 ≤ P T) (r1 : P T < 1) (mono : ∀ s ∈ Set.Ioo 0 T, P T ≤ P s)
    (err : ∀ s ∈ Set.Ioo 0 T, 4*L*Fintype.card (n × n)*γ s*P s ≤ H) :
    avg (P T) (fun A => |filling (P T) (P 0) A
      (fun B => F (coords η (coins (dir Γ w (w*σ)) base (P 0) B))) -
      ∫ g, F (coords η (point (basis n Z) (dir Γ w (w*σ)) base (P T) T A g)) ∂std _|) ≤
      T*(rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π)+H) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  set K := rate η L ρ
  obtain ⟨C, hf⟩ := (joint_expansion (n := n) hF he).2
  let b : Space Γ n → ℝ := (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1
  have fb s : Fine (basis n Z) (dir Γ w (w*σ)) base (P s) s b := .open ((low_open he _).sdiff (regular_closed he hυ))
  have fs s : Fine (basis n Z) (dir Γ w (w*σ)) base (P s) s (skew η Z) :=
    .sum _ fun a => .sum _ fun c => .of_cont (weighted_cont he Z a c) (weighted_bound he Z a c).choose_spec

  refine flow_total_conditional (basis n Z) (dir Γ w (w*σ)) base hf hT cont.continuousOn deriv r0 r1
    (fun s hs => ⟨mono s hs, (range s hs).2.1, (range s hs).2.2.1⟩) (fun Q => hF.bound _) ?_ err
  intro s hs
  refine defect_mean (basis n Z) (dir Γ w (w*σ)) base (range s hs).1 (range s hs).2.1
    (range s hs).2.2.1 (c := K*ε*g)
    (φ := fun Q => K*(ν+β+ε+R/υ^2)+(K*skew η Z Q+K*b Q))
    ((Fine.const _).add (((fs s).mul K).add ((fb s).mul K))) (fun A Q => ?_) ?_
  · obtain ⟨-, -, g0, g1, gw, hβ, -⟩ := range s hs
    have h1 := sample_hess he hF hρ hw hσ hν ν1 hβ Z Q
    have h2 := sample_cost he hF hρ hw hσ (hν.trans ν1) hε hξ hR hυ wide off g0 gw A Q
    have h3 : K*ε*(γ s*∑ k, if A k then (1:ℝ) else 0) ≤ K*ε*(g*∑ k, if A k then (1:ℝ) else 0) := by
      have : (0:ℝ) ≤ ∑ k, if A k then 1 else 0 := sum_nonneg fun k _ => by positivity
      gcongr
    refine (add_le_add h1 (h2.trans (add_le_add le_rfl h3))).trans_eq ?_
    simp only [b]; ring
  · rw [ev_add (Fine.const _) (((fs s).mul K).add ((fb s).mul K)), ev_add ((fs s).mul K) ((fb s).mul K), ev_const,
      ev_mul, ev_mul]
    have e1 := mul_le_mul_of_nonneg_left (corr s hs) K0
    have e2 := mul_le_mul_of_nonneg_left (typical s hs) K0
    have e3 := mul_le_mul_of_nonneg_left (range s hs).2.2.2.2.2.2 (mul_nonneg K0 ε0)
    change _+(_+K*ev _ _ _ _ _ b)+_ ≤ K*_
    linarith

end sample

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-- Conditional replacement at the sparse scales. Filling the graph at time
zero and adding Gaussian noise at time T are both evaluated at fixed A. -/
theorem noisy_compare_conditional {d a T ε υ ξ ξ' R π μ L ρ : ℝ} {n : ℕ}
    (hd : 0 < d) (hn : d < n) (ha : 0 < a) (n1 : 1 ≤ (n:ℝ))
    (scale : a^2*(n*√n) = 1) (ht : 0 < T) (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (hε : 1/√(d*n) ≤ ε) (hξ : ξ/(√d*a) ≤ ε) (R0 : 0 ≤ R) (υ0 : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : 1/(d*a^2)*(a^2/n+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) (z : Γ → ℂ) (Z : Γ → Noise)
    (typical : ∀ s ∈ Set.Ioo 0 T,
      noisy d a z Z n s ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, noisy d a z Z n s (skew η Z) ≤ μ) :
    avg (tilt d T n) (fun A : Fin n × Fin n → Bool =>
      |filling (tilt d T n) (tilt d 0 n) A (fun B =>
        F (coords η (draw d a z Z n 0 (fun i j => B (i,j)) 0))) -
        ∫ g, F (coords η (draw d a z Z n T (fun i j => A (i,j)) g)) ∂std _|) ≤
      T*(rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π)+4*L*d^2/√n) := by
  have n0 : 0 < (n:ℝ) := by linarith
  have sd := Real.sqrt_pos.2 hd
  have sn := Real.sqrt_pos.2 n0
  have dd := Real.sq_sqrt hd.le
  have nn := Real.sq_sqrt n0.le
  have s1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 n1
  have w2 : (1/(√d*a))^2 = 1/(d*a^2) := by rw [div_pow, mul_pow, dd, one_pow]
  have dP := tilt_deriv hd hn.le
  simp only [noisy_ev hd ha z Z (Nat.cast_pos.1 n0)] at typical corr
  have atZero (B : Fin n × Fin n → Bool) :
      draw d a z Z n 0 (fun i j => B (i,j)) 0 =
        coins (dir Γ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d 0 n) B := by
    rw [← draw_point hd ha z Z (Nat.cast_pos.1 n0) 0 B 0]
    simp [point]
  have atT (A : Fin n × Fin n → Bool) (g : Coord Γ (Fin n) Z → ℝ) :=
    (draw_point hd ha z Z (Nat.cast_pos.1 n0) T A g).symm
  simp_rw [atZero, atT]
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
  refine replacement_bound_conditional he hF hρ (n := Fin n) (w := 1/(√d*a)) (σ := a/√n) (g := d*a^2)
    (P := fun s => (tilt d s n : ℝ)) (γ := fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (by positivity) (by positivity)
    hν ν1 hε' hξ' R0 υ0 wide off' Z (baseQ d a z n) ht
    (continuous_iff_continuousAt.2 fun s => (dP s).continuousAt) (fun s _ => dP s) ?_ typical corr
    (tilt d T n).2.1 ((tilt_le hd hn.le ht.le).trans_lt ((div_lt_one n0).2 hn)) ?_ ?_
  rotate_left
  · intro s hs
    rw [tilt_formula hd hn.le, tilt_formula hd hn.le]
    have h := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hs.2.le sn.le))
    have hnd := sub_pos.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hd.le hnd.le)]
  · intro s hs
    let p : ℝ := tilt d s n
    have p0 : 0 ≤ p := (tilt d s n).2.1
    have p1 : p ≤ d/n := tilt_le hd hn.le hs.1.le
    have L0 := hF.nonneg
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    calc _ ≤ 4*L*((n:ℝ)*n)*(d/n/√n)*(d/n) := by
            have hp : p*(1-p)/√n ≤ d/n/√n :=
              div_le_div_of_nonneg_right ((mul_le_of_le_one_right p0 (by linarith)).trans p1) sn.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) p1 p0 (by positivity)
          _ = _ := by field_simp
  intro s hs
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
