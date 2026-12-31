module

public import SparseEdge.Nearby.NoiseBound
public import SparseEdge.Noise.Copies

@[expose] public section


/-! # Shared generator and conditional comparison for several copies

Only the fresh common noise enters the Hessian contraction. The errors are
averaged under the actual law including the fixed Gaussian component. -/

open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
namespace SparseEdge.Nearby.Shared
open Resolvent MicroLaw MicroLaw.Replace SingularValues Drift

variable {J₀ : Type*} [Fintype J₀]

section average
variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : J₀ → E) (e : I → E) (u : ι → E) (m : E)

/-- Expectation with the initial and incremental Gaussian means inside the bit average. -/
def copyEv (p t : ℝ) (φ : E → ℝ) : ℝ :=
  avg p fun A => ∫ y, ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I ∂std J₀

omit [DecidableEq ι] in
private lemma outer_fine {p t : ℝ} {φ : E → ℝ} {B : ℝ}
    (h : ∀ X : (J₀ → ℝ) × (I → ℝ) → E, Continuous X → StronglyMeasurable (φ ∘ X)) (bound : ∀ Q, |φ Q| ≤ B) (A : ι → Bool) :
    Integrable (fun y => ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I) (std J₀) := by
  have c : Continuous (fun z : (J₀ → ℝ) × (I → ℝ) => point e u (m+noise a z.1) p t A z.2) := by
    have := noise_continuous a
    have := noise_continuous e
    unfold point coins
    fun_prop
  have sm : StronglyMeasurable (uncurry fun y g => φ (point e u (m+noise a y) p t A g)) :=
    h _ c
  refine .of_bound sm.integral_prod_right.aestronglyMeasurable B
    (.of_forall fun y => ?_)
  have b := norm_integral_le_of_norm_le (integrable_const (μ := std I) B)
    (f := fun g => φ (point e u (m+noise a y) p t A g)) (.of_forall fun _ => bound _)
  simpa using b

private lemma two_means {p t K c : ℝ} {φ ψ : E → ℝ}
    (hφ : ∀ y, Fine e u (m+noise a y) p t φ) (hψ : ∀ y, Fine e u (m+noise a y) p t ψ)
    (iφ : ∀ A, Integrable (fun y => ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I) (std J₀))
    (iψ : ∀ A, Integrable (fun y => ∫ g, ψ (point e u (m+noise a y) p t A g) ∂std I) (std J₀)) :
    let F := fun Q => c+(K*φ Q+K*ψ Q)
    (∀ A, Integrable (fun y => ∫ g, F (point e u (m+noise a y) p t A g) ∂std I) (std J₀)) ∧
    copyEv a e u m p t F = c+(K*copyEv a e u m p t φ+K*copyEv a e u m p t ψ) := by
  let H (f : E → ℝ) A y := ∫ g, f (point e u (m+noise a y) p t A g) ∂std I
  let F := fun Q => c+(K*φ Q+K*ψ Q)
  have inner (A y) : H F A y = c+(K*H φ A y+K*H ψ A y) := by
    unfold H F
    erw [integral_add (integrable_const _) (((hφ y A).const_mul K).add ((hψ y A).const_mul K)),
      integral_add ((hφ y A).const_mul K) ((hψ y A).const_mul K), integral_const_mul, integral_const_mul]
    simp
  have out (A) : ∫ y, H F A y ∂std J₀ =
      c+(K*(∫ y, H φ A y ∂std J₀)+K*(∫ y, H ψ A y ∂std J₀)) := by
    simp_rw [inner]
    unfold H
    erw [integral_add (integrable_const _) (((iφ A).const_mul K).add ((iψ A).const_mul K)),
      integral_add ((iφ A).const_mul K) ((iψ A).const_mul K), integral_const_mul, integral_const_mul]
    simp
  constructor
  · intro A
    change Integrable (H F A) _
    rw [funext (inner A)]
    exact (integrable_const _).add (((iφ A).const_mul K).add ((iψ A).const_mul K))
  · change avg p (fun A => ∫ y, H F A y ∂std J₀) = _
    simp_rw [out]
    rw [avg_add, avg_const, avg_add, avg_mul, avg_mul]
    rfl

end average

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
  {J : Λ → Type*} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
  {η : ∀ l, J l → ℝ} (o : Λ → Γ)

/-- The shared law at time s, with initial Gaussian directions fixed at b. -/
abbrev sharedEv (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (n : ℕ)
    (a₀ : J₀ → Space Λ (Fin n)) (b s : ℝ) (φ : Space Λ (Fin n) → ℝ) : ℝ :=
  copyEv a₀ (basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n)))
    (baseQ d a z n) (tilt d s n) (s-b) φ

/-- The same two Gaussian means at fixed bits. -/
abbrev sharedMean (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (n : ℕ)
    (a₀ : J₀ → Space Λ (Fin n)) (b : ℝ) (η : ∀ l, J l → ℝ) (F : (Slot J → ℝ) → ℝ) :=
  copyMean a₀ (basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n)))
    (baseQ d a z n) (fun Q => F (coords η Q)) (fun s => (tilt d s n : ℝ)) b

section sample
variable {n : Type*} [Fintype n] [DecidableEq n] {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}
variable {w σ υ ξ ξ' R : ℝ} (he : ∀ r j, 0 < η r j) (hF : Tame F L ρ)
  (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
include he hF hρ hw hσ

/-- At one time, the sample estimates control the absolute generator. -/
theorem copy_generator_bound {ν ε β π μ s D g p γ : ℝ}
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Λ n) (a₀ : J₀ → Space Λ n)
    (bounds : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ g ∧ γ*w^2 ≤ 1 ∧ |1-γ*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*p) ≤ D)
    (typical : copyEv a₀ (basis o n Z) (dir Λ w (w*σ)) base p s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : copyEv a₀ (basis o n Z) (dir Λ w (w*σ)) base p s (skew o η Z) ≤ μ) :
    avg p (fun A => |copyDefect a₀ (basis o n Z) (dir Λ w (w*σ)) base
      (fun Q => F (coords η Q)) (quadJ η F) p γ s A|) ≤
      rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  set K := rate η L ρ
  let b : Space Λ n → ℝ := (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1

  let e := basis o n Z
  let u := dir (n := n) Λ w (w*σ)
  have fb y : Fine e u (base+noise a₀ y) p s b :=
    .open ((low_open he _).sdiff (regular_closed he hυ))
  have fs y : Fine e u (base+noise a₀ y) p s (skew o η Z) :=
    .sum _ fun a => .sum _ fun c => term_fine he Z a c
  have bb (Q) : |b Q| ≤ 1 := by unfold b; simp only [Set.indicator]; split <;> simp
  have sm : Continuous (skew (n := n) o η Z) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => term_cont o he Z a c
  choose B hB using fun a c => term_bound (n := n) o he Z a c
  have sb (Q : Space Λ n) : |skew o η Z Q| ≤ ∑ a, ∑ c, B a c :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => hB a c Q))
  obtain ⟨int, eq⟩ := two_means a₀ e u base (K := K) (c := K*(ν+β+ε+R/υ^2)) fs fb
    (outer_fine a₀ e u base (φ := skew o η Z) (fun X h => (sm.comp h).stronglyMeasurable) sb)
    (outer_fine a₀ e u base (φ := b) (fun X h =>
      stronglyMeasurable_const.indicator
        (((low_open he _).sdiff (regular_closed he hυ)).preimage h).measurableSet) bb)
  refine copy_defect_mean a₀ e u base bounds.1 bounds.2.1 bounds.2.2.1
    (c := K*ε*g) (φ := fun Q => K*(ν+β+ε+R/υ^2)+(K*skew o η Z Q+K*b Q))
    (fun y => (Fine.const _).add (((fs y).mul K).add ((fb y).mul K))) int (fun A Q => ?_) ?_
  · obtain ⟨-, -, g0, g1, gw, hβ, -⟩ := bounds
    have h1 := sample_hess o he hF hρ hw hσ hν ν1 hβ Z Q
    have h2 := sample_cost he hF hρ hw hσ (hν.trans ν1) hε hξ hR hυ wide off g0 gw A Q
    have h3 : K*ε*(γ*∑ k, if A k then (1:ℝ) else 0) ≤ K*ε*(g*∑ k, if A k then (1:ℝ) else 0) := by
      have : (0:ℝ) ≤ ∑ k, if A k then 1 else 0 := sum_nonneg fun k _ => by positivity
      gcongr
    refine (add_le_add h1 (h2.trans (add_le_add le_rfl h3))).trans_eq ?_
    simp only [b]; ring

  · unfold copyEv at eq
    rw [eq]
    have e1 := mul_le_mul_of_nonneg_left corr K0
    have e2 := mul_le_mul_of_nonneg_left typical K0
    have e3 := mul_le_mul_of_nonneg_left bounds.2.2.2.2.2.2 (mul_nonneg K0 ε0)
    change K*copyEv a₀ e u base p s b ≤ K*π at e2
    change K*copyEv a₀ e u base p s (skew o η Z) ≤ K*μ at e1
    unfold copyEv at e1 e2
    change _ ≤ K*_
    linarith

end sample

set_option maxHeartbeats 300000 in
/-- The generator comparison on [b,S] and the conditional estimate from b
to S. The initial Gaussian directions can have arbitrary rank. -/
theorem shared_generator_total {d a T b S ε υ ξ ξ' R π μ L ρ : ℝ} {n : ℕ}
    (hd : 0 < d) (hn : d < n) (ha : 0 < a) (n1 : 1 ≤ (n:ℝ))
    (scale : a^2*(n*√n) = 1) (hb : 0 ≤ b) (hS : b ≤ S) (hT : S ≤ T)
    (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (hε : 1/√(d*n) ≤ ε) (hξ : ξ/(√d*a) ≤ ε) (R0 : 0 ≤ R) (υ0 : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : 1/(d*a^2)*(a^2/n+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) (z : Λ → ℂ) (Z : Γ → Noise)
    (a₀ : J₀ → Space Λ (Fin n))
    (typical : ∀ s ∈ Set.Icc b S, sharedEv o d a z Z n a₀ b s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Icc b S, sharedEv o d a z Z n a₀ b s (skew o η Z) ≤ μ) :
    (∀ s ∈ Set.Icc b S, ∃ V : (Fin n × Fin n → Bool) → ℝ,
      (∀ A, HasDerivWithinAt (fun t => sharedMean o d a z Z n a₀ b η F t A) (V A) (Set.Ici b) s) ∧
      avg (tilt d s n) (fun A => |V A - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
        ∑ k, across (sharedMean o d a z Z n a₀ b η F s) k A|) ≤
        rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π)) ∧
    avg (tilt d S n) (fun A => |filling (tilt d S n) (tilt d b n) A
        (sharedMean o d a z Z n a₀ b η F b) - sharedMean o d a z Z n a₀ b η F S A|) ≤
      (S-b)*(rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π)+4*L*d^2/√n) := by
  have n0 : 0 < (n:ℝ) := by linarith
  have sd := Real.sqrt_pos.2 hd
  have sn := Real.sqrt_pos.2 n0
  have dd := Real.sq_sqrt hd.le
  have nn := Real.sq_sqrt n0.le
  have s1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 n1
  have w2 : (1/(√d*a))^2 = 1/(d*a^2) := by rw [div_pow, mul_pow, dd, one_pow]
  have dP := tilt_deriv hd hn.le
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

  let e := basis o (Fin n) Z
  let u := dir (n := Fin n) Λ (1/(√d*a)) (1/(√d*a)*(a/√n))
  let m := baseQ d a z n
  let f := fun Q : Space Λ (Fin n) => F (coords η Q)

  let P := fun s => (tilt d s n : ℝ)
  let γ := fun s => P s*(1-P s)/√n
  let D s := copyDefect a₀ e u m f (quadJ η F) (P s) (γ s) (s-b)
  let K := rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π)
  have mean (s) (hs : s ∈ Set.Icc b S) : avg (P s) (fun A => |D s A|) ≤ K := by
    refine copy_generator_bound o he hF hρ (n := Fin n) (w := 1/(√d*a)) (σ := a/√n) (g := d*a^2)
      (p := P s) (γ := γ s) (s := s-b) (ν := a*√n) (β := T/√n+(T^2+2*d)/n)
      (D := d^2) (π := π) (μ := μ) (by positivity) (by positivity)
      hν ν1 hε' hξ' R0 υ0 wide off' Z (baseQ d a z n) a₀ ?_ (typical s hs) (corr s hs)
    unfold γ P
    set q := (tilt d s n : ℝ)
    have q0 : 0 ≤ q := (tilt d s n).2.1
    have q1 : q ≤ 1 := (tilt d s n).2.2
    have hq : q ≤ d/n := tilt_le hd hn.le (hb.trans hs.1)
    have g0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
    have e : d/n/√n = d*a^2 := by field_simp; linarith
    have g1 : q*(1-q)/√n ≤ d*a^2 := by
      rw [← e]; gcongr; exact (mul_le_of_le_one_right q0 (by linarith)).trans hq
    refine ⟨q0, q1, by positivity, g1, ?_, ?_, ?_⟩
    · rw [w2, mul_one_div]; exact (div_le_one (by positivity)).2 g1
    · have : q*(1-q)/√n*(1/(√d*a))^2 = n*q/d*(1-q) := by
        rw [w2]; field_simp; linear_combination -(q*(1-q))*scale
      rw [this]; exact tilt_match hd hn.le (hb.trans hs.1) (hs.2.trans hT)
    · rw [Fintype.card_prod, Fintype.card_fin]; push_cast
      calc _ ≤ d*a^2*(n*n*(d/n)) := by gcongr
        _ = d^2*(a^2*(n*1)) := by field_simp
        _ ≤ d^2*(a^2*(n*√n)) := by gcongr
        _ = _ := by rw [scale, mul_one]

  have hp (s) (_ : b ≤ s) : HasDerivAt P (-γ s) s := dP s
  have hg (s) (_ : b ≤ s) : |γ s| ≤ 1/√n := by
    have p0 : 0 ≤ P s := (tilt d s n).2.1
    have p1 : P s ≤ 1 := (tilt d s n).2.2
    unfold γ
    rw [abs_of_nonneg (div_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1)) sn.le)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right p0 (by linarith)).trans p1) sn.le
  obtain ⟨C,hf⟩ := (joint_expansion (n := Fin n) hF he).2
  constructor
  · intro s hs
    let v := sharedMean o d a z Z n a₀ b η F
    refine ⟨fun A => D s A + γ s * ∑ k, across (v s) k A,
      copy_generator a₀ e u m hf (P := P) (γ := γ) hp hg hs.1, ?_⟩
    change avg (P s) (fun A => |D s A + γ s * ∑ k, across (v s) k A -
      γ s * ∑ k, across (v s) k A|) ≤ K
    simpa only [add_sub_cancel_right] using mean s hs
  have h0 := hb.trans hS
  refine copies_total a₀ e u m hf (P := P) (γ := γ) (K := K) (D := 4*L*d^2/√n) hp hg hS (tilt d S n).2.1
    ((tilt_le hd hn.le h0).trans_lt ((div_lt_one n0).2 hn)) ?_ (fun _ => hF.bound _)
    (fun s hs => mean s ⟨hs.1.le,hs.2.le⟩) ?_
  · intro s hs
    have p0 : 0 ≤ P s := (tilt d s n).2.1
    have p1 : P s ≤ 1 := (tilt d s n).2.2
    refine ⟨?_, p1, div_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1)) sn.le⟩
    unfold P
    rw [tilt_formula hd hn.le, tilt_formula hd hn.le]
    have h := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hs.2.le sn.le))
    have hnd := sub_pos.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hd.le hnd.le)]
  · intro s hs
    have p0 : 0 ≤ P s := (tilt d s n).2.1
    have p1 : P s ≤ d/n := tilt_le hd hn.le (hb.trans hs.1.le)
    have L0 := hF.nonneg
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    calc _ ≤ 4*L*((n:ℝ)*n)*(d/n/√n)*(d/n) := by
            have h : γ s ≤ d/n/√n :=
              div_le_div_of_nonneg_right ((mul_le_of_le_one_right p0 (by linarith)).trans p1) sn.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) p1 p0 (by positivity)
          _ = _ := by field_simp

end SparseEdge.Nearby.Shared
