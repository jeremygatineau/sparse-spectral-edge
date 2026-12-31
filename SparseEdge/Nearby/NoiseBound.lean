module

public import SparseEdge.Nearby.NoiseHessian

@[expose] public section


/-! # The comparison at finite size for shifts which share their noise

`replacement_bound` compares the two ends of the interpolation of `Noise/Flow`: at time 0 the matrices have
centered coins, at time T a part of the variance is Gaussian noise, with one matrix for all shifts of the same
name `o l`. The proof is that of `Noise/Bound`. The cost of one entry (`sample_cost`) does not depend on the noise
and is taken from there. The second-order terms are now those of `Nearby/NoiseHessian`, and `skew` is the weighted
sum of their unmatched parts. In `replacement_bound_weight` the test is multiplied by a weight which depends on
the coins (`Noise/FlowTotal`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Resolvent MicroLaw MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ l, J l → ℝ} {F : (Slot J → ℝ) → ℝ}
  {L ρ : ℝ} (o : Λ → Γ)

/-! ### The weighted correlation -/

/-- An unmatched product with a weight decreasing in the counts. -/
def term (η : ∀ l, J l → ℝ) (Z : Γ → Noise) (a b : Σ l, J l) (Q : Space Λ n) : ℝ :=
  ((1+reg (η a.1 a.2) (Q.1 a.1)+reg (η b.1 b.2) (Q.1 b.1))^6)⁻¹*cross o η Z Q a b

/-- The unmatched correlations of the lower rows. -/
def skew (η : ∀ l, J l → ℝ) (Z : Γ → Noise) (Q : Space Λ n) : ℝ := ∑ a, ∑ b, term o η Z a b Q

section skew
variable (he : ∀ l j, 0 < η l j)
include he

lemma term_nonneg (Z : Γ → Noise) (Q : Space Λ n) (a b : Σ l, J l) : 0 ≤ term o η Z a b Q :=
  mul_nonneg (weight_le he Q a b).1.le (cross_nonneg o Z Q a b)

lemma skew_nonneg (Z : Γ → Noise) (Q : Space Λ n) : 0 ≤ skew o η Z Q :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => term_nonneg o he Z Q a b

lemma term_cont (Z : Γ → Noise) (a b : Σ l, J l) : Continuous (term (n := n) o η Z a b) := by
  have W (a : Σ l, J l) : Continuous fun Q : Space Λ n => lower (η a.1 a.2) (Q.1 a.1) :=
    continuous_matrix fun i j => (res_part (n := n) he a).matrix_elem (.inr i) j
  refine (Continuous.inv₀ (((continuous_const.add (reg_part he a)).add (reg_part he b)).pow 6) fun Q =>
    (inv_pos.1 (weight_le he Q a b).1).ne').mul ?_
  unfold cross
  split_ifs
  · exact continuous_const.mul ((W a).matrix_transpose.matrix_mul (W b)).norm
  · exact ((W a).matrix_conjTranspose.matrix_mul (W b)).norm.add ((W a).matrix_transpose.matrix_mul (W b)).norm

/-- A bound at fixed size, used only for integrability. -/
lemma term_bound (Z : Γ → Noise) (a b : Σ l, J l) : ∃ B, ∀ Q : Space Λ n, |term o η Z a b Q| ≤ B := by
  let c := fun a : Σ l, J l => (Fintype.card (n ⊕ n) : ℝ)/η a.1 a.2
  have cl (a : Σ l, J l) (Q : Space Λ n) : ‖lower (η a.1 a.2) (Q.1 a.1)‖ ≤ c a := by
    refine le_trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 (res_norm (he a.1 a.2) (Q.1 a.1))
    rw [frobenius_sq, frobenius_sq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨(‖1-twist (Z (o a.1))‖+2)*(c a*c b), fun Q => ?_⟩
  rw [abs_of_nonneg (term_nonneg o he Z Q a b)]
  refine (mul_le_of_le_one_left (cross_nonneg o Z Q a b) (weight_le he Q a b).2).trans ?_
  have p := mul_le_mul (cl a Q) (cl b Q) (norm_nonneg _) ((norm_nonneg _).trans (cl a Q))
  have t := (frobenius_norm_mul (lower (η a.1 a.2) (Q.1 a.1))ᵀ (lower (η b.1 b.2) (Q.1 b.1)))
  have h := (frobenius_norm_mul (lower (η a.1 a.2) (Q.1 a.1))ᴴ (lower (η b.1 b.2) (Q.1 b.1)))
  rw [frobenius_norm_transpose] at t
  rw [frobenius_norm_conjTranspose] at h
  have k := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans p
  have z := norm_nonneg (1-twist (Z (o a.1)))
  unfold cross
  split_ifs
  · linarith [mul_le_mul_of_nonneg_left (t.trans p) z]
  · linarith [mul_nonneg z k]

variable {o} in
/-- The unmatched products are integrable for every sample. -/
lemma term_fine {ι I : Type*} [Fintype ι] [Fintype I] {e : I → Space Λ n} {u : ι → Space Λ n} {m : Space Λ n}
    {p s : ℝ} (Z : Γ → Noise) (a b : Σ l, J l) : Fine e u m p s (term o η Z a b) :=
  .of_cont (term_cont o he Z a b) (term_bound o he Z a b).choose_spec

end skew

/-! ### The comparison -/

section sample
variable {w σ υ ξ ξ' R : ℝ} (he : ∀ l j, 0 < η l j) (hF : Tame F L ρ) (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
include he hF hρ hw hσ

/-- **The second-order terms at one sample.** -/
theorem sample_hess {ν β γ : ℝ} (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1) (hβ : |1-γ*w^2| ≤ β) (Z : Γ → Noise)
    (Q : Space Λ n) : |∑ p, quadJ η F Q (basis o n Z p) (basis o n Z p)
        -γ*∑ k, quadJ η F Q (dir Λ w (w*σ) k) (dir Λ w (w*σ) k)| ≤ rate η L ρ*(skew o η Z Q+ν+β) := by
  have L0 := hF.nonneg
  obtain ⟨M1, -, Mη⟩ := mass_le he hρ
  have s0 := skew_nonneg o he Z Q
  have β0 := (abs_nonneg _).trans hβ
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  have P1 : 1 ≤ (1+2*ρ)^8 := one_le_pow₀ (by linarith)
  have K1 := rate_le he hF hρ (x := mass η ρ) (le_mul_of_one_le_left (by linarith) P1)
  have K2 := rate_le he hF hρ (x := (1+2*ρ)^8) (le_mul_of_one_le_right (by linarith) M1)
  have K0 : 0 ≤ rate η L ρ := le_trans (by positivity) K2
  by_cases out : ∃ l : Σ l, J l, ρ < reg (η l.1 l.2) (Q.1 l.1)
  · obtain ⟨l, h⟩ := out
    obtain ⟨_, d, q⟩ := hF.vanish (r := coords η Q) (l := l) h
    have q0 X : quadJ η F Q X X = 0 := by rw [quadJ_apply, d, q, add_zero]
    simp only [q0, sum_const_zero, mul_zero, sub_zero, abs_zero]; positivity
  simp only [not_exists, not_lt] at out
  have scale k : quadJ η F Q (dir Λ w (w*σ) k) (dir Λ w (w*σ) k) = w^2*quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k) := by
    have : dir Λ w (w*σ) k = w • dir Λ 1 σ k := Prod.ext (funext fun r => by simp [dir, Matrix.smul_single]) rfl
    rw [this]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have size : |∑ k, quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k)| ≤ 10^8*L*mass η ρ := by
    have one k : |quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k)| ≤ 10^8*L*energy η σ Q k := by
      have := (cost_le hF he zero_le_one hσ Q k true).1
      simp only [one_mul, one_pow, cost, ite_true] at this
      linarith [abs_nonneg (rem (fun Q => F (coords η Q)) (quadJ η F) Q (-dir Λ 1 σ k)),
        abs_nonneg (quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k))]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => one k).trans ?_)
    rw [← mul_sum]; gcongr
    exact sum_energy he hρ hσ (hν.trans ν1) Q fun l => (out l).trans (by linarith)
  have corr : ∑ a, ∑ b, cross o η Z Q a b ≤ (1+2*ρ)^6*skew o η Z Q := by
    unfold skew term
    simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (cross_nonneg o Z Q a b) ?_
    rw [← div_eq_mul_inv, one_le_div (inv_pos.1 (weight_le he Q a b).1)]
    have := reg_nonneg (he a.1 a.2) (Q.1 a.1); have := reg_nonneg (he b.1 b.2) (Q.1 b.1)
    exact pow_le_pow_left₀ (by positivity) (by linarith [out a, out b]) 6
  have main := hess_contract o he hF Z hρ hσ hν ν1 Q out
  rw [sum_congr rfl fun k _ => scale k, ← mul_sum]
  set A := ∑ p, quadJ η F Q (basis o n Z p) (basis o n Z p)
  set D := ∑ k, quadJ η F Q (dir Λ 1 σ k) (dir Λ 1 σ k)
  rw [show A-γ*(w^2*D) = -(D-A)+(1-γ*w^2)*D by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  calc _ ≤ L*(2*(1+2*ρ)^2*((1+2*ρ)^6*skew o η Z Q)+mass η ρ*ν)+β*(10^8*L*mass η ρ) := by
        refine add_le_add (main.trans ?_) (mul_le_mul hβ size (abs_nonneg _) β0)
        gcongr
    _ = 2*(L*(1+2*ρ)^8)*skew o η Z Q+L*mass η ρ*ν+10^8*(L*mass η ρ)*β := by ring
    _ ≤ rate η L ρ*skew o η Z Q+rate η L ρ*ν+rate η L ρ*β := by
        have : 0 ≤ L*(1+2*ρ)^8 := by positivity
        have : 0 ≤ L*mass η ρ := by positivity
        gcongr <;> linarith
    _ = _ := by ring

/-- **Comparison of coins and shared Gaussian noise at finite size**, with a weight which depends on the coins. -/
theorem replacement_bound_weight {ν ε β π μ T D g G δ : ℝ} {P γ : ℝ → ℝ} {W W' : ℝ → (n × n → Bool) → ℝ}
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ l j, η l j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ l, J l, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Λ n) (hT : 0 < T) (cont : Continuous P)
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s ∧ γ s ≤ g ∧ γ s*w^2 ≤ 1 ∧ |1-γ s*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*P s) ≤ D)
    (typical : ∀ s ∈ Set.Ioo 0 T, ev (basis o n Z) (dir Λ w (w*σ)) base (P s) s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, ev (basis o n Z) (dir Λ w (w*σ)) base (P s) s (skew o η Z) ≤ μ)
    (weight : Weight P γ T G δ W W') :
    |wev (basis o n Z) (dir Λ w (w*σ)) base (P 0) 0 (W 0) (fun Q => F (coords η Q))
        -wev (basis o n Z) (dir Λ w (w*σ)) base (P T) T (W T) (fun Q => F (coords η Q))| ≤
      T*(G*(rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π))+L*δ+√δ*((16*L^2*mass η ρ+1)/2)) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  set K := rate η L ρ
  obtain ⟨C, hf⟩ := (joint_expansion (n := n) hF he).2
  let b : Space Λ n → ℝ := (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1
  have fb s : Fine (basis o n Z) (dir Λ w (w*σ)) base (P s) s b :=
    .open ((low_open he _).sdiff (regular_closed he hυ))
  have fs s : Fine (basis o n Z) (dir Λ w (w*σ)) base (P s) s (skew o η Z) :=
    .sum _ fun a => .sum _ fun c => term_fine he Z a c
  refine flow_total_weight (basis o n Z) (dir Λ w (w*σ)) base hf hT cont.continuousOn deriv
    (fun s hs => ⟨(range s hs).1, (range s hs).2.1, (range s hs).2.2.1⟩) (c := K*ε*g)
    (φ := fun _ Q => K*(ν+β+ε+R/υ^2)+(K*skew o η Z Q+K*b Q)) (K := K*(μ+ν+β+(1+D)*ε+R/υ^2+π))
    (fun s => (Fine.const _).add (((fs s).mul K).add ((fb s).mul K))) (fun s hs A Q => ?_) (fun s hs => ?_)
    (fun Q => hF.bound _) weight fun s hs A Q => sample_jump he hF hρ (hν.trans ν1) hσ (range s hs).2.2.1
      (range s hs).2.2.2.2.1 A Q
  · obtain ⟨-, -, g0, g1, gw, hβ, -⟩ := range s hs
    have h1 := sample_hess o he hF hρ hw hσ hν ν1 hβ Z Q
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

/-- **Comparison of coins and shared Gaussian noise at finite size.** -/
theorem replacement_bound {ν ε β π μ T D g : ℝ} {P γ : ℝ → ℝ} (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ l j, η l j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ l, J l, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Λ n) (hT : 0 < T) (cont : Continuous P)
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s ∧ γ s ≤ g ∧ γ s*w^2 ≤ 1 ∧ |1-γ s*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*P s) ≤ D)
    (typical : ∀ s ∈ Set.Ioo 0 T, ev (basis o n Z) (dir Λ w (w*σ)) base (P s) s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 T, ev (basis o n Z) (dir Λ w (w*σ)) base (P s) s (skew o η Z) ≤ μ) :
    |ev (basis o n Z) (dir Λ w (w*σ)) base (P 0) 0 (fun Q => F (coords η Q))
        -ev (basis o n Z) (dir Λ w (w*σ)) base (P T) T (fun Q => F (coords η Q))| ≤
      T*(rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π)) := by
  simpa [wev_one] using replacement_bound_weight o he hF hρ hw hσ hν ν1 hε hξ hR hυ wide off Z base hT cont deriv range
    typical corr (.one P γ T)

end sample
end SparseEdge.Nearby.Shared
