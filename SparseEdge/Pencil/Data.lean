module

public import SparseEdge.Pencil.Path
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! # Gaussian pencils with matching data

Let Δ_1, …, Δ_k be deterministic invertible matrices, J_q = Δ_q⁻¹, and K_q = Δ_q + √T 𝒩 with ONE matrix 𝒩 of independent
standard Gaussian entries, circular or real. The joint law of the regularized counts
R_q(κ_q) = Σ_j κ_q²/(s_j(K_q)²+κ_q²) depends, up to small errors, only on the numbers
g_{qq'} = T² Tr J_q J_{q'}* (`gramT`) and
C = T⁴ Tr J_{q₁} J_{q₂}* J_{q₃} J_{q₄}* (`quartT`), if all numbers C are close to one constant c (`pencil_data`,
`pencil_data_limit`). The
sizes of the two families are arbitrary. Several indices q may have the same matrix Δ_q with different widths κ_q.

For real noise the family has to be closed under conjugation: there is a map σ of the indices with Δ_σ(q) = conj Δ_q and
κ_σ(q) = κ_q (`pencil_data_real`, `pencil_data_real_limit`). Both cases follow from one theorem (`pencil_data_sym`).

The proof moves from one family to the other through block matrices with a third block T/b · 1 (`Path`), and bounds the
derivative by repeated Gaussian integration by parts (`Induction`). No bound on the traces of (J_q J_q*)³ is needed. -/

open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The assumptions on one family Δ_q: all Δ_q are invertible, T²‖J_q‖² ≤ T^(-ε) in the operator norm, and the numbers
T² Tr J_q J_{q'}* differ from T by at most √T. -/
structure Admissible {n : Type} [Fintype n] [DecidableEq n] (T ε : ℝ) (Δ : ι → Matrix n n ℂ) : Prop where
  unit : ∀ q, IsUnit (Δ q).det
  small : ∀ q, (T*opNorm (Δ q)⁻¹)^2 ≤ T^(-ε)
  gram : ∀ q q', ‖gramT T Δ q q'-T‖ ≤ √T

lemma complex_square : ∑ a, complexNoise.e a^2 = 0 := by
  change ∑ a : Fin 2, complexNoise.e a^2 = 0
  rw [Fin.sum_univ_two]
  simp [complexNoise, mul_pow]

/-- The bounds of `Small` from the assumptions of the theorem. -/
lemma Admissible.toSmall {n : Type} [Fintype n] [DecidableEq n] {T ε δ c a Q : ℝ} {Δ : ι → Matrix n n ℂ}
    (h : Admissible T ε Δ) (hT : 1 ≤ T) (hδ : δ ≤ ε/2) (c0 : 0 ≤ c)
    (hC : ∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ a) (hQ : c+a ≤ Q) : Small T (T^(-δ)) (2*T) Q Δ where
  op q := by
    have T0 : 0 < T := one_pos.trans_le hT
    refine le_of_sq_le_sq ((h.small q).trans ?_) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul T0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  gram q q' := by
    have T0 : 0 < T := one_pos.trans_le hT
    have s : √T ≤ T := Real.sqrt_le_iff.2 ⟨T0.le, by nlinarith⟩
    have := (norm_add_le (gramT T Δ q q'-T) (T:ℂ)).trans (add_le_add_left (h.gram q q') _)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg T0.le] at this
    linarith
  quart q₁ q₂ q₃ q₄ := by
    have := (norm_add_le (quartT T Δ q₁ q₂ q₃ q₄-c) (c:ℂ)).trans (add_le_add_left (hC q₁ q₂ q₃ q₄) _)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg c0] at this
    linarith

/-- The size M and the number b of the third block. The number q bounds all constants. -/
lemma exists_third {T δ c q : ℝ} (hT : 1 ≤ T) (d0 : 0 < δ) (d1 : δ ≤ 1/8) (c0 : 0 < c) (hc : c+1 ≤ q) :
    ∃ (M : ℕ) (b h : ℝ), 0 < b ∧ b ≤ T^(-δ) ∧ M*b^2 = h*T ∧ M*b^4 = c ∧ 0 ≤ h ∧ h ≤ q*T^(-δ) ∧ h*√T ≤ q*T^(-δ) := by
  have T0 : 0 < T := one_pos.trans_le hT
  have pw (x y : ℝ) : T^x*T^y = T^(x+y) := (Real.rpow_add T0 x y).symm
  have one : 1 ≤ T^(4*δ) := Real.one_le_rpow hT (by positivity)
  let M := ⌈c*T^(4*δ)⌉₊
  have Ml : c*T^(4*δ) ≤ M := Nat.le_ceil _
  have Mu : M ≤ q*T^(4*δ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ c*T^(4*δ))).le
    calc (M:ℝ) ≤ c*T^(4*δ)+1 := this
      _ ≤ (c+1)*T^(4*δ) := by linarith
      _ ≤ _ := by gcongr
  have M0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) Ml
  have q0 : 0 < q := by linarith
  let b := √√(c/M)
  have b0 : 0 < b := by positivity
  have b2 : b^2 = √(c/M) := Real.sq_sqrt (by positivity)
  have b4 : b^4 = c/M := by rw [show b^4 = (b^2)^2 by ring, b2, Real.sq_sqrt (by positivity)]
  have m4 : M*b^4 = c := by rw [b4]; field_simp
  have m2 : M*b^2 ≤ q*T^(2*δ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (M*b^2)^2 = M*(M*b^4) := by ring
      _ = M*c := by rw [m4]
      _ ≤ (q*T^(4*δ))*q := by gcongr; linarith
      _ = (q*T^(2*δ))^2 := by rw [mul_pow, sq (T^(2*δ)), pw]; ring_nf
  have hb : M*b^2/T ≤ q*T^(2*δ-1) := by
    rw [div_le_iff₀ T0, mul_assoc]
    have : T^(2*δ-1)*T = T^(2*δ) := by nth_rw 2 [← Real.rpow_one T]; rw [pw]; ring_nf
    rw [this]; exact m2
  refine ⟨M, b, M*b^2/T, b0, ?_, by field_simp, m4, by positivity, hb.trans ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have : (T^(-δ))^4*T^(4*δ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul T0.le, pw]; push_cast; ring_nf; simp
    rw [b4, div_le_iff₀ M0]
    calc c = (T^(-δ))^4*(c*T^(4*δ)) := by linear_combination -c*this
      _ ≤ _ := by gcongr
  · gcongr; linarith
  · calc _ ≤ q*T^(2*δ-1)*√T := by gcongr
      _ = q*(T^(2*δ-1)*T^(1/2:ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = q*T^(2*δ-1/2) := by rw [pw]; ring_nf
      _ ≤ _ := by gcongr; linarith

/-- Gaussian pencils with matching data for both kinds of noise. See `pencil_data` and `pencil_data_real`. -/
theorem pencil_data_sym_rate {N : Noise} {t : ℝ} {σ : ι → ι} {κ : ι → ℝ} (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) :
    ∃ E δ : ℝ, 0 ≤ E ∧ 0 < δ ∧ δ = min (ε/2) (1/8) ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
      (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T c a : ℝ),
      Closed t σ Δ → Closed t σ Δ' → 1 ≤ T → 0 ≤ c → c ≤ c₀ → 0 ≤ a →
      Admissible T ε Δ → Admissible T ε Δ' → (∀ q q', ‖gramT T Δ q q'-gramT T Δ' q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ' q₁ q₂ q₃ q₄-c‖ ≤ a) →
      |pencilMean N κ F T Δ-pencilMean N κ F T Δ'| ≤ E*(a+T^(-δ)) := by
  obtain ⟨p, r, v, p', r', v', S, S1, P⟩ := exists_profile
  let δ := min (ε/2) (1/8)
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1/8 := min_le_right _ _
  have d2 : δ ≤ ε/2 := min_le_left _ _
  let j := ⌈2/δ⌉₊+1
  have hj : 3/2 ≤ δ*(j-1) := by
    have := Nat.le_ceil (2/δ)
    rw [div_le_iff₀ d0] at this
    simp only [j]; push_cast; linarith
  obtain ⟨E, E0, hE⟩ := path_flow_sym hN hκ hF hs (j+1) P
  obtain ⟨B, hB⟩ := hF.continuous.bounded_above_of_compact_support hs
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let q := |c₀|+3
  have q3 : 3 ≤ q := by simp only [q]; linarith [abs_nonneg c₀]
  refine ⟨E*(12*S*q^2)+4*B*q, δ, by positivity, d0, rfl, fun m k _ _ _ _ Δ Δ' T c a k₁ k₂ hT c0 hc a0 hA hA' hg hC hC' => ?_⟩
  have T0 : 0 < T := one_pos.trans_le hT
  set β := T^(-δ) with hβ
  have β0 : 0 < β := by positivity
  have β1 : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
  by_cases big : 1 < 2*q*(a+β)
  · -- the trivial bound
    have tr {n : Type} [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ) : |pencilMean N κ F T Δ| ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := std (n × n × Fin N.c))
        (.of_forall fun g => hB fun q => reg (κ q) (Δ q+√T • N.mat g))
      simpa [pencilMean] using this
    calc _ ≤ B+B := (abs_sub _ _).trans (add_le_add (tr Δ) (tr Δ'))
      _ ≤ (B+B)*(2*q*(a+β)) := le_mul_of_one_le_right (by linarith) big.le
      _ ≤ _ := by
        have : 0 ≤ E*(12*S*q^2)*(a+β) := by positivity
        linarith
  rw [not_lt] at big
  have a1 : a+β ≤ 1 := by nlinarith
  have βa : β ≤ a+β := by linarith
  have cq : c+3 ≤ q := by simp only [q]; linarith [le_abs_self c₀]
  obtain ⟨M, b, h, b0, bβ, two, four, h0, h1, h2⟩ :=
    exists_third (q := q) hT d0 d1 (by linarith : 0 < c+β) (by linarith)
  have hq : h ≤ q*(a+β) := h1.trans (by gcongr)
  have near {z : ℂ} (hz : ‖z-c‖ ≤ a) : ‖z-((c+β : ℝ) : ℂ)‖ ≤ a+β := by
    have := (norm_sub_le (z-c) (β:ℂ)).trans (add_le_add_left hz _)
    rw [Complex.norm_real, Real.norm_of_nonneg β0.le] at this
    rwa [show z-((c+β : ℝ) : ℂ) = z-c-β by push_cast; ring]
  have last : T*(β^j*√(2*(2*T))) ≤ 2*β := by
    have s : √(2*(2*T)) = 2*T^(1/2:ℝ) := by
      rw [show 2*(2*T) = 2^2*T by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
    have e : β^j = T^(-(δ*j)) := by rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul T0.le]; ring_nf
    calc _ = 2*(T^(1:ℝ)*T^(-(δ*j))*T^(1/2:ℝ)) := by rw [s, e, Real.rpow_one]; ring
      _ = 2*T^(1-δ*j+1/2) := by rw [← Real.rpow_add T0, ← Real.rpow_add T0]; ring_nf
      _ ≤ _ := by rw [hβ]; gcongr; linarith
  have S0 : 0 < S := by linarith
  have A0 : 0 ≤ a+β := by positivity
  have qq : 3*q ≤ q^2 := by nlinarith
  have key := hE k m M Δ Δ' T β (2*T) q (a+β) b (c+β) h √T (12*S*q^2*(a+β)) k₁ k₂ hA.unit hA'.unit hT b0 β0.le β1
    (by linarith) (by linarith) (hA.toSmall hT d2 c0 hC (by linarith)) (hA'.toSmall hT d2 c0 hC' (by linarith))
    (third_small T0 b0 bβ (by rw [two]; nlinarith) (by rw [four]; linarith)) two four h0 (by linarith)
    hA.gram (fun i i' => (hg i i').trans (by linarith)) (fun _ _ _ _ => near (hC _ _ _ _))
    (fun _ _ _ _ => near (hC' _ _ _ _)) ?_ ?_ ?_ ?_ (Nat.succ_pos j)
  · refine key.trans ?_
    have : 0 ≤ 4*B*q*(a+β) := by positivity
    linarith
  · -- the traces of degree two
    have u : h*√T ≤ q*(a+β) := h2.trans (by gcongr)
    calc _ = S*(2*(a+β)+h*√T) := by ring
      _ ≤ S*(2*(a+β)+q*(a+β)) := by gcongr
      _ = S*(a+β)*(2+q) := by ring
      _ ≤ S*(a+β)*(6*q^2) := by gcongr; linarith
      _ = _ := by ring
  · -- the traces of degree four
    have u : h*(c+β) ≤ q*(a+β)*q := mul_le_mul hq (by linarith) (by positivity) (by positivity)
    calc _ = S*(4*(a+β)+3*(h*(c+β))) := by ring
      _ ≤ S*(4*(a+β)+3*(q*(a+β)*q)) := by gcongr
      _ = S*(a+β)*(4+3*q^2) := by ring
      _ ≤ S*(a+β)*(6*q^2) := by gcongr; linarith
      _ = _ := by ring
  · -- the longer traces
    calc _ = 12*S*q*β := by ring
      _ ≤ 12*S*q^2*(a+β) := by gcongr; nlinarith
  · -- the remainder
    rw [Nat.add_sub_cancel]
    calc _ ≤ 3*(2*S)*(2*β) := by gcongr
      _ = 12*S*1*β := by ring
      _ ≤ 12*S*q^2*(a+β) := by gcongr; nlinarith

/-- Matching data with the exponent left implicit. -/
theorem pencil_data_sym {N : Noise} {t : ℝ} {σ : ι → ι} {κ : ι → ℝ} (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) :
    ∃ E δ : ℝ, 0 ≤ E ∧ 0 < δ ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
      (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T c a : ℝ),
      Closed t σ Δ → Closed t σ Δ' → 1 ≤ T → 0 ≤ c → c ≤ c₀ → 0 ≤ a →
      Admissible T ε Δ → Admissible T ε Δ' → (∀ q q', ‖gramT T Δ q q'-gramT T Δ' q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ' q₁ q₂ q₃ q₄-c‖ ≤ a) →
      |pencilMean N κ F T Δ-pencilMean N κ F T Δ'| ≤ E*(a+T^(-δ)) := by
  obtain ⟨E, δ, hE, hδ, _, bound⟩ := pencil_data_sym_rate hN hκ hF hs hε c₀
  exact ⟨E, δ, hE, hδ, bound⟩

/-- **Gaussian pencils with matching data.** Let a bound the differences of the numbers T² Tr J_q J_{q'}* of the two
families, and the distances of the numbers T⁴ Tr J_{q₁} J_{q₂}* J_{q₃} J_{q₄}* of both families from c. Then the means
of F(R_1(κ_1), …, R_k(κ_k)) differ by at most E(a+T^(-δ)). The constants E and δ > 0 depend only on F, κ, ε and an upper
bound c₀ of c. -/
theorem pencil_data {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) : ∃ E δ : ℝ, 0 ≤ E ∧ 0 < δ ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m]
      [Fintype k] [DecidableEq k] (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T c a : ℝ), 1 ≤ T → 0 ≤ c → c ≤ c₀ →
      0 ≤ a → Admissible T ε Δ → Admissible T ε Δ' → (∀ q q', ‖gramT T Δ q q'-gramT T Δ' q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ' q₁ q₂ q₃ q₄-c‖ ≤ a) →
      |pencilMean complexNoise κ F T Δ-pencilMean complexNoise κ F T Δ'| ≤ E*(a+T^(-δ)) :=
  let ⟨E, δ, E0, d0, h⟩ := pencil_data_sym (.circular complex_square κ) hκ hF hs hε c₀
  ⟨E, δ, E0, d0, fun m k _ _ _ _ Δ Δ' T c a => h m k Δ Δ' T c a (closed_zero _ _) (closed_zero _ _)⟩

/-- **Gaussian pencils with matching data, for real noise.** The two families are closed under conjugation with the same
map σ of the indices, and the widths of q and σ(q) agree. The conclusion is that of `pencil_data`. In the applications σ
is an involution. This is not used. -/
theorem pencil_data_real {σ : ι → ι} {κ : ι → ℝ} (hσ : ∀ q, κ (σ q) = κ q) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) :
    ∃ E δ : ℝ, 0 ≤ E ∧ 0 < δ ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
      (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T c a : ℝ),
      (∀ q, Δ (σ q) = (Δ q).map conj) → (∀ q, Δ' (σ q) = (Δ' q).map conj) → 1 ≤ T → 0 ≤ c → c ≤ c₀ → 0 ≤ a →
      Admissible T ε Δ → Admissible T ε Δ' → (∀ q q', ‖gramT T Δ q q'-gramT T Δ' q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ' q₁ q₂ q₃ q₄-c‖ ≤ a) →
      |pencilMean realNoise κ F T Δ-pencilMean realNoise κ F T Δ'| ≤ E*(a+T^(-δ)) :=
  let ⟨E, δ, E0, d0, h⟩ := pencil_data_sym (.real hσ) hκ hF hs hε c₀
  ⟨E, δ, E0, d0, fun m k _ _ _ _ Δ Δ' T c a k₁ k₂ => h m k Δ Δ' T c a (fun _ => k₁) fun _ => k₂⟩

/-- The qualitative form for both kinds of noise. See `pencil_data_limit` and `pencil_data_real_limit`. -/
theorem pencil_data_sym_limit {N : Noise} {t : ℝ} {σ : ι → ι} {κ : ι → ℝ} (hN : Symmetry N t σ κ)
    (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) {m k : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {Δ : ∀ i, ι → Matrix (m i) (m i) ℂ} {Δ' : ∀ i, ι → Matrix (k i) (k i) ℂ}
    (kΔ : ∀ᶠ i in atTop, Closed t σ (Δ i)) (kΔ' : ∀ᶠ i in atTop, Closed t σ (Δ' i))
    (hΔ : ∀ᶠ i in atTop, Admissible (T i) ε (Δ i)) (hΔ' : ∀ᶠ i in atTop, Admissible (T i) ε (Δ' i))
    (hg : ∀ q q', Tendsto (fun i => gramT (T i) (Δ i) q q'-gramT (T i) (Δ' i) q q') atTop (𝓝 0))
    (hC : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ i) q₁ q₂ q₃ q₄) atTop (𝓝 c))
    (hC' : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ' i) q₁ q₂ q₃ q₄) atTop (𝓝 c)) :
    Tendsto (fun i => pencilMean N κ F (T i) (Δ i)-pencilMean N κ F (T i) (Δ' i)) atTop
      (𝓝 0) := by
  obtain ⟨E, δ, -, d0, h⟩ := pencil_data_sym hN hκ hF hs hε c
  let x (i : ℕ) (p : ι × ι) : ℝ := ‖gramT (T i) (Δ i) p.1 p.2-gramT (T i) (Δ' i) p.1 p.2‖
  let y (i : ℕ) (p : ι × ι × ι × ι) : ℝ := ‖quartT (T i) (Δ i) p.1 p.2.1 p.2.2.1 p.2.2.2-c‖
  let z (i : ℕ) (p : ι × ι × ι × ι) : ℝ := ‖quartT (T i) (Δ' i) p.1 p.2.1 p.2.2.1 p.2.2.2-c‖
  let a (i : ℕ) : ℝ := ∑ p, x i p+∑ p, y i p+∑ p, z i p
  have sx (i) : 0 ≤ ∑ p, x i p := sum_nonneg fun _ _ => norm_nonneg _
  have sy (i) : 0 ≤ ∑ p, y i p := sum_nonneg fun _ _ => norm_nonneg _
  have sz (i) : 0 ≤ ∑ p, z i p := sum_nonneg fun _ _ => norm_nonneg _
  have lx (i p) : x i p ≤ ∑ p, x i p := single_le_sum (f := x i) (fun _ _ => norm_nonneg _) (mem_univ p)
  have ly (i p) : y i p ≤ ∑ p, y i p := single_le_sum (f := y i) (fun _ _ => norm_nonneg _) (mem_univ p)
  have lz (i p) : z i p ≤ ∑ p, z i p := single_le_sum (f := z i) (fun _ _ => norm_nonneg _) (mem_univ p)
  have ta : Tendsto a atTop (𝓝 0) := by
    have tx : Tendsto (fun i => ∑ p, x i p) atTop (𝓝 (∑ p : ι × ι, 0)) :=
      tendsto_finsetSum _ fun p _ => by simpa using (hg p.1 p.2).norm
    have ty : Tendsto (fun i => ∑ p, y i p) atTop (𝓝 (∑ p : ι × ι × ι × ι, 0)) :=
      tendsto_finsetSum _ fun p _ => tendsto_iff_norm_sub_tendsto_zero.1 (hC _ _ _ _)
    have tz : Tendsto (fun i => ∑ p, z i p) atTop (𝓝 (∑ p : ι × ι × ι × ι, 0)) :=
      tendsto_finsetSum _ fun p _ => tendsto_iff_norm_sub_tendsto_zero.1 (hC' _ _ _ _)
    simpa using (tx.add ty).add tz
  have lim : Tendsto (fun i => E*(a i+(T i)^(-δ))) atTop (𝓝 0) := by
    simpa using (ta.add ((tendsto_rpow_neg_atTop d0).comp hT)).const_mul E
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [kΔ, kΔ', hΔ, hΔ', hT.eventually_ge_atTop 1] with i k1 k2 h1 h2 h3
  exact h _ _ _ _ _ c (a i) k1 k2 h3 hc le_rfl (by linarith [sx i, sy i, sz i]) h1 h2
    (fun q q' => by linarith [lx i (q, q'), sy i, sz i])
    (fun q₁ q₂ q₃ q₄ => by linarith [ly i (q₁, q₂, q₃, q₄), sx i, sz i])
    (fun q₁ q₂ q₃ q₄ => by linarith [lz i (q₁, q₂, q₃, q₄), sx i, sy i])

/-- **The qualitative form.** Along a sequence with T → ∞ the difference of the means for two admissible families tends
to zero, if the differences of the numbers T² Tr J_q J_{q'}* tend to zero and all numbers
T⁴ Tr J_{q₁} J_{q₂}* J_{q₃} J_{q₄}* tend to c. -/
theorem pencil_data_limit {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) {m k : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {Δ : ∀ i, ι → Matrix (m i) (m i) ℂ} {Δ' : ∀ i, ι → Matrix (k i) (k i) ℂ}
    (hΔ : ∀ᶠ i in atTop, Admissible (T i) ε (Δ i)) (hΔ' : ∀ᶠ i in atTop, Admissible (T i) ε (Δ' i))
    (hg : ∀ q q', Tendsto (fun i => gramT (T i) (Δ i) q q'-gramT (T i) (Δ' i) q q') atTop (𝓝 0))
    (hC : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ i) q₁ q₂ q₃ q₄) atTop (𝓝 c))
    (hC' : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ' i) q₁ q₂ q₃ q₄) atTop (𝓝 c)) :
    Tendsto (fun i => pencilMean complexNoise κ F (T i) (Δ i)-pencilMean complexNoise κ F (T i) (Δ' i)) atTop
      (𝓝 0) :=
  pencil_data_sym_limit (.circular complex_square κ) hκ hF hs hε hc hT (.of_forall fun _ => closed_zero _ _)
    (.of_forall fun _ => closed_zero _ _) hΔ hΔ' hg hC hC'

/-- **The qualitative form for real noise.** The two families are closed under conjugation as in `pencil_data_real`. -/
theorem pencil_data_real_limit {σ : ι → ι} {κ : ι → ℝ} (hσ : ∀ q, κ (σ q) = κ q) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) {m k : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {Δ : ∀ i, ι → Matrix (m i) (m i) ℂ} {Δ' : ∀ i, ι → Matrix (k i) (k i) ℂ}
    (kΔ : ∀ᶠ i in atTop, ∀ q, Δ i (σ q) = (Δ i q).map conj)
    (kΔ' : ∀ᶠ i in atTop, ∀ q, Δ' i (σ q) = (Δ' i q).map conj)
    (hΔ : ∀ᶠ i in atTop, Admissible (T i) ε (Δ i)) (hΔ' : ∀ᶠ i in atTop, Admissible (T i) ε (Δ' i))
    (hg : ∀ q q', Tendsto (fun i => gramT (T i) (Δ i) q q'-gramT (T i) (Δ' i) q q') atTop (𝓝 0))
    (hC : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ i) q₁ q₂ q₃ q₄) atTop (𝓝 c))
    (hC' : ∀ q₁ q₂ q₃ q₄, Tendsto (fun i => quartT (T i) (Δ' i) q₁ q₂ q₃ q₄) atTop (𝓝 c)) :
    Tendsto (fun i => pencilMean realNoise κ F (T i) (Δ i)-pencilMean realNoise κ F (T i) (Δ' i)) atTop
      (𝓝 0) :=
  pencil_data_sym_limit (.real hσ) hκ hF hs hε hc hT (kΔ.mono fun _ h _ => h) (kΔ'.mono fun _ h _ => h) hΔ hΔ' hg hC
    hC'

end SparseEdge.Pencil
