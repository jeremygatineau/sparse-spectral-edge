module

public import SparseEdge.Noise.Replace
public import SparseEdge.Rows.Slots

@[expose] public section


/-! # The correlation input of noise replacement

`corr_bound` bounds the weighted correlation of the lower rows by a subpower multiple of n^{-1/4}, uniformly for
times up to n^{1/4}. The size D of the finite estimate is a sum of all constants, the diagonal estimate and log n.
`weighted_cross` writes a cross term as the products of two slots. `corr_input` is the hypothesis `corr` in the
form used by the replacement and mixture theorems. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green SingularValues Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-- A weighted cross term in the products of the two slots. -/
lemma weighted_cross {d s ν : ℝ} {n : ℕ} (hd : 0 < d) (hν : 0 < ν) (nν : (n:ℝ) = 1/ν^4) (he : ∀ r j, 0 < η r j)
    (z : Γ → ℂ) (Z : Γ → Noise) (l l' : Σ r, J r) (ω : Fin n → Entry (Fin n) (Tones Z n)) :
    let Q := draw d (ν^3) z Z n s (toJoint Z ω).1 (toJoint Z ω).2
    let a := slot Z z d s ν n l.1 (η l.1 l.2)
    let b := slot Z z d s ν n l'.1 (η l'.1 l'.2)
    ((1+reg (η l.1 l.2) (Q.1 l.1)+reg (η l'.1 l'.2) (Q.1 l'.1))^6)⁻¹*cross η Z Q l l' =
      if l.1 = l'.1 then ‖1-twist (Z l.1)‖*a.mix b ω else a.conj.mix b ω+a.mix b ω := by
  intro Q a b
  have e : ∀ l : Σ r, J r, Q.1 l.1 = (slot Z z d s ν n l.1 (η l.1 l.2)).P ω := fun l => draw_model Z z hd hν nν l.1 ω
  have h₁ := he l.1 l.2
  have h₂ := he l'.1 l'.2
  have m : ∀ c : Slot (Fin n) (Entry (Fin n) (Tones Z n)), c.κ = η l.1 l.2 → c.mix b ω =
      ((1+reg (η l.1 l.2) (c.P ω)+reg (η l'.1 l'.2) (b.P ω))^6)⁻¹*‖SS (η l.1 l.2) (η l'.1 l'.2) (c.P ω) (b.P ω)‖ :=
    fun c hc => by
      have := reg_nonneg h₁ (c.P ω); have := reg_nonneg h₂ (b.P ω)
      rw [Slot.mix, Slot.pairRoot, Slot.cross, Slot.count, Slot.count, hc, show b.κ = η l'.1 l'.2 from rfl, inv_pow,
        show 12 = 2*6 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [m a rfl, m a.conj rfl, a.conj_P ω, reg_conj, SS_conj h₁]
  unfold cross SS
  rw [e l, e l']
  split_ifs <;> ring

/-- **The weighted correlation at one n.** -/
theorem corr_finite_at {d g c D ν s : ℝ} {n : ℕ} (L : Large d g c D ν n) (hn : 0 < n) (he : ∀ r j, 0 < η r j)
    {U : ℝ} (one : 1 ≤ U) (small : D^9*ν*U ≤ 1)
    (W : ∀ l : Σ r, J r, η l.1 l.2*U ≤ D ∧ 1 ≤ D*U*η l.1 l.2) (s0 : 0 ≤ s) (sν : s*ν ≤ 1) {z : Γ → ℂ} {Z : Γ → Noise}
    (hz : ∀ r, ‖z r‖ ≤ (1+√d)/2) (diag : ∀ l : Σ r, J r, Diagonal Z z d s c D ν (η l.1 l.2) n l.1)
    (hp : ∀ r l, r ≠ l → g ≤ ‖z r*z l-1‖ ∧ g ≤ ‖conj (z r)*z l-1‖)
    (hk : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖z r^2-1‖) :
    noisy d (ν^3) z Z n s (skew η Z) ≤ (Fintype.card (Σ r, J r))^2*(2*(D^47*U^3*ν)) := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have D0 : 0 < D := by linarith
  have u0 : 0 < U := by linarith
  have ok := fun l : Σ r, J r => slot_ok_at L one small (W l).1 (W l).2 s0 sν (hz l.1) (diag l)
  refine corr_of_square (by linarith) (pow_pos hν 3) hn he (by positivity) fun l l' => ?_
  refine noisy_le Z _ ((weighted_cont he Z l l').pow 2) (fun _ => sq_nonneg _) ?_
  simp only [weighted_cross (show 0 < d by linarith) hν L.nν he]
  have tr := fun h => pair_transpose_at L s0 sν (ok l) (ok l') (W l).1 (W l').1 h
  by_cases e : l.1 = l'.1
  · simp only [ite_eq_left e]
    rcases hk l.1 with k | ⟨k, h⟩
    · simp only [k, twist_real, sub_self, norm_zero, zero_mul]
      exact (avg_of (integrable_const (0:ℝ)) (by simp; positivity)).mono (fun _ => by simp) le_rfl
    · simp only [k, twist_complex, sub_zero, norm_one, one_mul]
      exact (tr (fun _ => by rw [k, twist_complex]) (by rw [← e, ← pow_two]; exact h)).mono (fun _ => le_rfl)
        (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) one_le_two) 2)
  · simp only [ite_eq_right e]
    refine (((pair_adjoint_at L s0 sν (ok l) (ok l') (W l).1 (W l').1 e (hp _ _ e).2).const_mul zero_le_two).add
      ((tr (fun h => absurd h e) (hp _ _ e).1).const_mul zero_le_two)).mono (fun ω => ?_) (le_of_eq (by ring))
    exact add_sq_le.trans_eq (by ring)

theorem corr_finite {d g c D ν s : ℝ} {n : ℕ} (L : Large d g c D ν n) (hn : 0 < n) (he : ∀ r j, 0 < η r j)
    (W : ∀ l : Σ r, J r, η l.1 l.2 ≤ D ∧ 1 ≤ D*η l.1 l.2) (s0 : 0 ≤ s) (sν : s*ν ≤ 1) {z : Γ → ℂ} {Z : Γ → Noise}
    (hz : ∀ r, ‖z r‖ ≤ (1+√d)/2) (diag : ∀ l : Σ r, J r, Diagonal Z z d s c D ν (η l.1 l.2) n l.1)
    (hp : ∀ r l, r ≠ l → g ≤ ‖z r*z l-1‖ ∧ g ≤ ‖conj (z r)*z l-1‖)
    (hk : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖z r^2-1‖) :
    noisy d (ν^3) z Z n s (skew η Z) ≤ (Fintype.card (Σ r, J r))^2*(2*(D^47*ν)) := by
  simpa only [one_pow, mul_one] using corr_finite_at L hn he (U := 1) le_rfl (by simpa using L.small)
    (by simpa using W) s0 sν hz diag hp hk

/-- The shifts stay near the unit circle and away from the resonances z_r z_l = 1, conj z_r z_l = 1.
For circular noise z_r² stays away from 1. Real noise needs no condition at a single shift. -/
structure Apart (z : Γ → ℕ → ℂ) (Z : Γ → Noise) (α g : ℝ) : Prop where
  pos : 0 < α
  gap : 0 < g
  circle : ∀ᶠ n : ℕ in atTop, ∀ r, ∃ v : ℂ, ‖v‖ = 1 ∧ ‖z r n-v‖ ≤ 1/(n:ℝ)^α
  pair : ∀ᶠ n in atTop, ∀ r l, r ≠ l → g ≤ ‖z r n*z l n-1‖ ∧ g ≤ ‖conj (z r n)*z l n-1‖
  kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ ∀ᶠ n in atTop, g ≤ ‖z r n^2-1‖

/-- **The weighted correlation is of order n^{-1/4}** up to a subpower factor, uniformly for times
up to n^{1/4}. -/
theorem corr_bound {d : ℝ} (hd : 1 < d) (he : ∀ r j, 0 < η r j) {z : Γ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ}
    (A : Apart z Z α g) : ∃ m : ℕ → ℝ, Micro.Subpower m ∧ (∀ n, 0 ≤ m n) ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
    s ≤ (n:ℝ)^(1/4:ℝ) →
      noisy d (((n:ℝ)^(-(1/4):ℝ))^3) (fun r => z r n) Z n s (skew η Z) ≤ m n*(n:ℝ)^(-(1/4):ℝ) := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨c, hc, hb⟩ := noisy_diagonals hd A.pos
  obtain ⟨D, sD, D1, hD⟩ := exists_large hd A.gap hc (hb.mono fun n h => h.1)
    (H := fun l : Σ r, J r => η l.1 l.2) fun l => he l.1 l.2
  refine ⟨fun n => ((Fintype.card (Σ r, J r):ℝ)^2*2)*D n^47, (Micro.sp_const _).mul (sD.pow 47),
    fun n => by have := D1 n; positivity, ?_⟩
  have kd : ∀ᶠ n in atTop, ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖z r n^2-1‖ := eventually_all.2 fun r => by
    rcases A.kind r with k | ⟨k, h⟩
    · exact Eventually.of_forall fun n => .inl k
    · filter_upwards [h] with n h using .inr ⟨k, h⟩
  filter_upwards [hb, hD, (Micro.sp_const 1 α A.pos).eventually_le_const (half_pos sd), A.circle, A.pair, kd,
    eventually_gt_atTop 0] with n hb ⟨L, W⟩ near hz hp hk hn s s0 sT
  have sν : s*(n:ℝ)^(-(1/4):ℝ) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)]; exact sT
  choose v hv hzv using hz
  refine (corr_finite L hn he W s0 sν (fun r => ?_) (fun l => ?_) hp hk).trans (le_of_eq (by ring))
  · have t := norm_le_insert' (z r n) (v r)
    have := hzv r
    rw [hv] at t; linarith
  · exact diagonal_of_noisy L s0 sν
      (hb.2 s s0 (z l.1 n) (v l.1) (hv _) (hzv _) _ (mul_pos (pow_pos L.hν 3) (he _ _)) (Z l.1) (_*√s) 7)

/-- The product of a time up to n^{1/4-ε} and the correlation vanishes. -/
lemma rate_zero {m T : ℕ → ℝ} (hm : Micro.Subpower m) (m0 : ∀ n, 0 ≤ m n) (T0 : ∀ n, 0 < T n) {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/4-ε)) : Tendsto (fun n : ℕ => T n*(m n*(n:ℝ)^(-(1/4):ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (T0 n).le (mul_nonneg (m0 n) (by positivity))) ?_
    (hm ε hε)
  filter_upwards [hT, eventually_gt_atTop 0] with n h hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  calc T n*(m n*(n:ℝ)^(-(1/4):ℝ)) ≤ (n:ℝ)^(1/4-ε)*(m n*(n:ℝ)^(-(1/4):ℝ)) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (m0 n) (by positivity))
    _ = m n*((n:ℝ)^(1/4-ε)*(n:ℝ)^(-(1/4):ℝ)) := by ring
    _ = m n/(n:ℝ)^ε := by rw [← Real.rpow_add n0, div_eq_mul_inv (m n), ← Real.rpow_neg n0.le]; congr 2; ring

/-- **The hypothesis `corr`** in the form used by the replacement and mixture theorems. -/
theorem corr_input {d : ℝ} (hd : 1 < d) (he : ∀ r j, 0 < η r j) {z : Γ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ}
    (A : Apart z Z α g) {T a : ℕ → ℝ} (T0 : ∀ n, 0 < T n) {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/4-ε)) (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3) :
    ∃ μ : ℕ → ℝ, (∀ n, 0 ≤ μ n) ∧ Tendsto (fun n => T n*μ n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n), noisy d (a n) (fun r => z r n) Z n s (skew η Z) ≤ μ n := by
  obtain ⟨m, hm, m0, h⟩ := corr_bound hd he A
  refine ⟨fun n => m n*(n:ℝ)^(-(1/4):ℝ), fun n => mul_nonneg (m0 n) (by positivity), rate_zero hm m0 T0 hε hT, ?_⟩
  filter_upwards [h, hT, scale, eventually_gt_atTop 0] with n h t sc hn s hs
  rw [sc]
  exact h s hs.1.le (hs.2.le.trans (t.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))))

end SparseEdge.MicroLaw.Replace.Decor
