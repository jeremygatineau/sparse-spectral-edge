module

public import SparseEdge.Nearby.NoiseLaw
public import SparseEdge.Nearby.NoisePair
public import SparseEdge.Rows.Correlation

@[expose] public section


/-! # The lower rows at shifts which share their noise are nearly orthogonal

`corr_bound` is one of the two inputs of the replacement: the mean of `skew` is of order n^(-1/4) up to a subpower factor.
Each term of `skew` is a product of the lower rows at two slots (`term_mix`), and `Nearby/NoisePair` bounds these. The
adjoint products for one shared noise would not be small near one direction. They match exactly and do not occur. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}


/-- Weighted second moments control the weighted correlation. -/
theorem corr_of_square {d a s : ℝ} {z : Λ → ℂ} {Z : Γ → Noise} (hd : 0 < d) (ha : 0 < a) (hn : 0 < n)
    (he : ∀ l j, 0 < η l j) {x : ℝ} (hx : 0 < x)
    (h : ∀ i j : Σ l, J l, shared o d a z Z n s (fun Q => term o η Z i j Q^2) ≤ x^2) :
    shared o d a z Z n s (skew o η Z) ≤ (Fintype.card (Σ l, J l))^2*x := by
  simp only [shared_ev o hd ha z Z hn] at h ⊢
  set e := basis o (Fin n) Z
  set u := dir (n := Fin n) Λ (1/(√d*a)) (1/(√d*a)*(a/√n))
  have f1 i j : Fine e u (baseQ d a z n) (tilt d s n) s (term o η Z i j) := term_fine he Z i j
  have f2 i j : Fine e u (baseQ d a z n) (tilt d s n) s fun Q => term o η Z i j Q^2 := by
    obtain ⟨B, hB⟩ := term_bound (n := Fin n) o he Z i j
    exact .of_cont ((term_cont o he Z i j).pow 2) (B := B^2) fun Q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB Q) 2
  have one i j : ev e u (baseQ d a z n) (tilt d s n) s (term o η Z i j) ≤ x := by
    refine (ev_le (tilt d s n).2.1 (tilt d s n).2.2 (f1 i j)
      ((Fine.const (x/2)).add ((f2 i j).mul (1/(2*x)))) fun Q => ?_).trans ?_
    · have : x/2+1/(2*x)*term o η Z i j Q^2-term o η Z i j Q = (term o η Z i j Q-x)^2/(2*x) := by field_simp; ring
      linarith [show 0 ≤ (term o η Z i j Q-x)^2/(2*x) by positivity]
    · rw [ev_add (Fine.const _) ((f2 i j).mul _), ev_const, ev_mul]
      have := mul_le_mul_of_nonneg_left (h i j) (show 0 ≤ 1/(2*x) by positivity)
      have : 1/(2*x)*x^2 = x/2 := by field_simp
      linarith
  change ev e u _ _ _ (fun Q => ∑ i, ∑ j, term o η Z i j Q) ≤ _
  rw [ev_fsum _ fun i => Fine.sum _ fun j => f1 i j]
  refine (sum_le_sum fun i _ => (ev_fsum _ fun j => f1 i j).le.trans (sum_le_sum fun j _ => one i j)).trans_eq ?_
  simp; ring

/-- A term of `skew` in the products of two slots. -/
lemma term_mix {d s ν : ℝ} (hd : 0 < d) (hν : 0 < ν) (nν : (n:ℝ) = 1/ν^4) (he : ∀ l j, 0 < η l j)
    (z : Λ → ℂ) (Z : Γ → Noise) (l m : Σ l, J l) (ω : Fin n → Entry (Fin n) (Tones Z n)) :
    let a := slotAt Z d s ν n (o l.1) (z l.1) (η l.1 l.2)
    let b := slotAt Z d s ν n (o m.1) (z m.1) (η m.1 m.2)
    term o η Z l m (spread o (ν^3) z (draw d (ν^3) (fun _ => 0) Z n s (toJoint Z ω).1 (toJoint Z ω).2)) =
      if o l.1 = o m.1 then ‖1-twist (Z (o l.1))‖*a.mix b ω else a.conj.mix b ω+a.mix b ω := by
  intro a b
  set Q := spread o (ν^3) z (draw d (ν^3) (fun _ => 0) Z n s (toJoint Z ω).1 (toJoint Z ω).2) with hQ
  have e (l : Σ l, J l) : Q.1 l.1 = (slotAt Z d s ν n (o l.1) (z l.1) (η l.1 l.2)).P ω := by
    rw [hQ, spread_draw]; exact draw_model Z _ hd hν nν (o l.1) ω
  have h₁ := he l.1 l.2
  have h₂ := he m.1 m.2
  have mx : ∀ c : Slot (Fin n) (Entry (Fin n) (Tones Z n)), c.κ = η l.1 l.2 → c.mix b ω =
      ((1+reg (η l.1 l.2) (c.P ω)+reg (η m.1 m.2) (b.P ω))^6)⁻¹*‖SS (η l.1 l.2) (η m.1 m.2) (c.P ω) (b.P ω)‖ :=
    fun c hc => by
      have := reg_nonneg h₁ (c.P ω); have := reg_nonneg h₂ (b.P ω)
      rw [Slot.mix, Slot.pairRoot, Slot.cross, Slot.count, Slot.count, hc, show b.κ = η m.1 m.2 from rfl, inv_pow,
        show 12 = 2*6 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mx a rfl, mx a.conj rfl, a.conj_P ω, reg_conj, SS_conj h₁]
  unfold term cross SS
  rw [e l, e m]
  split_ifs <;> ring

/-- An average over the rows bounds the expectation under `shared`. -/
lemma shared_le {d a s X : ℝ} (z : Λ → ℂ) (Z : Γ → Noise) {φ : Space Λ (Fin n) → ℝ} (cφ : Continuous φ)
    (φ0 : ∀ Q, 0 ≤ φ Q) (h : Avg (jointRows d s Z n) (fun ω => φ (spread o a z (draw d a (fun _ => 0) Z n s
      (toJoint Z ω).1 (toJoint Z ω).2))) X) : shared o d a z Z n s φ ≤ X :=
  noisy_le (φ := fun Q => φ (spread o a z Q)) Z _ (cφ.comp (spread_continuous o a z)) (fun _ => φ0 _) h

/-- **The weighted correlation at one n.** -/
theorem corr_finite {d g c D ν s : ℝ} (L : Large d g c D ν n) (hn : 0 < n) (he : ∀ l j, 0 < η l j)
    (W : ∀ l : Σ l, J l, η l.1 l.2 ≤ D ∧ 1 ≤ D*η l.1 l.2) (s0 : 0 ≤ s) (sν : s*ν ≤ 1) {z : Λ → ℂ} {Z : Γ → Noise}
    (hz : ∀ l, ‖z l‖ ≤ (1+√d)/2)
    (diag : ∀ l : Σ l, J l, Diagonal Z (fun _ => z l.1) d s c D ν (η l.1 l.2) n (o l.1))
    (hp : ∀ l m, o l ≠ o m → g ≤ ‖z l*z m-1‖ ∧ g ≤ ‖conj (z l)*z m-1‖)
    (hk : ∀ l m, o l = o m → Z (o l) = realNoise ∨ Z (o l) = complexNoise ∧ g ≤ ‖z l*z m-1‖) :
    shared o d (ν^3) z Z n s (skew o η Z) ≤ (Fintype.card (Σ l, J l))^2*(2*(D^47*ν)) := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have D0 : 0 < D := by linarith
  have ok := fun l : Σ l, J l => slot_ok (z := fun _ => z l.1) (r := o l.1) L (W l).1 (W l).2 s0 sν (hz l.1) (diag l)
  refine corr_of_square o (by linarith) (pow_pos hν 3) hn he (by positivity) fun l m => ?_
  refine shared_le o z Z ((term_cont o he Z l m).pow 2) (fun _ => sq_nonneg _) ?_
  simp only [term_mix o (show 0 < d by linarith) hν L.nν he]
  have tr := pair_plain L s0 sν (ok l) (ok m) (W l).1 (W m).1
  by_cases e : o l.1 = o m.1
  · simp only [ite_eq_left e]
    rcases hk _ _ e with k | ⟨k, h⟩
    · simp only [k, twist_real, sub_self, norm_zero, zero_mul]
      exact (avg_of (integrable_const (0:ℝ)) (by simp; positivity)).mono (fun _ => by simp) le_rfl
    · simp only [k, twist_complex, sub_zero, norm_one, one_mul]
      exact (tr (fun _ => by rw [k, twist_complex]) h).mono (fun _ => le_rfl)
        (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) one_le_two) 2)
  · simp only [ite_eq_right e]
    refine (((pair_star L s0 sν (ok l) (ok m) (W l).1 (W m).1 e (hp _ _ e).2).const_mul zero_le_two).add
      ((tr (fun h => absurd h e) (hp _ _ e).1).const_mul zero_le_two)).mono (fun ω => ?_) (le_of_eq (by ring))
    exact add_sq_le.trans_eq (by ring)

/-- The shifts stay near the unit circle. For shifts with different noises both z_l z_m and conj z_l z_m stay away from 1.
For shifts with the same circular noise only z_l z_m has to, and for the same real noise there is no condition. -/
structure Apart (z : Λ → ℕ → ℂ) (Z : Γ → Noise) (α g : ℝ) : Prop where
  pos : 0 < α
  gap : 0 < g
  circle : ∀ᶠ n : ℕ in atTop, ∀ l, ∃ v : ℂ, ‖v‖ = 1 ∧ ‖z l n-v‖ ≤ 1/(n:ℝ)^α
  pair : ∀ᶠ n in atTop, ∀ l m, o l ≠ o m → g ≤ ‖z l n*z m n-1‖ ∧ g ≤ ‖conj (z l n)*z m n-1‖
  kind : ∀ᶠ n in atTop, ∀ l m, o l = o m → Z (o l) = realNoise ∨ Z (o l) = complexNoise ∧ g ≤ ‖z l n*z m n-1‖

/-- **The weighted correlation is of order n^{-1/4}** up to a subpower factor, uniformly for times up to n^{1/4}. -/
theorem corr_bound {d : ℝ} (hd : 1 < d) (he : ∀ l j, 0 < η l j) {z : Λ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ}
    (A : Apart o z Z α g) : ∃ m : ℕ → ℝ, Micro.Subpower m ∧ (∀ n, 0 ≤ m n) ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
    s ≤ (n:ℝ)^(1/4:ℝ) →
      shared o d (((n:ℝ)^(-(1/4):ℝ))^3) (fun l => z l n) Z n s (skew o η Z) ≤ m n*(n:ℝ)^(-(1/4):ℝ) := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨c, hc, hb⟩ := noisy_diagonals hd A.pos
  obtain ⟨D, sD, D1, hD⟩ := exists_large hd A.gap hc (hb.mono fun n h => h.1)
    (H := fun l : Σ l, J l => η l.1 l.2) fun l => he l.1 l.2
  refine ⟨fun n => ((Fintype.card (Σ l, J l):ℝ)^2*2)*D n^47, (Micro.sp_const _).mul (sD.pow 47),
    fun n => by have := D1 n; positivity, ?_⟩
  filter_upwards [hb, hD, (Micro.sp_const 1 α A.pos).eventually_le_const (half_pos sd), A.circle, A.pair, A.kind,
    eventually_gt_atTop 0] with n hb ⟨L, W⟩ near hz hp hk hn s s0 sT
  have sν : s*(n:ℝ)^(-(1/4):ℝ) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)]; exact sT
  choose v hv hzv using hz
  refine (corr_finite o L hn he W s0 sν (fun l => ?_) (fun l => ?_) hp hk).trans (le_of_eq (by ring))
  · have t := norm_le_insert' (z l n) (v l)
    have := hzv l
    rw [hv] at t; linarith
  · exact diagonal_of_noisy (z := fun _ => z l.1 n) (r := o l.1) L s0 sν
      (hb.2 s s0 (z l.1 n) (v l.1) (hv _) (hzv _) _ (mul_pos (pow_pos L.hν 3) (he _ _)) (Z (o l.1)) (_*√s) 7)

end SparseEdge.Nearby.Shared
