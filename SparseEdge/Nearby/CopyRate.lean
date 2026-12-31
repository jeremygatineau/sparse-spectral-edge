module

public import SparseEdge.Rate.Conditional
public import SparseEdge.Nearby.CopyLaw
public import SparseEdge.Nearby.CopyTypical

@[expose] public section


/-! # Conditional comparison for shared offsets and correlated copies

The labels are arbitrary. A label names its direction by o, and different labels
may use the same direction, with no separation required inside the direction.
For each direction V is a fixed Gram factor for the covariance at time b. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff NNReal
noncomputable section
namespace SparseEdge.Nearby.Shared.Copies
open Green Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Rate
open SingularValues hiding scale
open MicroLaw.Closing hiding rate

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ)

/-- **Several copies.** Both bounds are uniform in the covariance factors and times, including
singular initial covariances and the right derivative at b. The per-unit-time cost is
C n^(47ζ-1/4) t⁻⁵. Every positive semidefinite B admits such a V by the real Gram representation. -/
theorem copies_rate {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Λ → ℕ → ℂ} {δ : Λ → ℕ → ℝ}
    {O : ℝ} (ho : ∀ r n, |δ r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+δ r n/√n)
    {α g : ℝ} {Z : Γ → Noise} (A : Shared.Apart o z Z α g)
    (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ)
    (tame : Tame F L ρ) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ b S : ℝ, 0 ≤ b → b ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) →
      ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      ∀ B V : Γ → Matrix Λ Λ ℝ, (∀ r, B r = (V r)ᵀ * V r) → (∀ r i, B r i i = b) →
      let u := sharedMean o d (scale n) (fun l => z l n) Z n (initial o Z n V) b (fun r j => t*η r j) F
      let E := C/t^2*unitError n t ((n:ℝ)^ζ)
      (∀ s ∈ Set.Icc b S, ∃ W : (Fin n × Fin n → Bool) → ℝ,
        (∀ A, HasDerivWithinAt (fun t => u t A) (W A) (Set.Ici b) s) ∧
        avg (tilt d s n) (fun A => |W A - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
          ∑ k, across (u s) k A|) ≤ E) ∧
      avg (tilt d S n) (fun A => |filling (tilt d S n) (tilt d b n) A (u b) - u S A|) ≤ (S-b)*E := by
  have d0 : 0 < (d:ℝ) := by linarith
  have L0 := tame.nonneg
  obtain ⟨c, hc, hty⟩ := typical (J := J) o hd A.pos
  obtain ⟨D, sD, D0, corr⟩ := correlation_rate o hd he A
  obtain ⟨C, C0, wd⟩ := wide_marginal hd ho rad ζ0 ζ1
  obtain ⟨K,K0,params⟩ := comparison_scales hd he L0 hρ
    (mul_nonneg (Nat.cast_nonneg (Fintype.card Λ)) C0) ζ0 ζ1 hc sD D0
  refine ⟨K, K0, ?_⟩
  filter_upwards [hty, scaling, A.circle, corr, wd, params, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)]
    with n h sc zn cor wn param hdn b S hb hS S8 t t0 t1 B V hV diag
  have hn : 0 < n := by exact_mod_cast d0.trans hdn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have het r j : 0 < t*η r j := mul_pos tp (he r j)
  let a := ((n:ℝ)^(-(1/4):ℝ))^3
  have a0 : 0 < a := by unfold a; positivity
  have sca : a^2*(n*√n) = 1 := by unfold a; scale []
  obtain ⟨ε,ξ,ξ',π,hε,hξ,R0,υ0,wide,off,dg,dw,risk,total⟩ :=
    param h.1 _ (by positivity) le_rfl t t0 t1
  choose v hv hzv using zn
  dsimp only
  rw [sc]
  have time {s} (hs : s ∈ Set.Icc b S) : s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)) :=
    ⟨hb.trans hs.1, hs.2.trans S8⟩
  have typ (s) (hs : s ∈ Set.Icc b S) :
      sharedEv o d a (fun l => z l n) Z n (initial o Z n V) b s
        ((Low (fun r j => t*η r j) (ρ+3) \ Regular (fun r j => t*η r j)
          (auxWidth n t ((n:ℝ)^ζ)) ξ ξ' (auxCount n t ((n:ℝ)^ζ))).indicator fun _ => 1) ≤ π := by
    have m := ((low_open (n := Fin n) het (ρ+3)).sdiff
      (regular_closed het (ξ := ξ) (ξ' := ξ') (R := auxCount n t ((n:ℝ)^ζ)) υ0)).measurableSet
    rw [← mean_eq o Z hV diag hb hs.1 d0 a0 hn _ (measurable_const.indicator m)
      (K := 1) (by intro Q; simp only [Set.indicator]; split_ifs <;> norm_num)]
    refine (h.2 _ het _ _ a0 (time hs).1 _ v hv hzv Z _ 5 _ (ρ+3) _ _ _
      (C*unitError n t ((n:ℝ)^ζ)) υ0 dg dw (wn t t0 t1 s (time hs))).trans ?_
    rw [← mul_assoc]
    exact risk s (time hs)
  have correlation (s) (hs : s ∈ Set.Icc b S) :
      sharedEv o d a (fun l => z l n) Z n (initial o Z n V) b s (Shared.skew o (fun r j => t*η r j) Z) ≤
        (Fintype.card (Σ r, J r):ℝ)^2*(2*(D n^47/t^3*(n:ℝ)^(-(1/4):ℝ))) := by
    obtain ⟨m, _, bound⟩ := skew_control (n := n) o Z het
    rw [← mean_eq o Z hV diag hb hs.1 d0 a0 hn _ m bound]
    exact cor t t0 t1 s (time hs) _
  obtain ⟨gen, cond⟩ := shared_generator_total o d0 hdn a0 n1 sca hb hS S8 het tame hρ hε hξ R0 υ0 wide off
    (fun l => z l n) Z (initial o Z n V) typ correlation
  refine ⟨fun s hs => ?_, cond.trans (mul_le_mul_of_nonneg_left total (sub_nonneg.mpr hS))⟩
  obtain ⟨W,der,bd⟩ := gen s hs
  exact ⟨W,der,bd.trans ((le_add_of_nonneg_right (by positivity)).trans total)⟩

open scoped ComplexConjugate

/-- Both comparison estimates for a tuple of shifts and all initial covariance factors. -/
def CopyEstimate (d ζ : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ)
    (F : (Slot J → ℝ) → ℝ) (n : ℕ) (x : Λ → ℂ) : Prop :=
    ∀ b S : ℝ, 0 ≤ b → b ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) →
      ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      ∀ B V : Γ → Matrix Λ Λ ℝ, (∀ r, B r = (V r)ᵀ * V r) → (∀ r i, B r i i = b) →
      let u := sharedMean o d (scale n) x Z n (initial o Z n V) b (fun r j => t*η r j) F
      let E := 1/t^2*unitError n t ((n:ℝ)^ζ)
      (∀ s ∈ Set.Icc b S, ∃ W : (Fin n × Fin n → Bool) → ℝ,
        (∀ A, HasDerivWithinAt (fun t => u t A) (W A) (Set.Ici b) s) ∧
        avg (tilt d s n) (fun A => |W A - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
          ∑ k, across (u s) k A|) ≤ E) ∧
      avg (tilt d S n) (fun A => |filling (tilt d S n) (tilt d b n) A (u b) - u S A|) ≤ (S-b)*E

/-- One cutoff for all separated shift families, times and covariances. -/
theorem uniform_copies_rate {d : ℝ≥0} (hd : 1 < (d:ℝ)) (Z : Γ → Noise) (O : ℝ)
    (N : ℕ) {g : ℝ} (hg : 0 < g) (he : ∀ r j, 0 < η r j)
    {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ) (tame : Tame F L ρ)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Λ → ℕ → ℂ, (∀ m, (∀ r, |offset z r m| ≤ O) ∧
      (N ≤ m → (∀ r l, o r ≠ o l → g ≤ ‖z r m*z l m-1‖ ∧ g ≤ ‖conj (z r m)*z l m-1‖) ∧
        ∀ r l, o r = o l → Z (o r) = realNoise ∨ Z (o r) = complexNoise ∧ g ≤ ‖z r m*z l m-1‖)) →
    CopyEstimate o d ζ Z η F n (fun r => z r n) := by
  refine uniform_shifts (fun m x => (∀ r, |√m*(‖x r‖^2-1)| ≤ O) ∧
      (N ≤ m → (∀ r l, o r ≠ o l → g ≤ ‖x r*x l-1‖ ∧ g ≤ ‖conj (x r)*x l-1‖) ∧
      ∀ r l, o r = o l → Z (o r) = realNoise ∨ Z (o r) = complexNoise ∧ g ≤ ‖x r*x l-1‖))
      (CopyEstimate o d ζ Z η F) ?_
  intro z p
  have ho : ∀ r n, |offset z r n| ≤ O := fun r n => (p n).1 r
  have rad := radial_eq z
  have A : Shared.Apart o z Z (1/4) g := by
    refine ⟨by norm_num,hg,?_,(eventually_ge_atTop N).mono fun n hn => ((p n).2 hn).1,
      (eventually_ge_atTop N).mono fun n hn => ((p n).2 hn).2⟩
    filter_upwards [Signed.radial_near ho rad] with n h r
    exact ⟨_,Signed.unit_dir _,by simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using h r⟩
  obtain ⟨C,_,H⟩ := copies_rate o hd ho rad A he hρ tame (half_pos ζ0) (by linarith)
  filter_upwards [H,uniform_unitError ζ0 C,eventually_gt_atTop 0] with n h k hn b S hb hS hi t ht t1 B V hV diag
  have a := k t ((by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le ht)
  obtain ⟨gen,cond⟩ := h b S hb hS hi t ht t1 B V hV diag
  refine ⟨fun s hs => ?_,cond.trans (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hS))⟩
  obtain ⟨W,der,bd⟩ := gen s hs
  exact ⟨W,der,bd.trans a⟩

end SparseEdge.Nearby.Shared.Copies
