module

public import SparseEdge.Process.Shifts
public import SparseEdge.Process.Separated
public import SparseEdge.Rate.Main

@[expose] public section


/-! # The microscopic limit with a rate, for all sizes and widths

`sharp_micro_rate` has a sharper rate: for each e < 1/8 the error is at most C t⁻⁸ n^(-e) for all n ≥ 1. The
tests F_r and the ratios of the widths are fixed, and the common factor t of the widths ranges over (0,1]. For
t < n^(-1/64) and for the finitely many small n this bound is trivial, since both means are bounded. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Resolvent Drift Replace
open SingularValues hiding scale
open Closing hiding rate
open Replace.Decor hiding mass

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- Both means are bounded, uniformly in the size, the shifts and the widths. -/
lemma means_bounded {d : ℝ} (hd : 1 < d) (Z : Γ → Noise) (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) (τ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n (z : Γ → ℂ) (o : Γ → ℝ) t, 0 < t →
      ‖edgeMean d η F τ t n z-limitMean d Z η F τ t o‖ ≤ M := by
  obtain ⟨B, B1, hB⟩ := common_bound he hF hs
  obtain ⟨L, L0, hL⟩ := product_regular he hF hs Z (div_nonneg (by linarith) (by linarith) : 0 ≤ d/(d-1))
  refine ⟨B^Fintype.card Γ+L, by positivity, fun n z o t ht => (norm_sub_le _ _).trans (add_le_add ?_ ?_)⟩
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun w => ?_)).trans_eq (by simp : B^Fintype.card Γ*_ = _)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hB r _).trans_eq (by simp)
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun p => ?_)).trans_eq (by simp : L*_ = _)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact hL ht o _

/-- A bound C t⁻⁸ n^(-e) for large n and t ≥ n^(-1/64) extends to all n ≥ 1 and t ≤ 1 for bounded quantities. -/
lemma extend_rate {f : ℕ → ℝ → ℝ} {C M e : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (bd : ∀ n t, 0 < t → f n t ≤ M) (he : e ≤ 1/8)
    (h : ∀ᶠ n : ℕ in atTop, ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 → f n t ≤ C/t^8*(n:ℝ)^(-e)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, 0 < n → ∀ t, 0 < t → t ≤ 1 → f n t ≤ C'/t^8*(n:ℝ)^(-e) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let R := max 1 ((N:ℝ)^(1/8:ℝ))
  have R1 : 1 ≤ R := le_max_left _ _
  refine ⟨C+M*R, by positivity, fun n hn t t0 t1 => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have p : 0 < t^8 := by positivity
  have p1 : t^8 ≤ 1 := pow_le_one₀ t0.le t1
  have x : (n:ℝ)^e ≤ (n:ℝ)^(1/8:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 he
  have triv (q : t^8*(n:ℝ)^(1/8:ℝ) ≤ R) : f n t ≤ (C+M*R)/t^8*(n:ℝ)^(-e) := by
    have q : t^8*(n:ℝ)^e ≤ R := le_trans (by gcongr) q
    calc _ ≤ M := bd n t t0
      _ = M*(t^8*(n:ℝ)^e)/t^8*(n:ℝ)^(-e) := by rw [Real.rpow_neg n0.le]; field_simp
      _ ≤ M*R/t^8*(n:ℝ)^(-e) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC
  rcases lt_or_ge n N with small | large
  · refine triv ((mul_le_of_le_one_left (by positivity) p1).trans (le_trans ?_ (le_max_right _ _)))
    exact Real.rpow_le_rpow n0.le (by exact_mod_cast small.le) (by norm_num)
  rcases le_or_gt ((n:ℝ)^(-(1/64):ℝ)) t with ok | no
  · exact (hN n large t ok t1).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · refine triv (le_trans ?_ R1)
    calc _ ≤ ((n:ℝ)^(-(1/64):ℝ))^8*(n:ℝ)^(1/8:ℝ) := by gcongr
      _ = 1 := by scale []

/-- It suffices to separate the directions and their conjugates eventually. -/
theorem sharp_apart {d : ℝ≥0} (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) {O : ℝ} (ho : ∀ r n, |offset z r n| ≤ O)
    (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (τ : ℝ)
    {Z : Γ → Noise} (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ n, (z r n).im = 0)
    {α g : ℝ} (A : Apart z Z α g) {e : ℝ} (e8 : e < 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ t, 0 < t → t ≤ 1 →
      ‖edgeMean d η F τ t n (fun r => z r n)-limitMean d Z η F τ t (fun r => offset z r n)‖ ≤ C/t^8*(n:ℝ)^(-e) := by
  have rad := radial_eq z
  let ζ := min (1/1000) ((1/8-e)/65)
  have ζ0 : 0 < ζ := lt_min (by norm_num) (by linarith)
  have ζe : 65*ζ-1/8 ≤ -e := by linarith [min_le_right (1/1000) ((1/8-e)/65)]
  obtain ⟨C, C0, h⟩ := eventual_rate hd ho rad he hF hs τ ζ0 (min_le_left _ _)
    kind A
  obtain ⟨M, M0, bd⟩ := means_bounded hd Z he hF hs τ
  refine extend_rate C0 M0 (fun n t ht => bd n _ _ t ht) e8.le ?_
  filter_upwards [h, eventually_gt_atTop 0] with n h hn t t0 t1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have tp : 0 < t := (Real.rpow_pos_of_pos (by linarith) _).trans_le t0
  exact (h t t0 t1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 ζe) (by positivity))

/-- A single constant for all sequences of shifts with the specified bound on actual offsets,
separation and first index of separation. The angles need not have limits. -/
theorem uniform_micro_rate {d : ℝ≥0} (hd : 1 < (d:ℝ)) (Z : Γ → Noise)
    (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r))
    (τ O : ℝ) (N : ℕ) {g e : ℝ} (g0 : 0 < g) (e8 : e < 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Γ → ℕ → ℂ,
      (∀ r n, |offset z r n| ≤ O) →
      (∀ n ≥ N, ∀ r l, r ≠ l → g ≤ ‖z r n*z l n-1‖ ∧ g ≤ ‖conj (z r n)*z l n-1‖) →
      (∀ r, Z r = realNoise ∧ (∀ n, (z r n).im = 0) ∨ Z r = complexNoise ∧ (∀ n ≥ N, g ≤ ‖z r n^2-1‖)) →
      ∀ n : ℕ, 0 < n → ∀ t, 0 < t → t ≤ 1 →
        ‖edgeMean d η F τ t n (fun r => z r n)-limitMean d Z η F τ t (fun r => offset z r n)‖ ≤ C/t^8*(n:ℝ)^(-e) := by
  classical
  let Good (z : Γ → ℕ → ℂ) := (∀ r n, |offset z r n| ≤ O) ∧
    (∀ n ≥ N, ∀ r l, r ≠ l → g ≤ ‖z r n*z l n-1‖ ∧ g ≤ ‖conj (z r n)*z l n-1‖) ∧
    ∀ r, Z r = realNoise ∧ (∀ n, (z r n).im = 0) ∨ Z r = complexNoise ∧ (∀ n ≥ N, g ≤ ‖z r n^2-1‖)
  let err (z : Γ → ℕ → ℂ) n t :=
    ‖edgeMean d η F τ t n (fun r => z r n)-limitMean d Z η F τ t (fun r => offset z r n)‖
  by_cases any : ∃ z, Good z
  swap
  · exact ⟨0, le_rfl, fun z a b c => (any ⟨z,a,b,c⟩).elim⟩
  let ok (n : ℕ) (z : Γ → ℕ → ℂ) := ∀ t, 0 < t → t ≤ 1 → err z n t ≤ 1/t^8*(n:ℝ)^(-e)
  have select (n : ℕ) : ∃ z, Good z ∧ (ok n z → ∀ y, Good y → ok n y) := by
    by_cases u : ∀ y, Good y → ok n y
    · exact any.imp fun z hz => ⟨hz,fun _ => u⟩
    push Not at u
    obtain ⟨y,h,k⟩ := u
    exact ⟨y,h,fun hy => (k hy).elim⟩
  choose pick hp force using select
  let z r n := pick n r n
  have ho : ∀ r n, |offset z r n| ≤ O := fun r n => (hp n).1 r n
  have rad := radial_eq z
  have near : ∀ᶠ n : ℕ in atTop, ∀ r, |‖z r n‖-1| ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    simpa only [Signed.radial_distance, Real.rpow_neg (Nat.cast_nonneg _), one_div] using Signed.radial_near ho rad
  have kind (r) : Z r = realNoise ∧ (∀ n, (z r n).im = 0) ∨
      Z r = complexNoise ∧ (∀ n ≥ N, g ≤ ‖z r n^2-1‖) := by
    have ne : realNoise ≠ complexNoise := by
      intro h
      have := congrArg Noise.c h
      exact absurd this (by decide : realNoise.c ≠ complexNoise.c)
    rcases (hp 0).2.2 r with h | h
    · exact .inl ⟨h.1, fun n => ((hp n).2.2 r).elim (fun j => j.2 n)
        (fun j => (ne (h.1.symm.trans j.1)).elim)⟩
    · exact .inr ⟨h.1, fun n hn => ((hp n).2.2 r).elim (fun j => (ne (j.1.symm.trans h.1)).elim)
        (fun j => j.2 n hn)⟩
  have A : Apart z Z (1/4) g := by
    refine ⟨by norm_num, g0, near.mono (fun n h r => ?_),
      (eventually_ge_atTop N).mono (fun n hn => (hp n).2.1 n hn), fun r =>
        (kind r).imp And.left (fun h => ⟨h.1, (eventually_ge_atTop N).mono h.2⟩)⟩
    obtain ⟨u,hu,eq⟩ := circle_distance (z r n)
    exact ⟨u,hu,eq.trans_le (h r)⟩
  obtain ⟨e',e1,e2⟩ := exists_between e8
  obtain ⟨C,C0,h⟩ := sharp_apart hd z ho he hF hs τ (fun r => (kind r).symm.imp_left And.left) A e2
  obtain ⟨M, M0, bd⟩ := means_bounded hd Z he hF hs τ
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (sub_pos.2 e1)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C)
  let R := max 1 ((m:ℝ)^(1/8:ℝ))
  have r1 : 1 ≤ R := le_max_left _ _
  refine ⟨1+M*R, by positivity, fun y hy gy ky n hn t tp t1 => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  rcases le_or_gt m n with large | small
  · have u : ok n (pick n) := by
      intro x hx hx1
      have cn : C ≤ (n:ℝ)^(e'-e) := hm n large
      refine (h n hn x hx hx1).trans ?_
      calc _ ≤ (n:ℝ)^(e'-e)/x^8*(n:ℝ)^(-e') := by gcongr
        _ = _ := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add n0, show e'-e + -e' = -e by ring]
          ring
    exact (force n u y ⟨hy,gy,ky⟩ t tp t1).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · have p : t^8*(n:ℝ)^e ≤ R := calc
      _ ≤ 1*(m:ℝ)^(1/8:ℝ) := mul_le_mul (pow_le_one₀ tp.le t1)
        ((Real.rpow_le_rpow_of_exponent_le n1 e8.le).trans (Real.rpow_le_rpow n0.le
          (by exact_mod_cast small.le) (by norm_num))) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _
    refine (bd n _ _ t tp).trans ?_
    calc M = M*(t^8*(n:ℝ)^e)/t^8*(n:ℝ)^(-e) := by rw [Real.rpow_neg n0.le]; field_simp
      _ ≤ M*R/t^8*(n:ℝ)^(-e) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

section
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
  (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r))) (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0) {O : ℝ} (ho : ∀ r n, |offset z r n| ≤ O)
  (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (τ : ℝ)
include hd hv converges distinct real ho he hF hs

/-- **The microscopic limit with a rate**, for each exponent below 1/8. The shifts z_r converge to points of the unit circle,
pairwise neither equal nor conjugate, and are real if the limit is real. The offsets √n(|z_r|²-1) are bounded. -/
theorem sharp_micro_rate {e : ℝ} (e8 : e < 1/8) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ t, 0 < t → t ≤ 1 →
      ‖edgeMean d η F τ t n (fun r => z r n)-
        limitMean d (fun r => symmetry (v r)) η F τ t (fun r => offset z r n)‖ ≤ C/t^8*(n:ℝ)^(-e) := by
  have rad := radial_eq z
  have near : ∀ᶠ n : ℕ in atTop, ∀ r, |‖z r n‖-1| ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    simpa only [Signed.radial_distance, Real.rpow_neg (Nat.cast_nonneg _), one_div] using Signed.radial_near ho rad
  have kind r : symmetry (v r) = realNoise ∧ (v r).im = 0 ∨ symmetry (v r) = complexNoise ∧ v r ≠ conj (v r) := by
    unfold symmetry; split_ifs with h
    exacts [.inl ⟨rfl, h⟩, .inr ⟨rfl, fun e => h (Complex.conj_eq_iff_im.1 e.symm)⟩]
  obtain ⟨g, A⟩ := apart_of_limits (Z := fun r => symmetry (v r)) (by norm_num : (0:ℝ) < 1/4) hv converges near
    distinct fun r => (kind r).imp_left And.left
  exact sharp_apart hd z ho he hF hs τ
    (fun r => (kind r).symm.imp And.left fun h => ⟨h.1,real r h.2⟩) A e8

/-- Compatibility with the weaker power. -/
theorem micro_rate {e : ℝ} (e8 : e < 1/8) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ t, 0 < t → t ≤ 1 →
      ‖edgeMean d η F τ t n (fun r => z r n)-
        limitMean d (fun r => symmetry (v r)) η F τ t (fun r => offset z r n)‖ ≤ C/t^50*(n:ℝ)^(-e) := by
  obtain ⟨C, C0, h⟩ := sharp_micro_rate hd z v hv converges distinct real ho he hF hs τ e8
  refine ⟨C, C0, fun n hn t ht t1 => (h n hn t ht t1).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left C0 (by positivity) (pow_le_pow_of_le_one ht.le t1 (by norm_num))) (by positivity)

end

end SparseEdge.MicroLaw.Rate
