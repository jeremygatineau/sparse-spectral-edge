module

public import SparseEdge.Limit.Flow
public import SparseEdge.Pencil.Ends
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # A pencil at a later time

Let 1 ≤ T ≤ T'. The counts of the pencil Δ_q + √T N have nearly the same joint law as those of the larger pencil
(T'/T)Δ_q ⊕ (T'/b)·1 at the time T', if the additional block has many indices M and M b² is close to T' - T
(`time_change`). So the time of a pencil can be increased, if one adds a fine block, the same for all q. The error is C/T
plus a number that tends to zero as M → ∞. The constant C does not depend on T, T' or on the matrices.

The proof follows the path u ↦ (u/T)Δ_q ⊕ (u/b(u))·1 with M b(u)² = u - T + η, for T ≤ u ≤ T', where `time_flow`
bounds the derivative by C (1/u² + (1+u)²/M). At u = T the block disappears as η → 0. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

/-- The pencil at the time u with the additional block, whose Gram trace is g. -/
def later (Δ : ι → Matrix n n ℂ) (T : ℝ) (M : ℕ) (g u : ℝ) (q : ι) : Matrix (Fin M ⊕ n) (Fin M ⊕ n) ℂ :=
  fromBlocks (third ι M u √(g/M) q) 0 0 (((u/T : ℝ):ℂ) • Δ q)

lemma later_closed {t : ℝ} {σ : ι → ι} {Δ : ι → Matrix n n ℂ} (h : Closed t σ Δ) (T : ℝ) (M : ℕ) (g u : ℝ) :
    Closed t σ (later Δ T M g u) := fun ht q => by
  have a := third_closed (ι := ι) t σ M u √(g/M) ht q
  simp only [later, fromBlocks_map, h ht q, ← a]
  congr 1
  all_goals (ext i j; simp)

variable {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ}

/-- The derivative along the path. -/
lemma later_flow (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ),
      Closed t₀ σ Δ → ∀ (T : ℝ) (M : ℕ) (η u : ℝ), 1 ≤ T → 0 < M → 0 < η → T ≤ u →
      ∃ d, HasDerivAt (fun u => pencilMean N κ F u (later Δ T M (u-T+η) u)) d u ∧ |d| ≤ C*(1/u^2+(1+u)^2/M) := by
  obtain ⟨C, C0, hC⟩ := time_flow h hκ hF hs
  refine ⟨C, C0, fun n _ _ Δ hΔ T M η u T1 hM hη hu => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have T0 : 0 < T := by linarith
  have u0 : 0 < u := by linarith
  let ρ := u-T+η
  have ρ0 : 0 < ρ := by simp only [ρ]; linarith
  have b0 : 0 < √(ρ/M) := Real.sqrt_pos.2 (by positivity)
  let S : Finset (Fin M ⊕ n) := univ.map Function.Embedding.inl
  have hS : S.card = M := by simp [S]
  let D : Box ι t₀ σ := {
    n := Fin M ⊕ n
    Δ := later Δ T M ρ u
    S := S
    b := true
    T := u
    a := u/√(ρ/M)
    closed := later_closed hΔ T M ρ u
    flat := fun q i j hij => by
      rcases i with i | i <;> rcases j with j | j <;> simp [S, later, third, Matrix.one_apply] at hij ⊢
    T0 := u0.le
    a0 := by positivity }
  let a (u : ℝ) : ℝ := u/√((u-T+η)/M)
  let a' : ℝ := a u*(1/u-1/(2*ρ))
  have sq : √(ρ/M)^2 = ρ/M := Real.sq_sqrt (by positivity)
  have da : HasDerivAt a a' u := by
    have w : HasDerivAt (fun u : ℝ => (u-T+η)/M) (1/M) u := (((hasDerivAt_id u).sub_const T).add_const η).div_const _
    refine ((hasDerivAt_id u).div (w.sqrt (by change ρ/M ≠ 0; positivity)) b0.ne').congr_deriv ?_
    change (1*√(ρ/M)-u*(1/M/(2*√(ρ/M))))/√(ρ/M)^2 = u/√(ρ/M)*(1/u-1/(2*ρ))
    rw [sq]
    field_simp
    rw [sq]
    field_simp
  let V (q : ι) : Matrix (Fin M ⊕ n) (Fin M ⊕ n) ℂ := fromBlocks ((a':ℂ) • 1) 0 0 (((1/T : ℝ):ℂ) • Δ q)
  have dP (q : ι) : HasDerivAt (fun u => later Δ T M (u-T+η) u q) (V q) u := by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact da.ofReal_comp.smul_const ((1 : Matrix (Fin M) (Fin M) ℂ) i j)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact ((hasDerivAt_id u).div_const T).ofReal_comp.smul_const (Δ q i j)
  have hV (q : ι) : herm (V q) = ((1/(2*D.T) : ℝ):ℂ) • ((1+D.L)*herm (D.Δ q)) := by
    have τ : D.a^2/(D.T*D.S.card) = u/ρ := by
      change (u/√(ρ/M))^2/(u*S.card) = _
      rw [hS, div_pow, sq]; field_simp
    have flat (b : Bool) : corner D.S b*herm (D.Δ q) = (D.a:ℂ) • cross D.S b := corner_herm D.flat q
    rw [Box.L, τ, Lam, add_mul, sub_mul, one_mul, Matrix.smul_mul, add_mul, flat, flat]
    have h₁ : (a' : ℂ) = ((1/(2*u) : ℝ):ℂ)*(2*D.a-(u/ρ : ℝ)*D.a) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      change D.a*(1/u-1/(2*ρ)) = _
      field_simp
    have h₂ : ((1/T : ℝ):ℂ) = ((1/(2*u) : ℝ):ℂ)*(2*(u/T : ℝ)) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; field_simp
    have cr (b : Bool) (i j : D.n ⊕ D.n) : cross D.S b i j
        = (if i.isRight = b ∧ base i ∈ D.S then 1 else 0)*herm (1 : Matrix D.n D.n ℂ) i j := by
      rw [cross, corner, diagonal_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, cr, smul_eq_mul]
    have mem (x : Fin M) : (Sum.inl x : Fin M ⊕ n) ∈ D.S := by simp [D, S]
    have mem' (x : n) : (Sum.inr x : Fin M ⊕ n) ∉ D.S := by simp [D, S]
    have e₁ (x y : Fin M) : D.Δ q (.inl x) (.inl y) = D.a*(1 : Matrix (Fin M) (Fin M) ℂ) x y := rfl
    have e₂ (x y : n) : D.Δ q (.inr x) (.inr y) = ((u/T : ℝ):ℂ)*Δ q x y := rfl
    have e₃ (x : Fin M) (y : n) : D.Δ q (.inl x) (.inr y) = 0 := rfl
    have e₄ (x : Fin M) (y : n) : D.Δ q (.inr y) (.inl x) = 0 := rfl
    have v₁ (x y : Fin M) : V q (.inl x) (.inl y) = a'*(1 : Matrix (Fin M) (Fin M) ℂ) x y := rfl
    have v₂ (x y : n) : V q (.inr x) (.inr y) = ((1/T : ℝ):ℂ)*Δ q x y := rfl
    have v₃ (x : Fin M) (y : n) : V q (.inl x) (.inr y) = 0 := rfl
    have v₄ (x : Fin M) (y : n) : V q (.inr y) (.inl x) = 0 := rfl
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp only [herm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        conjTranspose_apply, Matrix.zero_apply, base, Sum.elim_inl, Sum.elim_inr, id, mem, mem', e₁, e₂, e₃, e₄,
        v₁, v₂, v₃, v₄, h₁, h₂]
    all_goals simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_sub, map_mul, Sum.isRight_inl,
      Sum.isRight_inr, and_true, and_false, ite_false, ite_true, Bool.true_eq_false, Bool.false_eq_true, reduceCtorEq,
      Sum.inl.injEq, Matrix.one_apply, zero_mul, mul_zero, sub_zero, add_zero, zero_add, star_zero,
      Complex.conj_ofNat]
    all_goals change _ = ((1/(2*u) : ℝ):ℂ)*_
    all_goals ring
  obtain ⟨d, hd, b⟩ := hC D (by change 1 ≤ u; linarith) (by change 0 < S.card; omega)
    (fun u => later Δ T M (u-T+η) u) V id u rfl rfl (hasDerivAt_id u) dP hV
  refine ⟨d, hd, b.trans_eq ?_⟩
  simp [D, hS]

/-- **A pencil at a later time.** -/
theorem time_change_all (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ),
      Closed t₀ σ Δ → ∀ T T' ε : ℝ, 1 ≤ T → T ≤ T' → 0 < ε → ∀ᶠ M : ℕ in atTop, 0 < M ∧ ∀ᶠ η : ℝ in 𝓝[>] 0, |pencilMean N κ F T' (later Δ T M (T'-T+η) T')-pencilMean N κ F T Δ| ≤ C/T+ε := by
  obtain ⟨C, C0, hC⟩ := later_flow h hκ hF hs
  refine ⟨C, C0, fun n _ _ Δ hΔ T T' ε T1 hT ε0 => ?_⟩
  have T0 : 0 < T := by linarith
  let K := C*((1+T')^2*(T'-T))
  have K0 : 0 ≤ K := by have : 0 ≤ T'-T := by linarith
                        positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*K/ε+1))] with M M2
  change 2*K/ε+1 ≤ (M:ℝ) at M2
  have M0 : (0:ℝ) < M := by have : 0 ≤ 2*K/ε := by positivity
                            linarith
  have hM0 : 0 < M := by exact_mod_cast M0
  have small : K/M ≤ ε/2 := by
    rw [div_le_iff₀ M0]
    have : 2*K/ε ≤ M := by linarith
    rw [div_le_iff₀ ε0] at this; linarith
  -- the beginning of the path
  have start : Tendsto (fun η : ℝ => pencilMean N κ F T (later Δ T M (T-T+η) T)) (𝓝[>] 0) (𝓝 (pencilMean N κ F T Δ)) := by
    refine mean_fill hκ hF.continuous hs T (U := fun η _ => ((√((T-T+η)/M)/T : ℝ):ℂ) • 1) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) q
      have : 0 < √((T-T+η)/M) := Real.sqrt_pos.2 (by rw [sub_self, zero_add]; positivity)
      rw [third, smul_mul_smul_comm, ← Complex.ofReal_mul, mul_one, div_mul_div_cancel₀ this.ne', div_self T0.ne']
      simp
    · intro q
      have l : Tendsto (fun η : ℝ => ((√((T-T+η)/M)/T : ℝ):ℂ)) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      simpa using l.smul_const (1 : Matrix (Fin M) (Fin M) ℂ)
    · intro q
      simp [div_self T0.ne']
  refine ⟨hM0, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 start (ε/2) (half_pos ε0), self_mem_nhdsWithin] with η hη η0
  change 0 < η at η0
  rw [Real.dist_eq] at hη
  let f (u : ℝ) := pencilMean N κ F u (later Δ T M (u-T+η) u)
  have path : |f T'-f T| ≤ C*(1/T-1/T')+K/M := by
    have step (u) (hu : u ∈ Set.Icc T T') := hC n Δ hΔ T M η u T1 hM0 η0 hu.1
    choose! d hd bd using step
    have c : ContinuousOn (fun u => f u-f T) (Set.Icc T T') := fun u hu =>
      ((hd u hu).continuousAt.sub continuousAt_const).continuousWithinAt
    have pos {u : ℝ} (hu : u ∈ Set.Icc T T') : 0 < u := T0.trans_le hu.1
    have B (u) (hu : u ∈ Set.Icc T T') : HasDerivAt (fun u => C*(1/T-1/u)+C*(1+T')^2/M*(u-T))
        (C*(1/u^2)+C*(1+T')^2/M) u := by
      have := pos hu
      have i := ((hasDerivAt_inv this.ne').const_sub (1/T)).const_mul C
      have j := ((hasDerivAt_id u).sub_const T).const_mul (C*(1+T')^2/M)
      have := i.add j
      simp only [neg_neg, mul_one, one_div] at this
      simp only [one_div]; exact this
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => f u-f T) (f' := d) c
      (fun u hu => ((hd u ⟨hu.1, hu.2.le⟩).sub_const _).hasDerivWithinAt) (by simp)
      (fun u hu => (B u hu).continuousAt.continuousWithinAt)
      (fun u hu => (B u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) (fun u hu => ?_) (Set.right_mem_Icc.2 hT)
    · refine this.trans_eq ?_
      simp only [K]; ring
    · have u0 := pos ⟨hu.1, hu.2.le⟩
      refine (bd u ⟨hu.1, hu.2.le⟩).trans ?_
      rw [mul_add, mul_div_assoc]
      have := hu.2.le
      gcongr
  have : C*(1/T-1/T') ≤ C/T := by
    have : 0 < 1/T' := by have : 0 < T' := by linarith
                          positivity
    rw [mul_sub, mul_one_div]; nlinarith
  calc _ = |(f T'-f T)+(f T-pencilMean N κ F T Δ)| := by congr 1; simp only [f]; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **A pencil at a later time.** -/
theorem time_change (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ),
      Closed t₀ σ Δ → ∀ T T' ε : ℝ, 1 ≤ T → T ≤ T' → 0 < ε → ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ 0 < M ∧ ∃ g : ℝ, 0 < g ∧
        |g-(T'-T)| ≤ ε ∧ |pencilMean N κ F T' (later Δ T M g T')-pencilMean N κ F T Δ| ≤ C/T+ε := by
  obtain ⟨C, C0, hC⟩ := time_change_all h hκ hF hs
  refine ⟨C, C0, fun n _ _ Δ c T T' ε hT le ε0 M₀ => ?_⟩
  obtain ⟨M, ⟨M0, close⟩, large⟩ := ((hC n Δ c T T' ε hT le ε0).and (eventually_ge_atTop M₀)).exists
  obtain ⟨η, hη, η0, η1⟩ := (close.and (Ioc_mem_nhdsGT ε0)).exists
  exact ⟨M, large, M0, T'-T+η, by linarith, by rw [add_sub_cancel_left, abs_of_pos η0]; exact η1, hη⟩

/-- The change of time with the exact additional Gram trace, for every sufficiently large block. -/
theorem time_change_exact (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (Δ : ι → Matrix n n ℂ),
      Closed t₀ σ Δ → ∀ T T' ε : ℝ, 1 ≤ T → T < T' → 0 < ε → ∀ᶠ M : ℕ in atTop, 0 < M ∧  |pencilMean N κ F T' (later Δ T M (T'-T) T')-pencilMean N κ F T Δ| ≤ C/T+ε := by
  obtain ⟨C, C0, hC⟩ := time_change_all h hκ hF hs
  refine ⟨C, C0, fun n _ _ Δ c T T' ε hT lt ε0 => ?_⟩
  filter_upwards [hC n Δ c T T' ε hT lt.le ε0] with M hM
  obtain ⟨M0, bound⟩ := hM
  refine ⟨M0, ?_⟩
  have lim : Tendsto (fun η : ℝ => pencilMean N κ F T' (later Δ T M (T'-T+η) T')) (𝓝[>] 0)
      (𝓝 (pencilMean N κ F T' (later Δ T M (T'-T) T'))) := by
    obtain ⟨B, hB⟩ := hF.continuous.bounded_above_of_compact_support hs
    unfold pencilMean
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (.of_forall fun η => (test_continuous hκ hF.continuous T' _).aestronglyMeasurable)
      (.of_forall fun η => .of_forall fun g => hB _) (integrable_const _) (.of_forall fun g => ?_)
    refine (hF.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun q =>
      ((reg_continuous (hκ q)).tendsto _).comp (Tendsto.add_const _ ?_))
    have g0 : 0 < T'-T := sub_pos.2 lt
    have b0 : 0 < √((T'-T)/M) := Real.sqrt_pos.2 (by positivity)
    have b : Tendsto (fun η : ℝ => ((T'/√((T'-T+η)/M) : ℝ):ℂ)) (𝓝[>] 0)
        (𝓝 ((T'/√((T'-T)/M) : ℝ):ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have l : Tendsto (fun η : ℝ => √((T'-T+η)/M)) (𝓝 0) (𝓝 √((T'-T)/M)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div l b0.ne')
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    cases i <;> cases j <;> simp only [later, third, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply]
    · exact b.smul_const _
    all_goals exact tendsto_const_nhds
  exact le_of_tendsto (lim.sub_const (pencilMean N κ F T Δ)).abs bound

end SparseEdge.Limit
