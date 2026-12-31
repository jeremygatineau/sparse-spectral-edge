module

public import SparseEdge.Gauss.TestTaylor
public import SparseEdge.Gauss.Heat
public import SparseEdge.Pencil.Induction
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # The mean along a path of pencils

`pencilMean N κ F T Δ` is the mean of F(R_1, …, R_k), where R_q is the regularized count at the width κ_q of the matrix
Δ_q + √T N with one noise matrix N. If the matrices Δ_q move with the velocity -ΘΔ_q, where Θ belongs to a `Setup` with
the error e, then the mean has a derivative of size at most C e (`mean_flow_sym`). For real noise the family Δ has to be
closed under conjugation. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of a function of the regularized counts of Δ_q + √T N at the widths κ_q. -/
def pencilMean {n : Type*} [Fintype n] [DecidableEq n] (N : Noise) (κ : ι → ℝ) (F : (ι → ℝ) → ℝ) (T : ℝ)
    (Δ : ι → Matrix n n ℂ) : ℝ := ∫ g, F fun q => reg (κ q) (Δ q+√T • N.mat g) ∂(std (n × n × Fin N.c))

/-- The derivative of a Gaussian mean of F(g_1(P_1+sG), …, g_k(P_k+sG)) along a path of P, with one noise vector G. -/
lemma heat_family {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] (e : I → E) {g : ι → E → ℝ}
    (hg : ∀ q, ContDiff ℝ ∞ (g q)) {C : ι → ℝ} (hC : ∀ q Q, ‖fderiv ℝ (g q) Q‖ ≤ C q) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (s : ℝ) {P : ℝ → ι → E} {V : ι → E} {t : ℝ}
    (dP : ∀ q, HasDerivAt (fun x => P x q) (V q) t) :
    HasDerivAt (fun x => ∫ γ, F (fun q => g q (P x q+s • noise e γ)) ∂(std I))
      (∑ q, ∫ γ, fderiv ℝ F (fun q => g q (P t q+s • noise e γ)) (Pi.single q 1)
        *fderiv ℝ (g q) (P t q+s • noise e γ) (V q) ∂(std I)) t := by
  let f (Y : ι → E) : ℝ := F fun q => g q (Y q)
  have sm : ContDiff ℝ ∞ fun (Y : ι → E) q => g q (Y q) :=
    contDiff_pi.2 fun q => (hg q).comp (contDiff_apply ℝ _ q)
  have val (Y V : ι → E) : fderiv ℝ f Y V
      = ∑ q, fderiv ℝ F (fun q => g q (Y q)) (Pi.single q 1)*fderiv ℝ (g q) (Y q) (V q) := by
    have one (q : ι) : HasFDerivAt (fun Y : ι → E => g q (Y q))
        ((fderiv ℝ (g q) (Y q)).comp (ContinuousLinearMap.proj q)) Y :=
      (((hg q).differentiable (by simp)) (Y q)).hasFDerivAt.comp Y (hasFDerivAt_apply q Y)
    have all := (((hF.differentiable (by simp)) _).hasFDerivAt).comp Y (hasFDerivAt_pi.2 one)
    have e : fderiv ℝ f Y = _ := all.fderiv
    rw [e, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (ContinuousLinearMap.pi _ V), map_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  obtain ⟨K, K0, hK⟩ := fderiv_bound hF hs
  have C0 (q) : 0 ≤ C q := (norm_nonneg _).trans (hC q 0)
  have bd (Y V : ι → E) (q : ι) :
      ‖fderiv ℝ F (fun q => g q (Y q)) (Pi.single q 1)*fderiv ℝ (g q) (Y q) (V q)‖ ≤ K*C q*‖V‖ := by
    have a : ‖fderiv ℝ F (fun q => g q (Y q)) (Pi.single q 1)‖ ≤ K := by
      refine ((fderiv ℝ F _).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]; exact hK _
    have b : ‖fderiv ℝ (g q) (Y q) (V q)‖ ≤ C q*‖V‖ :=
      ((fderiv ℝ (g q) _).le_opNorm _).trans (mul_le_mul (hC q _) (norm_le_pi_norm V q) (norm_nonneg _) (C0 q))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul a b (norm_nonneg _) K0
  have hB (Y : ι → E) : ‖fderiv ℝ f Y‖ ≤ ∑ q, K*C q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun q _ => mul_nonneg K0 (C0 q)) fun V => ?_
    rw [val, sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun q _ => bd Y V q)
  obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
  let e' (p : I) : ι → E := fun _ => e p
  have en (γ : I → ℝ) (q : ι) : noise e' γ q = noise e γ := by simp [noise, e', Finset.sum_apply]
  obtain ⟨L, hL, hv⟩ := heat_deriv e' (f := f)
    ((hF.comp sm).of_le (by simp)) hB (fun Y => hA _) (P t, s)
  have mh : (fun x => ∫ γ, F (fun q => g q (P x q+s • noise e γ)) ∂(std I)) = fun x => heat e' f (P x, s) :=
    funext fun x => by simp only [heat, f, Pi.add_apply, Pi.smul_apply, en]
  rw [mh]
  have line : HasDerivAt (fun x => (P x, s)) (V, (0:ℝ)) t := (hasDerivAt_pi.2 dP).prodMk (hasDerivAt_const _ _)
  refine (HasFDerivAt.comp_hasDerivAt (l := heat e' f) t hL line).congr_deriv ?_
  rw [(hv _).2]
  simp only [val, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, en]
  refine integral_finsetSum _ fun q _ => ?_
  have c (q) : Continuous fun γ => P t q+s • noise e γ := by have := noise_continuous e; fun_prop
  refine .of_bound (Continuous.aestronglyMeasurable ?_) (K*C q*‖V‖) (.of_forall fun γ =>
    bd (fun q => P t q+s • noise e γ) V q)
  exact (((hF.continuous_fderiv (by simp)).comp (continuous_pi fun q => (hg q).continuous.comp (c q))).clm_apply
    continuous_const).mul ((((hg q).continuous_fderiv (by simp)).comp (c q)).clm_apply continuous_const)

/-- **The derivative of the mean along a path.** -/
theorem mean_flow_sym {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ} (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : Setup ι K), Closed t₀ σ D.Δ → ∀ (P : ℝ → ι → Matrix D.n D.n ℂ) (V : ι → Matrix D.n D.n ℂ) (t : ℝ),
      P t = D.Δ →
      (∀ q, HasDerivAt (fun x => P x q) (V q) t) →
      (∀ q, herm (V q) = -(D.Θ*herm (D.Δ q))) →
      ∃ d, HasDerivAt (fun x => pencilMean N κ F D.T (P x)) d t ∧ |d| ≤ C*D.e := by
  let G (q : ι) (r : ι → ℝ) : ℂ := ((κ q/2*fderiv ℝ F r (Pi.single q 1) : ℝ) : ℂ)
  have good (q : ι) : (Scal.test (G q)).Good := by
    constructor
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
    · exact ((hs.fderiv_apply (𝕜 := ℝ) (Pi.single q 1)).mul_left (f := fun _ => κ q/2)).comp_left Complex.ofReal_zero
  choose C C0 hC using fun q => first_step_sym (K := K) hκ h q (good q)
  refine ⟨∑ q, C q, sum_nonneg fun q _ => C0 q, fun D hD P V t hP dP hV => ?_⟩
  choose B B0 hB using fun q => reg_bounds (n := D.n) (hκ q)
  have dr (q : ι) (Q : Matrix D.n D.n ℂ) := fderiv_expand (f := reg (κ q)) (Q := Q) (l := d₁L (κ q) Q)
    (q := fun X => d₂ (κ q) Q X X) (B0 q) (fun X => (hB q Q X).1) (fun X => (hB q Q X).2.1)
    fun X => (hB q Q X).2.2.2.2
  have en (g : D.n × D.n × Fin N.c → ℝ) : noise (unitDir N) g = N.mat g := (mat_sum g).symm
  have key := heat_family (unitDir N) (g := fun q => reg (κ q)) (fun q => reg_smooth (hκ q)) (fun q Q => (dr q Q).2)
    hF hs √D.T dP
  simp only [en, hP] at key
  refine ⟨_, key, (abs_sum_le_sum_abs _ _).trans ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun q _ => le_trans ?_ (hC q ⟨D, hD⟩)
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm (av N κ D.Δ D.T (.test (G q)) (D.Θ*herm (D.Δ q)) [.M q, .M q]))
  have int : Integrable (fun g => (Scal.test (G q)).ev κ (green κ D.Δ (√D.T • N.mat g))
      *(D.Θ*herm (D.Δ q)*ev (green κ D.Δ (√D.T • N.mat g)) [.M q, .M q]).trace) (std (D.n × D.n × Fin N.c)) := by
    have cm : Continuous fun g : D.n × D.n × Fin N.c → ℝ => √D.T • N.mat g := by simp only [mat_sum]; fun_prop
    obtain ⟨c, C, hC⟩ := (term_smooth hκ D.Δ (good q) (D.Θ*herm (D.Δ q)) [.M q, .M q]).nice.comp cm
    exact .of_bound c.aestronglyMeasurable C (.of_forall hC)
  have im := Complex.imCLM.integral_comp_comm int
  simp only [Complex.imCLM_apply] at im
  rw [av, ← im]
  congr 1
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [(dr q _).1]
  change _*d₁ (κ q) _ _ = _
  have cyc : (res (κ q) (D.Δ q+√D.T • N.mat g)*herm (V q)*res (κ q) (D.Δ q+√D.T • N.mat g)).trace
      = -(D.Θ*herm (D.Δ q)*ev (green κ D.Δ (√D.T • N.mat g)) [.M q, .M q]).trace := by
    rw [hV, ← trace_neg, Matrix.mul_assoc, trace_mul_comm]
    simp [green, Matrix.mul_assoc]
  rw [d₁, cyc]
  simp only [Scal.ev, G, Complex.im_ofReal_mul, Complex.neg_im]
  change _ = κ q/2*fderiv ℝ F (fun q => reg (κ q) (D.Δ q+√D.T • N.mat g)) (Pi.single q 1)*_
  ring

/-- The derivative of the mean along a path, for circular noise. -/
theorem mean_flow {N : Noise} (h : ∑ a, N.e a^2 = 0) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Setup ι K)
      (P : ℝ → ι → Matrix D.n D.n ℂ) (V : ι → Matrix D.n D.n ℂ) (t : ℝ), P t = D.Δ →
      (∀ q, HasDerivAt (fun x => P x q) (V q) t) →
      (∀ q, herm (V q) = -(D.Θ*herm (D.Δ q))) →
      ∃ d, HasDerivAt (fun x => pencilMean N κ F D.T (P x)) d t ∧ |d| ≤ C*D.e :=
  (mean_flow_sym (.circular h κ) hκ hF hs K).imp fun _ h => ⟨h.1, fun D => h.2 D (closed_zero _ _)⟩

end SparseEdge.Pencil
