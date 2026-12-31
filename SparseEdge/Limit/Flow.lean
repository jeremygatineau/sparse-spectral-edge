module

public import SparseEdge.Limit.Balance
public import SparseEdge.Pencil.Flow
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # The mean along a path on which the time moves

Let the time T of the noise and the matrices Δ_q move, with the velocity one for T and (1 + Λ)Δ_q/(2T) for Δ_q, where
Λ = 1 - a²/(Tm) D as in `Balance`. All blocks of Δ_q then grow in proportion to T, except for the flat block. The mean of
a test of the counts has a derivative of size at most C (1/T² + (1+T)²/m), where m is the size of the block
(`time_flow`). The noise √T N moves as well. Its velocity N/(2√T) is (K_q - Δ_q)/(2T), and
(herm K_q) M_q = 1 + iκ_q M_q. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The derivative of a Gaussian mean of F(g_1(P_1+sG), …, g_k(P_k+sG)) along a path of P and s. -/
lemma heat_moving {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] (e : I → E) {g : ι → E → ℝ}
    (hg : ∀ q, ContDiff ℝ ∞ (g q)) {C : ι → ℝ} (hC : ∀ q Q, ‖fderiv ℝ (g q) Q‖ ≤ C q) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {s : ℝ → ℝ} {P : ℝ → ι → E} {V : ι → E} {t s' : ℝ}
    (dP : ∀ q, HasDerivAt (fun x => P x q) (V q) t) (ds : HasDerivAt s s' t) :
    HasDerivAt (fun x => ∫ γ, F (fun q => g q (P x q+s x • noise e γ)) ∂(std I))
      (∫ γ, ∑ q, fderiv ℝ F (fun q => g q (P t q+s t • noise e γ)) (Pi.single q 1)
        *fderiv ℝ (g q) (P t q+s t • noise e γ) (V q+s' • noise e γ) ∂(std I)) t := by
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
  have hB (Y : ι → E) : ‖fderiv ℝ f Y‖ ≤ ∑ q, K*C q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun q _ => mul_nonneg K0 (C0 q)) fun V => ?_
    rw [val, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (((fderiv ℝ F _).le_opNorm _).trans ?_) (((fderiv ℝ (g q) _).le_opNorm _).trans
      (mul_le_mul (hC q _) (norm_le_pi_norm V q) (norm_nonneg _) (C0 q))) (norm_nonneg _) K0
    rw [Pi.norm_single, norm_one, mul_one]; exact hK _
  obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
  let e' (p : I) : ι → E := fun _ => e p
  have en (γ : I → ℝ) (q : ι) : noise e' γ q = noise e γ := by simp [noise, e', Finset.sum_apply]
  obtain ⟨L, hL, hv⟩ := heat_deriv e' (f := f) ((hF.comp sm).of_le (by simp)) hB (fun Y => hA _) (P t, s t)
  have mh : (fun x => ∫ γ, F (fun q => g q (P x q+s x • noise e γ)) ∂(std I)) = fun x => heat e' f (P x, s x) :=
    funext fun x => by simp only [heat, f, Pi.add_apply, Pi.smul_apply, en]
  rw [mh]
  have line : HasDerivAt (fun x => (P x, s x)) (V, s') t := (hasDerivAt_pi.2 dP).prodMk ds
  refine (HasFDerivAt.comp_hasDerivAt (l := heat e' f) t hL line).congr_deriv ?_
  rw [(hv _).2]
  simp only [val, Pi.add_apply, Pi.smul_apply, en]

/-- The derivative of one count in the moving direction. -/
lemma count_moving {n : Type} [Fintype n] [DecidableEq n] {η T : ℝ} (he : 0 < η) (hT : 0 < T) {Δ V X : Matrix n n ℂ}
    {L : Big n} (hV : herm V = ((1/(2*T) : ℝ):ℂ) • ((1+L)*herm Δ)) :
    d₁ η (Δ+√T • X) (V+(1/(2*√T)) • X) = -(1/(2*T))*(η/2*((L*herm Δ*(res η (Δ+√T • X)*res η (Δ+√T • X))).trace
      +(res η (Δ+√T • X)).trace+η*Complex.I*(res η (Δ+√T • X)*res η (Δ+√T • X)).trace).im) := by
  set M := res η (Δ+√T • X)
  have eq : herm (Δ+√T • X)*M = 1+(η*Complex.I) • M := by
    have := res_right he (Δ+√T • X)
    rw [shift, sub_mul, Matrix.smul_mul, one_mul] at this
    rw [← this]; abel
  have s : 1/(2*√T) = 1/(2*T)*√T := by
    have := Real.sqrt_pos.2 hT
    field_simp
    exact (Real.sq_sqrt hT.le).symm
  have dir : herm (V+(1/(2*√T)) • X) = ((1/(2*T) : ℝ):ℂ) • (herm (Δ+√T • X)+L*herm Δ) := by
    have sm (c : ℝ) (X : Matrix n n ℂ) : herm (c • X) = (c:ℂ) • herm X := by
      rw [herm_smul]; ext i j; simp
    rw [herm_add, hV, s, mul_smul, sm, sm, herm_add, sm]
    simp only [add_mul, one_mul, smul_add]; abel
  have tr : (M*herm (V+(1/(2*√T)) • X)*M).trace
      = (1/(2*T) : ℝ)*((L*herm Δ*(M*M)).trace+M.trace+η*Complex.I*(M*M).trace) := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, dir, Matrix.smul_mul, trace_smul, smul_eq_mul, add_mul,
      ← Matrix.mul_assoc _ M M, eq, add_mul, one_mul, Matrix.smul_mul, trace_add, trace_add, trace_smul, smul_eq_mul]
    ring
  rw [d₁, tr, Complex.im_ofReal_mul]; ring

variable {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ}

/-- **The derivative of the mean when the time moves.** -/
theorem time_flow (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Box ι t₀ σ), 1 ≤ D.T → 0 < D.S.card →
      ∀ (P : ℝ → ι → Matrix D.n D.n ℂ) (V : ι → Matrix D.n D.n ℂ) (τ : ℝ → ℝ) (x : ℝ), P x = D.Δ → τ x = D.T →
      HasDerivAt τ 1 x → (∀ q, HasDerivAt (fun y => P y q) (V q) x) →
      (∀ q, herm (V q) = ((1/(2*D.T) : ℝ):ℂ) • ((1+D.L)*herm (D.Δ q))) →
      ∃ d, HasDerivAt (fun y => pencilMean N κ F (τ y) (P y)) d x ∧
        |d| ≤ C*(1/D.T^2+(1+D.T)^2/D.S.card) := by
  let G (q : ι) (r : ι → ℝ) : ℂ := ((κ q/2*fderiv ℝ F r (Pi.single q 1) : ℝ) : ℂ)
  have good (q : ι) : (Scal.test (G q)).Good := by
    constructor
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
    · exact ((hs.fderiv_apply (𝕜 := ℝ) (Pi.single q 1)).mul_left (f := fun _ => κ q/2)).comp_left Complex.ofReal_zero
  choose C C0 hC using fun q => balance hκ h (good q)  q
  choose ρ A _ A0 hA using fun q => scal_bound hκ (good q)
  refine ⟨∑ q, (4*κ q*A q+C q), sum_nonneg fun q _ => by have := A0 q; have := C0 q; have := hκ q; positivity,
    fun D T1 hm P V τ x hP hτ dτ dP hV => ?_⟩
  have T0 : 0 < D.T := by linarith
  have m0 : (0:ℝ) < D.S.card := by exact_mod_cast hm
  choose B B0 hB using fun q => reg_bounds (n := D.n) (hκ q)
  have dr (q : ι) (Q : Matrix D.n D.n ℂ) := fderiv_expand (f := reg (κ q)) (Q := Q) (l := d₁L (κ q) Q)
    (q := fun X => d₂ (κ q) Q X X) (B0 q) (fun X => (hB q Q X).1) (fun X => (hB q Q X).2.1)
    fun X => (hB q Q X).2.2.2.2
  have en (g : D.n × D.n × Fin N.c → ℝ) : noise (unitDir N) g = N.mat g := (mat_sum g).symm
  have ds : HasDerivAt (fun y => √(τ y)) (1/(2*√D.T)) x := by
    have := dτ.sqrt (by rw [hτ]; exact T0.ne')
    rwa [hτ] at this
  have key := heat_moving (unitDir N) (g := fun q => reg (κ q)) (fun q => reg_smooth (hκ q)) (fun q Q => (dr q Q).2)
    hF hs dP ds
  simp only [en, hP, hτ] at key
  refine ⟨_, key, ?_⟩
  let X (q : ι) : ℂ := av N κ D.Δ D.T (.test (G q)) (D.L*herm (D.Δ q)) [.M q, .M q]
    +av N κ D.Δ D.T (.test (G q)) 1 [.M q]+κ q*Complex.I*av N κ D.Δ D.T (.test (G q)) 1 [.M q, .M q]
  have val : ∫ g, ∑ q, fderiv ℝ F (fun q => reg (κ q) (D.Δ q+√D.T • N.mat g)) (Pi.single q 1)
      *fderiv ℝ (reg (κ q)) (D.Δ q+√D.T • N.mat g) (V q+(1/(2*√D.T)) • N.mat g) ∂(std (D.n × D.n × Fin N.c))
      = ∑ q, -(1/(2*D.T))*(X q).im := by
    let φ (q : ι) (g : D.n × D.n × Fin N.c → ℝ) : ℂ :=
      (Scal.test (G q)).ev κ (green κ D.Δ (√D.T • N.mat g))
          *(D.L*herm (D.Δ q)*ev (green κ D.Δ (√D.T • N.mat g)) [.M q, .M q]).trace
        +(Scal.test (G q)).ev κ (green κ D.Δ (√D.T • N.mat g))*(1*ev (green κ D.Δ (√D.T • N.mat g)) [.M q]).trace
        +κ q*Complex.I*((Scal.test (G q)).ev κ (green κ D.Δ (√D.T • N.mat g))
          *(1*ev (green κ D.Δ (√D.T • N.mat g)) [.M q, .M q]).trace)
    have i₁ (q) := av_int (N := N) hκ D.Δ D.T (good q) (D.L*herm (D.Δ q)) [.M q, .M q]
    have i₂ (q) := av_int (N := N) hκ D.Δ D.T (good q) 1 [.M q]
    have i₃ (q) := (av_int (N := N) hκ D.Δ D.T (good q) 1 [.M q, .M q]).const_mul (κ q*Complex.I)
    have iφ (q) : Integrable (φ q) (std (D.n × D.n × Fin N.c)) := ((i₁ q).add (i₂ q)).add (i₃ q)
    have eφ (q) : ∫ g, φ q g ∂(std (D.n × D.n × Fin N.c)) = X q := by
      refine (integral_add ((i₁ q).add (i₂ q)) (i₃ q)).trans ?_
      rw [integral_const_mul]
      exact congrArg (· + _) (integral_add (i₁ q) (i₂ q))
    have im (q) : ∫ g, (φ q g).im ∂(std (D.n × D.n × Fin N.c)) = (X q).im := by
      rw [← eφ]; exact Complex.imCLM.integral_comp_comm (iφ q)
    simp only [← im, ← integral_const_mul]
    have ii (q) : Integrable (fun g => -(1/(2*D.T))*(φ q g).im) (std (D.n × D.n × Fin N.c)) :=
      (Complex.imCLM.integrable_comp (iφ q)).const_mul _
    rw [← integral_finsetSum _ fun q _ => ii q]
    refine integral_congr_ae (.of_forall fun g => sum_congr rfl fun q _ => ?_)
    refine (congrArg (_*·) ((dr q _).1 _)).trans ?_
    change _*d₁ (κ q) _ _ = _
    rw [count_moving (hκ q) T0 (hV q)]
    simp only [φ, Scal.ev, ev_M, ev_nil, mul_one, one_mul, green, G]
    rw [show ∀ a b c d e : ℂ, a*b+a*c+d*(a*e) = a*(b+c+d*e) from fun _ _ _ _ _ => by ring, Complex.im_ofReal_mul]
    change _ = _*(κ q/2*fderiv ℝ F (fun q => reg (κ q) (D.Δ q+√D.T • N.mat g)) (Pi.single q 1)*_)
    ring
  refine (congrArg abs val).trans_le ((abs_sum_le_sum_abs _ _).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  have k := hκ q
  have a0 := A0 q
  have c0 := C0 q
  have mb : ‖mean N κ D.Δ D.T (.test (G q))‖ ≤ A q :=
    (norm_integral_le_of_norm_le_const (.of_forall fun g => (hA q D.n D.Δ _).1)).trans (by simp)
  have Xb : ‖X q‖ ≤ C q*((1+D.T)^2/D.S.card)+4*κ q/D.T*A q := by
    have b := hC q ⟨D, T1, hm⟩
    have e : X q = (X q+4*(κ q*Complex.I)/D.T*mean N κ D.Δ D.T (.test (G q)))
      -4*(κ q*Complex.I)/D.T*mean N κ D.Δ D.T (.test (G q)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add b ?_)
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg k.le, Real.norm_of_nonneg T0.le]
    simp only [Complex.norm_ofNat]
    gcongr
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  have t1 : 1/(2*D.T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc _ ≤ 1/(2*D.T)*(C q*((1+D.T)^2/D.S.card)+4*κ q/D.T*A q) := by
        gcongr; exact (Complex.abs_im_le_norm _).trans Xb
    _ = 1/(2*D.T)*(C q*((1+D.T)^2/D.S.card))+2*κ q*A q*(1/D.T^2) := by field_simp; ring
    _ ≤ 1*(C q*((1+D.T)^2/D.S.card))+4*κ q*A q*(1/D.T^2) := by gcongr; norm_num
    _ ≤ _ := by
        have : 0 ≤ C q*(1/D.T^2) := by positivity
        have : 0 ≤ 4*κ q*A q*((1+D.T)^2/D.S.card) := by positivity
        nlinarith

end SparseEdge.Limit
