module

public import SparseEdge.Walks.PathCutoff

@[expose] public section


/-! # The mixed cutoff test for the Stein identity -/
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open MicroLaw.Drift MicroLaw.Rate
variable {K L : ℝ}

private lemma derivative_lower (a : Jet 3 K 1 base) (b : Jet 3 K 1 ramp) (hL : 1 ≤ L) (u z : ℝ) :
    1-(32*K^2+1)*outside L u-(K+1)*outside (32*L) z ≤
      deriv (window L) u*truncated (window L) z + window L u*deriv (truncated (window L)) z := by
  have k := a.nonneg
  have lp : 0 < L := by linarith
  have f : -(32*K^2)*outside L u ≤ deriv (window L) u*truncated (window L) z := by
    unfold outside
    split
    · have e := Size.mul (window_slope a hL u) ((truncated_jet b hL).val z)
      rw [show K*L⁻¹*(32*L*K) = 32*K^2 by field_simp] at e
      simpa using (abs_le.mp e).1
    · rename_i h; rw [window_flat lp u (not_lt.mp h),zero_mul,mul_zero]
  have w : 1-outside L u ≤ window L u := by
    unfold outside; split
    · rw [sub_self]; exact (window_mem _ _).1
    · rename_i h; rw [window_inner lp u (not_lt.mp h),sub_zero]
  have g : 1-(K+1)*outside (32*L) z ≤ deriv (truncated (window L)) z := by
    unfold outside; split
    · linarith [(abs_le.mp (truncated_slope b hL z)).1]
    · rename_i h; rw [truncated_flat lp z (not_lt.mp h),mul_zero,sub_zero]
  have o : 0 ≤ outside (32*L) z := by unfold outside; split <;> norm_num
  linarith only [f,w,mul_le_mul_of_nonneg_left g (window_mem L u).1,
    mul_le_of_le_one_right (show 0 ≤ (K+1)*outside (32*L) z by positivity) (window_mem L u).2]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ}
  {prim : ι → Prop} {T v δ : ℝ}

lemma mixed_test (h : Tested P x s prim T v v δ) {α : ι} (hα : prim α)
    {l f : ℝ → ℝ} {A B : ℝ} (a : Jet 3 A 1 l) (b : Jet 3 B 1 f) :
    let U w := (x w).1 α+s α
    let Z w := (x w).2
    let χ w := cut T (x w)
    |(∫ w, χ w*(U w*l (U w))*f (Z w) ∂P) -
      v*(∫ w, χ w*(deriv l (U w)*f (Z w) + l (U w)*deriv f (Z w)) ∂P)| ≤ 4*(A*B)*δ := by
  intro U Z χ
  let π := ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ
  have nπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_snd_le _
  let g (y : Pt ι) : ℂ := l (crd α y+s α)
  let j (y : Pt ι) : ℂ := f (π y+0)
  have tg : Tame g A := by
    simpa only [one_pow,mul_one] using! ((a.of_le (by decide : 2 ≤ 3)).tame le_rfl).comp (crd α) (s α) (crd_norm α) le_rfl
  have tj : Tame j B := by
    simpa only [one_pow,mul_one] using! ((b.of_le (by decide : 2 ≤ 3)).tame le_rfl).comp π 0 nπ le_rfl
  let φ (y : Pt ι) := g y*j y
  have d (y u) : fderiv ℝ φ y u =
      (crd α u : ℂ)*((deriv l (crd α y+s α) : ℝ) : ℂ)*j y+
      g y*((π u : ℂ)*((deriv f (π y+0) : ℝ) : ℂ)) := by
    have e := affine_fderiv (crd α) (s α) y u
      ((a.smooth.differentiable (by norm_num) _).hasDerivAt.ofReal_comp)
    have e' := affine_fderiv π 0 y u ((b.smooth.differentiable (by norm_num) _).hasDerivAt.ofReal_comp)
    have r := e.1.fderiv; have r' := e'.1.fderiv
    change fderiv ℝ g y = _ at r
    change fderiv ℝ j y = _ at r'
    rw [show φ = fun y => g y*j y from rfl,
      fderiv_fun_mul (tg.smooth.differentiable (by norm_num) y) (tj.smooth.differentiable (by norm_num) y), r, r']
    simp only [add_apply, smul_apply, smul_eq_mul, e.2, e'.2]; ring
  have free (β) (ne : β ≠ α) (y) : fderiv ℝ φ y (dir β) = 0 := by
    simp [d,crd,dir,π,ne.symm]
  have e := h φ _ (tg.mul tj) (fun β hb => free β (fun he => hb (he.symm ▸ hα))) α hα
  rw [sum_eq_single α] at e
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
      ← integral_complex_ofReal, ← integral_complex_ofReal]
    have du (y) : fderiv ℝ φ y (dir α) = ((deriv l (y.1 α+s α) : ℝ) : ℂ)*(f y.2 : ℂ) := by
      rw [d]; simp [g,j,crd,dir,π]
    have dz (y) : fderiv ℝ φ y scoreDir = (l (y.1 α+s α) : ℂ)*((deriv f y.2 : ℝ) : ℂ) := by
      rw [d]; simp [g,j,crd,scoreDir,π]
    simp only [du,dz] at e
    refine (le_of_eq (congrArg norm ?_)).trans e
    rw [← mul_add, ← FiniteMean.add]
    congr 1
    · congr 1; funext w
      simp [φ,g,j,crd,π,U,Z,χ]; ring
    · congr 2; funext w
      simp [U,Z,χ]; ring
  · intro β _ ne; simp [free β ne]
  · simp

theorem mixed_lower (h : Tested P x s prim T v v δ) {α : ι} (hα : prim α) (hv : 0 ≤ v)
    (a : Jet 3 K 1 base) (b : Jet 3 K 1 ramp) (hL : 1 ≤ L) :
    let U w := (x w).1 α+s α
    let Z w := (x w).2
    let χ w := cut T (x w)
    v-(v*((∫ w, 1-χ w ∂P)+(32*K^2+1)*(∫ w, outside L (U w) ∂P))+128*K^2*L*δ)-
      v*(K+1)*(∫ w, χ w*outside (32*L) (Z w) ∂P) ≤
      ∫ w, χ w*(U w*window L (U w))*truncated (window L) (Z w) ∂P := by
  intro U Z χ
  have one {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ ht⟩
  have e := (abs_le.mp (mixed_test h hα (relax (window_jet a hL) (one hL))
    (relax (truncated_jet b hL) (one (by linarith))))).1
  have p (w) : 1-(1-χ w)-(32*K^2+1)*outside L (U w)-(K+1)*(χ w*outside (32*L) (Z w)) ≤
      χ w*(deriv (window L) (U w)*truncated (window L) (Z w)+window L (U w)*deriv (truncated (window L)) (Z w)) := by
    have o : 0 ≤ outside L (U w) := by unfold outside; split <;> norm_num
    have c : χ w ∈ Set.Icc (0:ℝ) 1 := cut_mem _ _
    linarith only [mul_le_mul_of_nonneg_left (derivative_lower a b hL (U w) (Z w)) c.1,
      mul_le_of_le_one_left (show 0 ≤ (32*K^2+1)*outside L (U w) by positivity) c.2]
  have i := FiniteMean.mono (P := P) p
  rw [FiniteMean.sub,FiniteMean.sub,FiniteMean.sub,FiniteMean.const,integral_const_mul,integral_const_mul] at i
  unfold U Z χ at *
  linarith only [e,mul_le_mul_of_nonneg_left i hv]

end SparseEdge.Walks.PathPolynomial
