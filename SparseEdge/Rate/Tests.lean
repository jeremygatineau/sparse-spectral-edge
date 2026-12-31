module

public import SparseEdge.Entrance.Waves
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The equation of the entrance law for general tests

`Identity.waves` states the equation

    E χ U_α φ = v ∑ E χ ∂_β φ + ρ E χ ∂_S φ + O(e+D/T)

for waves φ. Here it is proved for all tame tests φ of the primary coordinates and the score (`identity_tests`),
with an error proportional to the bound M of φ. The proof is the same: the test χφ is inserted in the refined
identity, the derivatives of the cutoff cost D/T, and the cubic terms cost E χ|V_α|/T.

The right side does not depend on α, so the difference of two coordinates times a tame test has a small mean
(`Tested.difference`). In particular all primary coordinates are nearly equal (`Tested.close`). -/
open MeasureTheory Topology Set Filter
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Drift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The equation for all tame tests of the primary coordinates and the score, with the error Mδ. The coordinates are
U_α = V_α+o_α+ck_α, and χ is the cutoff. -/
def Tested {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : Ω → Pt ι) (s : ι → ℝ) (prim : ι → Prop)
    (T v ρ δ : ℝ) : Prop :=
  ∀ (φ : Pt ι → ℂ) (M : ℝ), Tame φ M → (∀ β, ¬ prim β → ∀ y, fderiv ℝ φ y (dir β) = 0) → ∀ α, prim α →
    ‖∫ w, ((x w).1 α+s α : ℝ)*((cut T (x w) : ℂ)*φ (x w)) ∂P-
      (v*∑ β, ∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) (dir β) ∂P
        +ρ*∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) scoreDir ∂P)‖ ≤ M*δ

/-- **The equation for a tame test** of the primary coordinates and the score. -/
theorem identity_tests (ι : Type*) [Fintype ι] [DecidableEq ι] (O B R : ℝ) (hR0 : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {k o : ι → ℝ} {prim : ι → Prop}
      {T c v ρ e D : ℝ} {Om : ι → ι → (Pt ι → ℂ) → ℂ},
    Identity P x k o prim T c v ρ e D Om → 1 ≤ T → 0 ≤ e → e ≤ 1 → 1 ≤ D →
    (∀ α, |o α| ≤ O) → (∀ α, |c*k α| ≤ B) → |ρ| ≤ R →
    Tested P x (fun α => o α+c*k α) prim T v ρ (C*(e+D/T)) := by
  classical
  obtain ⟨K, K1, hK⟩ := cut_tame ι
  let I : ℝ := Fintype.card ι
  rcases isEmpty_or_nonempty ι with em | ⟨⟨α₀⟩⟩
  · exact ⟨0, le_rfl, fun {Ω _ _ _ P _ x k o prim T c v ρ e D Om} _ _ _ _ _ _ _ _ φ M _ _ α => em.elim α⟩
  have hI : 0 ≤ I := by positivity
  let C := 4*K+I*(2*K)+(|O|+21*|B|+R)*(1+4*|O|+64*|B|+12*K*(1+I))
  refine ⟨C, by positivity,
    fun {Ω _ _ _ P _ x k o prim T c v ρ e D Om} h hT e0 e1 D1 ho hb hR φ M tφ hφ α hα => ?_⟩
  have T0 : 0 < T := by linarith
  have M0 := tφ.nonneg
  have o1 := (ho α).trans (le_abs_self O)
  have b1 := (hb α).trans (le_abs_self B)
  obtain ⟨tc, dc⟩ := hK T hT
  have χ0 (y : Pt ι) := (cut_mem T y).1
  have χ1 (y : Pt ι) := (cut_mem T y).2
  let ψ : Pt ι → ℂ := fun y => (cut T y : ℂ)*φ y
  have tψ : Tame ψ (4*(K*M)) := tc.mul tφ
  have dψ (y u : Pt ι) : fderiv ℝ ψ y u =
      (cut T y : ℂ)*fderiv ℝ φ y u+fderiv ℝ (fun y => (cut T y : ℂ)) y u*φ y := by
    rw [fderiv_fun_mul (tc.smooth.differentiable (by norm_num) y) (tφ.smooth.differentiable (by norm_num) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have score (w) : fderiv ℝ ψ (x w) scoreDir = (cut T (x w) : ℂ)*fderiv ℝ φ (x w) scoreDir := by
    rw [dψ, score_free tc.smooth (fun v s s' => by simp [cut]) (x w), zero_mul, add_zero]
  have ten := h.ten α ψ _ tψ (boxed_cut T _)
  -- the covariance with one coordinate
  have cov (β) : ‖Om α β (fun y => fderiv ℝ ψ y (dir β))-v*∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) (dir β) ∂P‖ ≤
      2*K*M*(e+D/T) := by
    have two : ‖Om α β fun y => fderiv ℝ (fun y => (cut T y : ℂ)) y (dir β)*φ y‖ ≤ D*(K/T*M) := by
      refine h.crude α β _ _ (fun y => ?_) fun y hy γ => cut_box (fun z => hy ?_) γ
      · rw [norm_mul]
        exact mul_le_mul (((fderiv ℝ _ y).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (dir_norm β)).trans (dc y))) (tφ.val y) (norm_nonneg _)
          (by positivity)
      · rw [cut_deriv_zero tc.smooth z]; simp
    have one : ‖Om α β (fun y => (cut T y : ℂ)*fderiv ℝ φ y (dir β))-
        v*∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) (dir β) ∂P‖ ≤ 2*K*M*e := by
      by_cases p : prim β
      · have c1 : ContDiff ℝ 1 fun y => fderiv ℝ φ y (dir β) :=
          (tφ.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        have b1 (y) : ‖fderiv ℝ φ y (dir β)‖ ≤ M :=
          ((fderiv ℝ φ y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (dir_norm β)).trans (tφ.deriv y))
        refine h.cov α β _ _ hα p ((tc.smooth.of_le (by norm_num)).mul c1) (fun y => ?_) fun y => ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (χ0 y), mul_comm]
          exact mul_le_mul_of_nonneg_right ((b1 y).trans (le_mul_of_one_le_left M0 (by linarith))) (χ0 y)
        · rw [fderiv_fun_mul (tc.smooth.differentiable (by norm_num) y) (c1.differentiable (by norm_num) y)]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (χ0 y)]
          have d2 : ‖fderiv ℝ (fun y => fderiv ℝ φ y (dir β)) y‖ ≤ M := by
            refine ContinuousLinearMap.opNorm_le_bound _ M0 fun u => ?_
            have df := ((tφ.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
            rw [(df.clm_apply (hasFDerivAt_const (dir β) y)).fderiv]
            simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
            refine (((fderiv ℝ (fderiv ℝ φ) y) u).le_opNorm _).trans
              ((mul_le_of_le_one_right (norm_nonneg _) (dir_norm β)).trans ?_)
            exact ((fderiv ℝ (fderiv ℝ φ) y).le_opNorm u).trans (by gcongr; exact tφ.deriv2 y)
          calc _ ≤ 1*M+M*K := by gcongr; exacts [χ1 y, b1 y, tc.deriv y]
            _ ≤ _ := by nlinarith
      · simp only [hφ β p, mul_zero, h.zero, integral_zero, sub_zero, norm_zero]; positivity
    have s : (fun y => fderiv ℝ ψ y (dir β)) = fun y => (cut T y : ℂ)*fderiv ℝ φ y (dir β)+
        fderiv ℝ (fun y => (cut T y : ℂ)) y (dir β)*φ y := funext fun y => dψ y _
    rw [s, h.add, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add one two).trans ?_)
    have : 0 ≤ K*M*(D/T) := by positivity
    linarith [show D*(K/T*M) = K*M*(D/T) by ring]
  have sum : ‖∑ β, Om α β (fun y => fderiv ℝ ψ y (dir β))-
      v*∑ β, ∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) (dir β) ∂P‖ ≤ I*(2*K*M*(e+D/T)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => cov β).trans_eq (by simp [I]))
  -- the cubic term
  have box (w) (hw : cut T (x w) ≠ 0) : |ratio T ((x w).1 α)| ≤ 4 := by
    have := cut_box hw α; rw [abs_of_nonneg (by linarith)]; exact this.2
  have mom := first_moment P (fun w => cut_mem _ _) box T0 (h.sign tc α)
  have mom' : ∫ w, cut T (x w)*|(x w).1 α| ∂P ≤ (1+4*|O|+64*|B|+12*K*(1+I))*D := by
    have a : (1+4*|O|+64*|B|)*1 ≤ (1+4*|O|+64*|B|)*D := by gcongr
    have d : 12*K*(e+I*D) ≤ 12*K*(D+I*D) := by gcongr; linarith
    linarith
  have cub : ‖∫ w, ((cubic T (o α) (c*k α) ((x w).1 α)+((x w).1 α+o α+c*k α) : ℝ)*ψ (x w)
      +ρ*(((x w).1 α/T : ℝ)*((cut T (x w) : ℂ)*fderiv ℝ φ (x w) scoreDir))) ∂P‖ ≤
      (|O|+21*|B|+R)*M/T*∫ w, cut T (x w)*|(x w).1 α| ∂P := by
    rw [← integral_const_mul]
    refine FiniteMean.norm_le fun w => ?_
    by_cases z : cut T (x w) = 0
    · simp [ψ, z]
    have c' := cubic_error_bound T0 (o α) (c*k α) (box w z)
    have sd : ‖fderiv ℝ φ (x w) scoreDir‖ ≤ M := ((fderiv ℝ φ _).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) scoreDir_norm).trans (tφ.deriv _))
    refine (norm_add_le _ _).trans ?_
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χ0 (x w)), abs_div, abs_of_pos T0]
    have p := χ0 (x w)
    have val := tφ.val (x w)
    calc _ ≤ (|O|+21*|B|)*(|(x w).1 α|/T)*(cut T (x w)*M)+R*(|(x w).1 α|/T*(cut T (x w)*M)) := by
          gcongr; exact c'.trans (by gcongr)
      _ = _ := by ring
  have s1 : ∫ w, ((cubic T (o α) (c*k α) ((x w).1 α)+((x w).1 α+o α+c*k α) : ℝ)*ψ (x w)
      +ρ*(((x w).1 α/T : ℝ)*((cut T (x w) : ℂ)*fderiv ℝ φ (x w) scoreDir))) ∂P =
      ∫ w, (cubic T (o α) (c*k α) ((x w).1 α) : ℂ)*ψ (x w) ∂P+∫ w, ((x w).1 α+o α+c*k α : ℝ)*ψ (x w) ∂P
        +(ρ*∫ w, (ratio T ((x w).1 α) : ℂ)*fderiv ℝ ψ (x w) scoreDir ∂P-
          ρ*∫ w, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) scoreDir ∂P) := by
    simp only [score, ← integral_const_mul]
    rw [← FiniteMean.sub, ← FiniteMean.add, ← FiniteMean.add]
    congr 1; funext w; simp only [ratio]; push_cast; ring
  rw [s1] at cub
  rw [← norm_neg] at ten
  simp only [← add_assoc]
  refine (le_of_eq (congrArg norm ?_)).trans
    ((norm_add₃_le.trans (add_le_add_three ten sum (cub.trans (mul_le_mul_of_nonneg_left mom' (by positivity))))).trans ?_)
  · ring
  have p1 : 0 ≤ 4*(K*M)*(D/T) := by positivity
  have p2 : 0 ≤ (|O|+21*|B|+R)*(1+4*|O|+64*|B|+12*K*(1+I))*M*e := by positivity
  have r : (|O|+21*|B|+R)*M/T*((1+4*|O|+64*|B|+12*K*(1+I))*D) =
      (|O|+21*|B|+R)*(1+4*|O|+64*|B|+12*K*(1+I))*M*(D/T) := by ring
  rw [r]
  simp only [C]
  linarith

/-! ### Consequences -/

section
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ} {prim : ι → Prop} {T v ρ δ : ℝ}

/-- The mean of a coordinate, truncated by the cutoff, is small. -/
lemma Tested.mean (h : Tested P x s prim T v ρ δ) {α : ι} (hα : prim α) :
    |∫ w, ((x w).1 α+s α)*cut T (x w) ∂P| ≤ δ := by
  have t : Tame (fun _ : Pt ι => (1:ℂ)) 1 := ⟨contDiff_const, fun i _ y => by
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_const_of_ne (by simp)]; simp⟩
  have := h _ 1 t (fun β _ y => by simp) α hα
  simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, integral_zero, Finset.sum_const_zero, add_zero,
    sub_zero, mul_one, one_mul, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs] using this

/-- The function x/(1+x²) is a tame test. -/
lemma tame_ratio : Tame (fun x : ℝ => ((x/(1+x^2) : ℝ) : ℂ)) 8 := by
  have p (x : ℝ) : 0 < 1+x^2 := by positivity
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x/(1+x^2)) ((1-x^2)/(1+x^2)^2) x :=
    ((hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).fun_pow 2).const_add 1) (p x).ne').congr_deriv (by
      push_cast; ring)
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => (1-x^2)/(1+x^2)^2) (2*x*(x^2-3)/(1+x^2)^3) x :=
    ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).fun_div ((((hasDerivAt_id' x).fun_pow 2).const_add 1).fun_pow 2)
      (pow_pos (p x) 2).ne').congr_deriv (by have := (p x).ne'; field_simp; push_cast; ring)
  have q (x : ℝ) : |x| ≤ 1+x^2 := by nlinarith [sq_abs x, sq_nonneg (|x|-1), abs_nonneg x]
  refine tame_of_deriv (fun x => (d1 x).ofReal_comp) (fun x => (d2 x).ofReal_comp)
    (Complex.continuous_ofReal.comp (by fun_prop (disch := intro x; positivity))) ?_ ?_ ?_ <;>
    intro x <;> have hp := p x <;> have hq := q x <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  · rw [abs_of_pos hp, div_le_iff₀ hp]; linarith
  · rw [abs_of_pos (by positivity : 0 < (1+x^2)^2), div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x^2)]
  · rw [abs_of_pos (by positivity : 0 < (1+x^2)^3), div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_two]
    have a : |x^2-3| ≤ 3*(1+x^2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    calc 2*|x| *|x^2-3| ≤ 2*(1+x^2)*(3*(1+x^2)) := by gcongr
      _ = 6*(1+x^2)^2*1 := by ring
      _ ≤ 6*(1+x^2)^2*(1+x^2) := by gcongr; linarith [sq_nonneg x]
      _ ≤ _ := by nlinarith [pow_pos hp 3]

omit [DecidableEq ι] in
/-- The derivative of a function of an affine form. -/
lemma affine_fderiv {q : ℝ → ℂ} {q' : ℂ} (L : Pt ι →L[ℝ] ℝ) (b : ℝ) (y u : Pt ι) (h : HasDerivAt q q' (L y+b)) :
    HasFDerivAt (fun y => q (L y+b)) ((ContinuousLinearMap.toSpanSingleton ℝ q').comp L) y ∧
      ((ContinuousLinearMap.toSpanSingleton ℝ q').comp L) u = L u*q' :=
  ⟨h.hasFDerivAt.comp y (L.hasFDerivAt.add_const b), by simp⟩

/-- A function which does not depend on the coordinate β has no derivative in this direction. -/
lemma free_deriv {φ : Pt ι → ℂ} (c : ContDiff ℝ 2 φ) {β : ι} (h : ∀ y (t : ℝ), φ (y+t • dir β) = φ y) (y : Pt ι) :
    fderiv ℝ φ y (dir β) = 0 := by
  rw [← (c.differentiable (by norm_num) y).lineDeriv_eq_fderiv, lineDeriv]; simp [h]

lemma crd_dir (α β : ι) (y : Pt ι) (t : ℝ) (h : β ≠ α) : crd α (y+t • dir β) = crd α y := by
  simp [crd, dir, h.symm]

/-- **The difference of two coordinates.** The right side of the equation does not depend on α. So the product of the
difference with a tame test has a small mean. -/
lemma Tested.difference (h : Tested P x s prim T v ρ δ) {α β : ι} (hα : prim α) (hβ : prim β) {φ : Pt ι → ℂ} {M : ℝ}
    (t : Tame φ M) (free : ∀ γ, ¬ prim γ → ∀ y (t : ℝ), φ (y+t • dir γ) = φ y) :
    ‖∫ w, (cut T (x w) : ℂ)*(((x w).1 α+s α-((x w).1 β+s β) : ℝ)*φ (x w)) ∂P‖ ≤ 2*(M*δ) := by
  have key γ (hγ : prim γ) := h φ M t (fun γ hγ => free_deriv t.smooth (free γ hγ)) γ hγ
  have := (norm_sub_le _ _).trans (add_le_add (key α hα) (key β hβ))
  rw [sub_sub_sub_cancel_right, ← FiniteMean.sub, ← two_mul] at this
  refine (le_of_eq (congrArg norm (congrArg _ (funext fun w => ?_)))).trans this
  push_cast; ring

/-- **All primary coordinates nearly agree.** -/
lemma Tested.close (h : Tested P x s prim T v ρ δ) {α β : ι} (hα : prim α) (hβ : prim β) :
    ∫ w, cut T (x w)*(((x w).1 α+s α-((x w).1 β+s β))^2/(1+((x w).1 α+s α-((x w).1 β+s β))^2)) ∂P ≤ 64*δ := by
  let L : Pt ι →L[ℝ] ℝ := crd α-crd β
  have nL : ‖L‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [crd_norm α, crd_norm β])
  have key := h.difference hα hβ (tame_ratio.comp L (s α-s β) nL (by norm_num)) fun γ hγ y t => by
    simp only [L, sub_apply]
    rw [crd_dir α γ y t (fun e => hγ (by rwa [e])), crd_dir β γ y t (fun e => hγ (by rwa [e]))]
  refine (le_abs_self _).trans ((le_of_eq ?_).trans (key.trans_eq (by ring)))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  congr 2; funext w
  have : L (x w)+(s α-s β) = (x w).1 α+s α-((x w).1 β+s β) := by simp [L, crd]; ring
  rw [this]; push_cast; ring

/-- **The identity for one coordinate**, with the weight X = χ exp(i(tS-bU)), where vb = ρt. The derivative of the
phase in U cancels the term with the score. -/
lemma Tested.line (h : Tested P x s prim T v ρ δ) {α : ι} (hα : prim α) {b t : ℝ} (hb : v*b = ρ*t)
    {f f' f'' : ℝ → ℝ} {M : ℝ} (d1 : ∀ x, HasDerivAt f (f' x) x) (d2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (bd : ∀ x, |f x| ≤ M ∧ |f' x| ≤ M ∧ |f'' x| ≤ M) :
    let U w := (x w).1 α+s α
    ‖∫ w, (cut T (x w) : ℂ)*Complex.exp ((t*(x w).2-b*U w : ℝ)*Complex.I)*((U w*f (U w)-v*f' (U w) : ℝ) : ℂ) ∂P‖ ≤
      M*(4*((1+|b|)^2*(1+|t|)^2)*δ) := by
  intro U
  let e (u : ℝ) := Complex.exp ((-b*u : ℝ)*Complex.I)
  have ne (u) : ‖e u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have de (u) : HasDerivAt e (-(Complex.I*b)*e u) u := by
    have : HasDerivAt (fun u : ℝ => -b*u) (-b) u := by simpa using (hasDerivAt_id' u).const_mul (-b)
    exact ((this.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by simp only [e]; push_cast; ring)
  let g (u : ℝ) := (f u : ℂ)*e u
  let g' (u : ℝ) := (f' u-Complex.I*b*f u)*e u
  have dg (u) : HasDerivAt g (g' u) u := ((d1 u).ofReal_comp.fun_mul (de u)).congr_deriv (by simp only [g']; ring)
  have dg' (u) : HasDerivAt g' ((f'' u-2*(Complex.I*b*f' u)+(Complex.I*b)^2*f u)*e u) u :=
    (((d2 u).ofReal_comp.fun_sub ((d1 u).ofReal_comp.const_mul _)).fun_mul (de u)).congr_deriv (by ring)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bd 0).1
  have nr (y : ℝ) : ‖(y:ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have b0 := abs_nonneg b
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (d2 x).continuousAt
  have tg : Tame g ((1+|b|)^2*M) := by
    refine tame_of_deriv dg dg' (by fun_prop) (fun u => ?_) (fun u => ?_) fun u => ?_ <;>
      obtain ⟨p0, p1, p2⟩ := bd u <;> rw [norm_mul, ne, mul_one]
    · rw [nr]; linarith [mul_nonneg b0 M0, mul_nonneg (sq_nonneg |b|) M0, show (1+|b|)^2*M = M+2*(|b| *M)+|b|^2*M by ring]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, nr, nr, nr]
      linarith [mul_le_mul_of_nonneg_left p0 b0, mul_nonneg b0 M0, mul_nonneg (sq_nonneg |b|) M0,
        show (1+|b|)^2*M = M+2*(|b| *M)+|b|^2*M by ring]
    · refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, nr, Complex.norm_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left p1 b0, mul_le_mul_of_nonneg_left p0 (sq_nonneg |b|)]
  let φ : Pt ι → ℂ := fun y => g (crd α y+s α)*wave 0 t 0 y
  have tw : Tame (wave (0 : ι → ℝ) t 0) ((1+|t|)^2) := by simpa using wave_tame (0 : ι → ℝ) t 0
  have t1 : Tame φ (4*((1+|b|)^2*M*(1+|t|)^2)) := by
    simpa using (tg.comp (crd α) (s α) (crd_norm α) le_rfl).mul tw
  have dφ (y u : Pt ι) : fderiv ℝ φ y u =
      (u.1 α*g' (crd α y+s α)+Complex.I*(t*u.2)*g (crd α y+s α))*wave 0 t 0 y := by
    have a := affine_fderiv (crd α) (s α) y u (dg _)
    have w := (tw.smooth.differentiable (by norm_num) y).hasFDerivAt
    rw [show fderiv ℝ φ y = _ from (a.1.fun_mul w).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, a.2, wave_deriv]
    simp [crd]; ring
  have key := h φ _ t1 (fun β hβ y => by
    have : α ≠ β := fun e => hβ (by rwa [← e])
    simp [dφ, dir, this]) α hα
  refine (le_of_eq (congrArg norm ?_)).trans (key.trans_eq (by ring))
  rw [← FiniteMean.sum, ← integral_const_mul, ← integral_const_mul, ← FiniteMean.add, ← FiniteMean.sub]
  congr 1; funext w
  have s1 : ∑ β, (cut T (x w) : ℂ)*fderiv ℝ φ (x w) (dir β) = cut T (x w)*(g' (U w)*wave 0 t 0 (x w)) := by
    rw [← Finset.mul_sum, Finset.sum_eq_single α (fun β _ hβ => by
      simp [dφ, dir, hβ.symm]) (by simp), dφ]
    simp [dir, crd, U]
  have s2 : Complex.exp ((t*(x w).2-b*U w : ℝ)*Complex.I) = e (U w)*wave 0 t 0 (x w) := by
    simp only [e, wave, phase_apply, ← Complex.exp_add]; congr 1; simp; ring
  have hb' : (v:ℂ)*b = ρ*t := by exact_mod_cast congrArg Complex.ofReal hb
  rw [s1, s2, dφ]
  simp only [φ, g, g', show crd α (x w)+s α = U w from rfl, scoreDir, Pi.zero_apply]
  have hU : ((x w).1 α : ℂ)+s α = U w := by simp only [U]; push_cast; rfl
  push_cast
  linear_combination (-(cut T (x w) : ℂ)*f (U w)*e (U w)*wave 0 t 0 (x w))*hU+
    (-(cut T (x w) : ℂ)*e (U w)*wave 0 t 0 (x w)*Complex.I*f (U w))*hb'

end

end SparseEdge.MicroLaw.Rate
