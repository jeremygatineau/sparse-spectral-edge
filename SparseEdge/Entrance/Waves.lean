module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import SparseEdge.Entrance.Tests
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # From the refined identity to the equation for waves

`Identity` collects what the balance gives at one size: the refined
identity, the crude bound for its covariance functional Om α β, and the value of this
functional on tests of the primary coordinates. `Identity.waves` is the consequence for the law of
the traces: with U_α = V_α+o_α+ck_α and the cutoff χ, every wave e in the primary coordinates and
the score satisfies

    E χ U_α e = i (v ∑ ξ_β+ρt) E χ e + O(e+D/T).

The factor D/T has two sources, the derivatives of the cutoff and the cubic terms of the refined identity. For the
latter the first moment of V_α is needed. It follows from the refined identity with the crude bound, tested with the
sign of V_α (`Identity.sign`). -/
open MeasureTheory Topology Set Filter
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Drift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

/-- The direction of coordinate β. -/
def dir (β : ι) : Pt ι := (Pi.single β 1, 0)
/-- The direction of the score. -/
def scoreDir : Pt ι := (0,1)

lemma dir_norm (β : ι) : ‖dir β‖ ≤ 1 := by
  simp [dir, Prod.norm_def, Pi.norm_single]

omit [DecidableEq ι] in
lemma scoreDir_norm : ‖(scoreDir : Pt ι)‖ ≤ 1 := by simp [scoreDir, Prod.norm_def]

/-- A test vanishes unless every coordinate satisfies 1/4 ≤ 1+V/T ≤ 4. -/
def Boxed (T : ℝ) (g : Pt ι → ℂ) : Prop :=
  ∀ x, g x ≠ 0 → ∀ α, 1/4 ≤ ratio T (x.1 α) ∧ ratio T (x.1 α) ≤ 4

/-- The refined identity, the crude bound and the covariance at one size. Here k are the squared widths, o the offsets,
`prim` the primary indices, e the refined error and D the crude logarithmic loss. -/
structure Identity (P : Measure Ω) (x : Ω → Pt ι) (k o : ι → ℝ) (prim : ι → Prop) (T c v ρ e D : ℝ)
    (Om : ι → ι → (Pt ι → ℂ) → ℂ) : Prop where
  add : ∀ α β f g, Om α β (fun y => f y+g y) = Om α β f+Om α β g
  ten : ∀ α φ M, Tame φ M → Boxed T φ →
    ‖(∫ w, (cubic T (o α) (c*k α) ((x w).1 α) : ℂ)*φ (x w) ∂P) + (∑ β, Om α β fun y => fderiv ℝ φ y (dir β))
      + ρ*∫ w, (ratio T ((x w).1 α) : ℂ)*fderiv ℝ φ (x w) scoreDir ∂P‖ ≤ M*e
  crude : ∀ α β g M, (∀ y, ‖g y‖ ≤ M) → Boxed T g → ‖Om α β g‖ ≤ D*M
  cov : ∀ α β g M, prim α → prim β → ContDiff ℝ 1 g → (∀ y, ‖g y‖ ≤ M*cut T y) →
    (∀ y, ‖fderiv ℝ g y‖ ≤ M) → ‖Om α β g-v*∫ w, g (x w) ∂P‖ ≤ M*e

variable {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {k o : ι → ℝ} {prim : ι → Prop}
  {T c v ρ e D : ℝ} {Om : ι → ι → (Pt ι → ℂ) → ℂ}

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
/-- The covariance term is additive, so it vanishes at 0. -/
lemma Identity.zero (h : Identity P x k o prim T c v ρ e D Om) (α β : ι) : Om α β (fun _ => 0) = 0 := by
  have := h.add α β (fun _ => 0) (fun _ => 0)
  simpa using this

omit [DecidableEq ι] in
lemma boxed_cut (T : ℝ) (φ : Pt ι → ℂ) : Boxed T fun y => (cut T y : ℂ)*φ y := fun y hy α =>
  cut_box (fun h => hy (by simp [h])) α

omit [DecidableEq ι] in
/-- The cutoff is stationary at each of its zeros. -/
lemma cut_deriv_zero {T : ℝ} (hc : ContDiff ℝ 2 fun y : Pt ι => (cut T y : ℂ)) {y : Pt ι} (h : cut T y = 0) :
    fderiv ℝ (fun y => (cut T y : ℂ)) y = 0 := by
  have r : ContDiff ℝ 2 (cut T : Pt ι → ℝ) := by
    simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hc
  have m : IsLocalMin (cut T) y := Filter.Eventually.of_forall fun z => by
    change cut T y ≤ cut T z
    rw [h]; exact (cut_mem T z).1
  have d := (Complex.ofRealCLM.hasFDerivAt (x := cut T y)).comp y
    (r.differentiable (by norm_num) y).hasFDerivAt
  have e := d.fderiv
  rw [m.fderiv_eq_zero, ContinuousLinearMap.comp_zero] at e
  exact e

omit [DecidableEq ι] in
/-- A test which does not depend on the score. -/
lemma score_free {f : Pt ι → ℂ} (hf : ContDiff ℝ 2 f) (h : ∀ v s s', f (v, s) = f (v, s')) (y : Pt ι) :
    fderiv ℝ f y scoreDir = 0 := by
  rw [← (hf.differentiable (by norm_num) y).lineDeriv_eq_fderiv, lineDeriv]
  have : (fun t : ℝ => f (y+t • (scoreDir : Pt ι))) = fun _ => f y := by
    funext t; rw [show y+t • (scoreDir : Pt ι) = (y.1, y.2+t) by ext <;> simp [scoreDir]]; exact h _ _ _
  rw [this, deriv_const]

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
/-- The crude test with the sign of one coordinate. -/
lemma Identity.sign (h : Identity P x k o prim T c v ρ e D Om) {K : ℝ}
    (tc : Tame (fun y : Pt ι => (cut T y : ℂ)) K) (α : ι) :
    |∫ w, cut T (x w)*signTest ((x w).1 α)*cubic T (o α) (c*k α) ((x w).1 α) ∂P| ≤
      12*K*(e+Fintype.card ι*D) := by
  have ts : Tame (fun y : Pt ι => (signTest (y.1 α) : ℂ)) 3 := by
    simpa [crd] using tame_sign.comp (crd α) 0 (crd_norm α) le_rfl
  let ψ : Pt ι → ℂ := fun y => (cut T y : ℂ)*signTest (y.1 α)
  have tψ : Tame ψ (4*(K*3)) := tc.mul ts
  have q := h.ten α ψ _ tψ (boxed_cut T _)
  have score := score_free tψ.smooth fun v s s' => by simp [ψ, cut]
  simp only [score, mul_zero, integral_zero, add_zero] at q
  have b (β : ι) : ‖Om α β fun y => fderiv ℝ ψ y (dir β)‖ ≤ D*(4*(K*3)) := by
    refine h.crude α β _ _ (fun y => ((fderiv ℝ ψ y).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (dir_norm β)).trans (tψ.deriv y))) fun y hy γ => ?_
    refine cut_box (fun z => hy ?_) γ
    have f := fderiv_fun_mul (tc.smooth.differentiable (by norm_num) y)
      (ts.smooth.differentiable (by norm_num) y)
    change fderiv ℝ (fun y : Pt ι => (cut T y : ℂ)*signTest (y.1 α)) y (dir β) = 0
    rw [f, cut_deriv_zero tc.smooth z, z]
    simp
  have s := (norm_sum_le Finset.univ fun β => Om α β fun y => fderiv ℝ ψ y (dir β)).trans
    (Finset.sum_le_sum fun β _ => b β)
  have t := (norm_sub_le _ _).trans (add_le_add q s)
  rw [add_sub_cancel_right] at t
  have e1 : (∫ w, (cubic T (o α) (c*k α) ((x w).1 α) : ℂ)*ψ (x w) ∂P) =
      ((∫ w, cut T (x w)*signTest ((x w).1 α)*cubic T (o α) (c*k α) ((x w).1 α) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ψ]; push_cast; ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs] at t
  refine t.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

section waves
variable {K L M : ℝ} {ξ : ι → ℝ} {t b : ℝ}

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
/-- The covariance of a primary coordinate with a wave. The derivative of the cutoff costs
D/T. -/
lemma Identity.wave_cov (h : Identity P x k o prim T c v ρ e D Om) (hT : 1 ≤ T) (he : 0 ≤ e) (hD : 0 ≤ D)
    (tc : Tame (fun y : Pt ι => (cut T y : ℂ)) K)
    (dc : ∀ y : Pt ι, ‖fderiv ℝ (fun y => (cut T y : ℂ)) y‖ ≤ K/T)
    (tψ : Tame (fun y : Pt ι => (cut T y : ℂ)*wave ξ t b y) M) (K1 : 1 ≤ K) (hM : K ≤ M) (L1 : 1 ≤ L)
    {α β : ι} (hL : |ξ β| ≤ L) (hα : prim α) (hβ : ¬ prim β → ξ β = 0) :
    ‖Om α β (fun y => fderiv ℝ (fun y : Pt ι => (cut T y : ℂ)*wave ξ t b y) y (dir β))-
      Complex.I*(v*ξ β : ℝ)*∫ w, (cut T (x w) : ℂ)*wave ξ t b (x w) ∂P‖ ≤ L*M*(e+D/T) := by
  have T0 : 0 < T := by linarith
  set ψ : Pt ι → ℂ := fun y => (cut T y : ℂ)*wave ξ t b y
  have s : (fun y => fderiv ℝ ψ y (dir β)) =
      fun y => Complex.I*ξ β*ψ y+fderiv ℝ (fun y => (cut T y : ℂ)) y (dir β)*wave ξ t b y := by
    funext y; simp [ψ, cut_wave_deriv tc.smooth, dir, Pi.single_apply]
  have two : ‖Om α β fun y => fderiv ℝ (fun y => (cut T y : ℂ)) y (dir β)*wave ξ t b y‖ ≤ D*(K/T) := by
    refine h.crude α β _ _ (fun y => ?_) fun y hy γ => cut_box (fun z => hy ?_) γ
    · rw [norm_mul, wave_norm, mul_one]
      exact ((fderiv ℝ _ y).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (dir_norm β)).trans (dc y))
    · rw [cut_deriv_zero tc.smooth z]; simp
  have one : ‖Om α β (fun y => Complex.I*ξ β*ψ y)-v*∫ w, Complex.I*ξ β*ψ (x w) ∂P‖ ≤ L*M*e := by
    by_cases p : prim β
    · have n : ‖Complex.I*(ξ β : ℂ)‖ ≤ L := by simpa using hL
      refine h.cov α β _ _ hα p (contDiff_const.mul (tψ.smooth.of_le (by norm_num)))
        (fun y => ?_) fun y => ?_
      · rw [norm_mul, cut_wave_norm]
        have := (cut_mem T y).1
        gcongr
        exact n.trans (le_mul_of_one_le_right (by linarith) (by linarith))
      · rw [fderiv_const_mul (tψ.smooth.differentiable (by norm_num) y), norm_smul]
        exact mul_le_mul n (tψ.deriv y) (norm_nonneg _) (by linarith)
    · simp only [hβ p, Complex.ofReal_zero, mul_zero, zero_mul, h.zero, integral_zero, sub_zero, norm_zero]
      have := tψ.nonneg; positivity
  rw [s, h.add, show Complex.I*(v*ξ β : ℝ)*∫ w, ψ (x w) ∂P = v*∫ w, Complex.I*ξ β*ψ (x w) ∂P by
    rw [integral_const_mul]; push_cast; ring, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add one two).trans ?_)
  have : K*(D/T) ≤ L*M*(D/T) := by gcongr; exact hM.trans (le_mul_of_one_le_left (by linarith) L1)
  linarith [mul_div_left_comm D K T]

end waves

/-- **The equation for waves**. For every primary index α the coordinate
U_α = V_α+o_α+ck_α acts on waves in the primary coordinates as i(v ∑ ξ+ρt), which does not depend
on α. -/
theorem Identity.waves (ι : Type*) [Fintype ι] [DecidableEq ι] (O B R : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {k o : ι → ℝ} {prim : ι → Prop}
      {T c v ρ e D : ℝ} {Om : ι → ι → (Pt ι → ℂ) → ℂ},
    Identity P x k o prim T c v ρ e D Om → 1 ≤ T → 0 ≤ e → e ≤ 1 → 1 ≤ D →
    (∀ α, |o α| ≤ O) → (∀ α, |c*k α| ≤ B) → ∀ {ξ : ι → ℝ} {t : ℝ} (b : ℝ),
    ∑ β, |ξ β|+|t|+|ρ*t| ≤ R → (∀ β, ¬ prim β → ξ β = 0) → ∀ {α : ι}, prim α →
    ‖∫ w, ((x w).1 α+o α+c*k α : ℝ)*((cut T (x w) : ℂ)*wave ξ t b (x w)) ∂P-
      Complex.I*(v*∑ β, ξ β+ρ*t : ℝ)*∫ w, (cut T (x w) : ℂ)*wave ξ t b (x w) ∂P‖ ≤ C*(e+D/T) := by
  classical
  obtain ⟨K, K1, hK⟩ := cut_tame ι
  let I : ℝ := Fintype.card ι
  let M := 4*(K*(1+R)^2)
  refine ⟨M+I*((1+R)*M)+(O+21*B+R)*(1+4*O+64*B+12*K*(1+I)),
    fun {Ω _ _ _ P _ x k o prim T c v ρ e D Om} h hT e0 e1 D1 ho hb ξ t b hR hξ α hα => ?_⟩
  have T0 : 0 < T := by linarith
  have I0 : 0 ≤ I := by positivity
  have O0 := (abs_nonneg _).trans (ho α)
  have B0 := (abs_nonneg _).trans (hb α)
  have ξs (β) : |ξ β| ≤ ∑ β, |ξ β| :=
    Finset.single_le_sum (f := fun β => |ξ β|) (fun β _ => abs_nonneg _) (Finset.mem_univ β)
  have r0 := abs_nonneg (ρ*t)
  have t0 := abs_nonneg t
  have R0 := (abs_nonneg _).trans (ξs α)
  have M1 : K ≤ M := by simp only [M]; nlinarith [sq_nonneg R]
  obtain ⟨tc, dc⟩ := hK T hT
  let ψ : Pt ι → ℂ := fun y => (cut T y : ℂ)*wave ξ t b y
  have tψ : Tame ψ M :=
    tc.mul ((wave_tame ξ t b).mono (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  -- the refined identity, with the derivative in the score
  have ten := h.ten α ψ _ tψ (boxed_cut T _)
  have score (w) : fderiv ℝ ψ (x w) scoreDir = Complex.I*t*ψ (x w) := by
    have z := score_free tc.smooth (fun v s s' => by simp [cut]) (x w)
    simp only [ψ, cut_wave_deriv tc.smooth, z]; simp [scoreDir]
  -- its covariance term
  have sum :
      ‖∑ β, Om α β (fun y => fderiv ℝ ψ y (dir β))-Complex.I*(v*∑ β, ξ β : ℝ)*∫ w, ψ (x w) ∂P‖ ≤
      I*((1+R)*M*(e+D/T)) := by
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => h.wave_cov (L := 1+R) hT e0 (by linarith)
      tc dc tψ K1 M1 (by linarith) (by linarith [ξs β]) hα (hξ β)).trans_eq (by simp [I]))
  -- its cubic term
  have box (w) (hw : cut T (x w) ≠ 0) : |ratio T ((x w).1 α)| ≤ 4 := by
    have := cut_box hw α; rw [abs_of_nonneg (by linarith)]; exact this.2
  have mom := first_moment P (fun w => cut_mem _ _) box T0 (h.sign tc α)
  have cub := cubic_error P (o α) (c*k α) (ρ*(Complex.I*t)) T0
    (fun w => cut_wave_norm (ξ := ξ) (t := t) (b := b) (x w)) box
  have cub' : (|o α|+21*|c*k α|+‖(ρ:ℂ)*(Complex.I*t)‖)/T*∫ w, cut T (x w)*|(x w).1 α| ∂P ≤
      (O+21*B+R)*(1+4*O+64*B+12*K*(1+I))*(D/T) := by
    have n : ‖(ρ:ℂ)*(Complex.I*t)‖ ≤ R := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, ← abs_mul]
      linarith
    have m : ∫ w, cut T (x w)*|(x w).1 α| ∂P ≤ (1+4*O+64*B+12*K*(1+I))*D := by
      have a : (1+4*O+64*B)*1 ≤ (1+4*O+64*B)*D := by gcongr
      have d : 12*K*(e+I*D) ≤ 12*K*(D+I*D) := by gcongr; linarith
      linarith [ho α, hb α]
    calc _ ≤ (O+21*B+R)/T*((1+4*O+64*B+12*K*(1+I))*D) := by
          gcongr
          · exact integral_nonneg fun w => mul_nonneg (cut_mem _ _).1 (abs_nonneg _)
          · exact div_nonneg (by linarith) T0.le
          · exact ho α
          · exact hb α
      _ = _ := by ring
  have s1 : ∫ w, (cubic T (o α) (c*k α) ((x w).1 α)+((x w).1 α+o α+c*k α) : ℝ)*ψ (x w) ∂P =
      ∫ w, (cubic T (o α) (c*k α) ((x w).1 α) : ℂ)*ψ (x w) ∂P+
        ∫ w, ((x w).1 α+o α+c*k α : ℝ)*ψ (x w) ∂P := by
    rw [← FiniteMean.add]; congr 1; funext w; push_cast; ring
  have s2 : ∫ w, (ratio T ((x w).1 α) : ℂ)*(Complex.I*t*ψ (x w)) ∂P =
      Complex.I*t*(∫ w, ψ (x w) ∂P+∫ w, ((x w).1 α/T : ℝ)*ψ (x w) ∂P) := by
    rw [← FiniteMean.add, ← integral_const_mul]; congr 1; funext w; simp only [ratio]; push_cast; ring
  simp only [score] at ten
  rw [s1] at cub
  rw [s2, ← norm_neg] at ten
  refine (le_of_eq (congrArg norm ?_)).trans
    ((norm_add₃_le.trans (add_le_add_three ten sum (cub.trans cub'))).trans ?_)
  · push_cast; ring
  have p1 : 0 ≤ M*(D/T) := mul_nonneg (by linarith) (by positivity)
  have p2 : 0 ≤ (O+21*B+R)*(1+4*O+64*B+12*K*(1+I))*e :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) e0
  linarith

end SparseEdge.MicroLaw.Drift
