module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import SparseEdge.Entrance.Cubic
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Test functions for the refined identity

The tests live in the coordinates (V, S). S is the score. V belongs to one shift and one width √k T n^(-3/4): there
the smooth count `reg` is close to kT, and V = T(reg/(kT) - 1). The primary widths are k = 1, 2, 3 and the auxiliary
ones k/2 (`Entrance/Sparse`). `Tame φ M` bounds φ and its
derivatives of order one and two by M, a number which does not depend on T. There are three tests:

* the cutoff `cut`, a product over all widths, primary and auxiliary, whose derivatives are O(1/T)
  (`cut_tame`),
* the waves exp(i(∑ ξ_β V_β+tS+b)) (`wave_tame`),
* the smooth sign of one coordinate (`tame_sign`). -/
open Topology Set Filter
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Drift

variable {ι : Type*} [Fintype ι]

/-- The coordinates (V, S). -/
abbrev Pt (ι : Type*) := (ι → ℝ) × ℝ

/-- A C² test whose derivatives of order at most two are bounded by M. -/
structure Tame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℂ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  bound : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M

section general
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : E → ℂ} {M N : ℝ}

/-- The bound for the value. -/
lemma Tame.val (h : Tame φ M) (x : E) : ‖φ x‖ ≤ M := by
  simpa using h.bound 0 (by norm_num) x

lemma Tame.nonneg (h : Tame φ M) : 0 ≤ M := (norm_nonneg _).trans (h.val 0)

/-- The bound for the derivative. -/
lemma Tame.deriv (h : Tame φ M) (x : E) : ‖fderiv ℝ φ x‖ ≤ M := by
  have := h.bound 1 (by norm_num) x
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

/-- The bound for the second derivative. -/
lemma Tame.deriv2 (h : Tame φ M) (x : E) : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M := by
  have := h.bound 2 (by norm_num) x
  rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

lemma Tame.mono (h : Tame φ M) (l : M ≤ N) : Tame φ N := ⟨h.smooth, fun i hi x => (h.bound i hi x).trans l⟩

/-- Products of tame tests are tame. -/
lemma Tame.mul (h : Tame φ M) (g : Tame ψ N) : Tame (fun x => φ x*ψ x) (4*(M*N)) := by
  refine ⟨h.smooth.mul g.smooth, fun i hi x => ?_⟩
  have p := mul_nonneg h.nonneg g.nonneg
  refine (norm_iteratedFDeriv_mul_le h.smooth g.smooth x (by exact_mod_cast hi)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)*(M*N) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h.bound _ (by omega) _) (g.bound _ (by omega) _)
        (norm_nonneg _) h.nonneg) (by positivity)
    _ = 2^i*(M*N) := by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ p
      calc (2:ℝ)^i ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hi
        _ = 4 := by norm_num

/-- A scalar function of an affine form with norm at most ℓ. -/
lemma Tame.comp {f : ℝ → ℂ} (h : Tame f M) (L : E →L[ℝ] ℝ) (b : ℝ) {ℓ : ℝ} (hl : ‖L‖ ≤ ℓ) (h1 : 1 ≤ ℓ) :
    Tame (fun x => f (L x+b)) (M*ℓ^2) := by
  have s : ContDiff ℝ 2 (fun x : ℝ => f (x+b)) := h.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨s.comp L.contDiff, fun i hi x => ?_⟩
  have e : iteratedFDeriv ℝ i (fun x => f (L x+b)) x =
      (iteratedFDeriv ℝ i (fun x : ℝ => f (x+b)) (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right s x (by exact_mod_cast hi)
  rw [e, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul (h.bound i hi _) ?_ (by positivity) h.nonneg
  exact (pow_le_pow_left₀ (norm_nonneg _) hl i).trans (pow_le_pow_right₀ h1 hi)

end general

/-- Bounds for a scalar test from two explicit derivatives. -/
lemma tame_of_deriv {f f' f'' : ℝ → ℂ} {M : ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'')
    (b0 : ∀ x, ‖f x‖ ≤ M) (b1 : ∀ x, ‖f' x‖ ≤ M) (b2 : ∀ x, ‖f'' x‖ ≤ M) : Tame f M := by
  have e1 : deriv f = f' := funext fun x => (h1 x).deriv
  have e2 : deriv f' = f'' := funext fun x => (h2 x).deriv
  have c1 : ContDiff ℝ 1 f' := contDiff_one_iff_deriv.mpr
    ⟨fun x => (h2 x).differentiableAt, by rwa [e2]⟩
  have c2 : ContDiff ℝ 2 f := by
    rw [show (2:ℕ∞ω) = 1+1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x => (h1 x).differentiableAt, by simp, by rwa [e1]⟩
  refine ⟨c2, fun i hi x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases i
  · simpa using b0 x
  · rw [iteratedDeriv_one, e1]; exact b1 x
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e1, e2]; exact b2 x

/-- The smooth sign is a tame test. It is sin θ with θ = arctan x, so its derivatives are cos³θ and
-3 cos⁴θ sin θ. -/
lemma tame_sign : Tame (fun x => (signTest x : ℂ)) 3 := by
  have d (x : ℝ) : HasDerivAt Real.arctan (Real.cos (Real.arctan x)^2) x := by
    rw [Real.cos_sq_arctan]; exact Real.hasDerivAt_arctan x
  have e : signTest = fun x => Real.sin (Real.arctan x) := funext fun x => (Real.sin_arctan x).symm
  have d1 (x : ℝ) : HasDerivAt signTest (Real.cos (Real.arctan x)^3) x := by
    rw [e]; exact (d x).sin.congr_deriv (by ring)
  have d2 (x : ℝ) : HasDerivAt (fun x => Real.cos (Real.arctan x)^3)
      (-(3*Real.cos (Real.arctan x)^4*Real.sin (Real.arctan x))) x :=
    ((d x).cos.fun_pow 3).congr_deriv (by push_cast; ring)
  have c (x : ℝ) := Real.abs_cos_le_one (Real.arctan x)
  refine tame_of_deriv (fun x => (d1 x).ofReal_comp) (fun x => (d2 x).ofReal_comp) (by fun_prop) ?_ ?_ ?_ <;>
    intro x <;> rw [Complex.norm_real, Real.norm_eq_abs]
  · exact (sign_bounds x).1.trans (by norm_num)
  · rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) (c x)).trans (by norm_num)
  · rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have := mul_le_mul (pow_le_one₀ (abs_nonneg _) (c x) (n := 4)) (Real.abs_sin_le_one (Real.arctan x))
      (abs_nonneg _) zero_le_one
    linarith

/-- So is the wave of one variable. -/
lemma tame_phase : Tame (fun x : ℝ => Complex.exp (x*Complex.I)) 1 := by
  have d (x : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (x*Complex.I)) (Complex.I*Complex.exp (x*Complex.I)) x := by
    convert ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp using 1
    push_cast; ring
  refine tame_of_deriv d (fun x => (d x).const_mul _) (by fun_prop) ?_ ?_ ?_ <;>
    intro x <;> simp [Complex.norm_exp_ofReal_mul_I]

/-! ### Waves -/

/-- Coordinate α as a linear functional. -/
def crd (α : ι) : Pt ι →L[ℝ] ℝ := (ContinuousLinearMap.proj α).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)

lemma crd_norm (α : ι) : ‖crd α‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (norm_le_pi_norm x.1 α).trans (norm_fst_le x)

/-- The linear form y ↦ ∑ ξ_β y_β+t s. -/
def phase (ξ : ι → ℝ) (t : ℝ) : Pt ι →L[ℝ] ℝ := ∑ β, ξ β • crd β+t • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ

@[simp] lemma phase_apply (ξ : ι → ℝ) (t : ℝ) (y : Pt ι) : phase ξ t y = ∑ β, ξ β*y.1 β+t*y.2 := by
  simp [phase, crd]

/-- The wave exp(i(∑ ξ_β y_β+t s+b)). -/
def wave (ξ : ι → ℝ) (t b : ℝ) (y : Pt ι) : ℂ := Complex.exp ((phase ξ t y+b : ℝ)*Complex.I)

lemma wave_norm (ξ : ι → ℝ) (t b : ℝ) (y : Pt ι) : ‖wave ξ t b y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_tame (ξ : ι → ℝ) (t b : ℝ) : Tame (wave ξ t b) ((1+∑ β, |ξ β|+|t|)^2) := by
  have hL : ‖phase ξ t‖ ≤ ∑ β, |ξ β|+|t| := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
    · refine Finset.sum_le_sum fun β _ => ?_
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (crd_norm β)
    · rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)
  have := tame_phase.comp (phase ξ t) b (hL.trans (le_add_of_nonneg_left zero_le_one))
    (le_add_of_nonneg_right ((norm_nonneg _).trans hL))
  rwa [one_mul, ← add_assoc] at this

lemma wave_deriv (ξ : ι → ℝ) (t b : ℝ) (y u : Pt ι) :
    fderiv ℝ (wave ξ t b) y u = Complex.I*(∑ β, ξ β*u.1 β+t*u.2 : ℝ)*wave ξ t b y := by
  have d := ((Complex.ofRealCLM.hasFDerivAt.comp y ((phase ξ t).hasFDerivAt.add_const b)).mul_const
    Complex.I).cexp
  have e : wave ξ t b = fun y => Complex.exp ((Complex.ofRealCLM ∘ fun y => phase ξ t y+b) y*Complex.I) := rfl
  rw [e, d.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, phase_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  ring

/-! ### The cutoff -/

/-- One on [1/2,2], zero outside [1/4,9/4]. -/
def gate : ContDiffBump (5/4:ℝ) := ⟨3/4, 1, by norm_num, by norm_num⟩

lemma gate_one {x : ℝ} (h : 1/2 ≤ x) (h' : x ≤ 2) : gate x = 1 :=
  gate.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; change -(3/4) ≤ _ ∧ _ ≤ (3/4:ℝ)
    constructor <;> linarith)

lemma gate_box {x : ℝ} (h : gate x ≠ 0) : 1/4 ≤ x ∧ x ≤ 4 := by
  by_contra c
  refine h (gate.zero_of_le_dist ?_)
  change (1:ℝ) ≤ dist x (5/4)
  rw [Real.dist_eq, le_abs]
  by_contra! n
  exact c ⟨by linarith [n.2], by linarith [n.1]⟩

/-- A smooth function of compact support is a tame test. -/
lemma tame_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} (s : ContDiff ℝ 2 f)
    (c : HasCompactSupport f) : ∃ M : ℝ, 1 ≤ M ∧ Tame f M := by
  have b (i : Fin 3) := (s.continuous_iteratedFDeriv (m := i) (by
    exact_mod_cast Nat.lt_succ_iff.1 i.2)).bounded_above_of_compact_support (c.iteratedFDeriv i)
  choose C hC using b
  exact ⟨max 1 (max (C 0) (max (C 1) (C 2))), le_max_left _ _, s, fun i hi x => by
    refine (hC ⟨i, by omega⟩ x).trans ?_
    interval_cases i <;> simp⟩

/-- Product over all coordinates of a gate for 1+V/T. -/
def cut (T : ℝ) (x : Pt ι) : ℝ := ∏ α, gate (ratio T (x.1 α))

/-- The cutoff takes values in [0, 1]. -/
lemma cut_mem (T : ℝ) (x : Pt ι) : cut T x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => gate.nonneg,
    Finset.prod_le_one₀ (fun _ _ => gate.nonneg) fun _ _ => gate.le_one⟩

/-- On the support of the cutoff every coordinate is of order T. -/
lemma cut_box {T : ℝ} {x : Pt ι} (h : cut T x ≠ 0) (α : ι) :
    1/4 ≤ ratio T (x.1 α) ∧ ratio T (x.1 α) ≤ 4 :=
  gate_box (Finset.prod_ne_zero_iff.mp h α (Finset.mem_univ α))

/-- The cutoff is 1 on the inner box. -/
lemma cut_one {T : ℝ} {x : Pt ι} (h : ∀ α, 1/2 ≤ ratio T (x.1 α) ∧ ratio T (x.1 α) ≤ 2) : cut T x = 1 :=
  Finset.prod_eq_one fun α _ => gate_one (h α).1 (h α).2

/-- The cutoff is a smooth function of compact support in V/T. So it is tame and its derivatives are
O(1/T). -/
lemma cut_tame (ι : Type*) [Fintype ι] : ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, 1 ≤ T →
    Tame (fun x : Pt ι => (cut T x : ℂ)) K ∧ ∀ x : Pt ι, ‖fderiv ℝ (fun x => (cut T x : ℂ)) x‖ ≤ K/T := by
  let f : (ι → ℝ) → ℂ := fun v => ((∏ α, gate (1+v α) : ℝ) : ℂ)
  have s : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp
    (contDiff_prod fun α _ => gate.contDiff.comp (by fun_prop))
  have c : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_Icc (a := (-3/4:ℝ)) (b := 3)) ?_
    intro v hv
    by_contra h
    refine hv fun α _ => ?_
    have := gate_box (Finset.prod_ne_zero_iff.1 (fun z => h (congrArg Complex.ofReal z)) α (Finset.mem_univ α))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨K, K1, hK⟩ := tame_of_compact s c
  refine ⟨K, K1, fun T hT => ?_⟩
  have T0 : 0 < T := by linarith
  let A : Pt ι →L[ℝ] ι → ℝ := T⁻¹ • ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ
  have nA : ‖A‖ ≤ T⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ..)
  have e : (fun x : Pt ι => (cut T x : ℂ)) = f ∘ A := by
    funext x; simp [cut, f, A, ratio, div_eq_inv_mul]
  have key (i : ℕ) (hi : i ≤ 2) (x : Pt ι) : ‖iteratedFDeriv ℝ i (f ∘ A) x‖ ≤ K*(T⁻¹)^i := by
    rw [A.iteratedFDeriv_comp_right s x (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hK.bound i hi _) (pow_le_pow_left₀ (norm_nonneg _) nA i) (by positivity) (by linarith)
  rw [e]
  refine ⟨⟨s.comp A.contDiff, fun i hi x => (key i hi x).trans ?_⟩, fun x => ?_⟩
  · exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hT))
  · have := key 1 (by norm_num) x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, pow_one, ← div_eq_mul_inv] at this

/-- The modulus of a truncated wave is the cutoff. -/
lemma cut_wave_norm {T : ℝ} {ξ : ι → ℝ} {t b : ℝ} (y : Pt ι) : ‖(cut T y : ℂ)*wave ξ t b y‖ = cut T y := by
  rw [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (cut_mem T y).1]

lemma cut_wave_deriv {T : ℝ} (hc : ContDiff ℝ 2 fun y : Pt ι => (cut T y : ℂ)) (ξ : ι → ℝ) (t b : ℝ)
    (y u : Pt ι) :
    fderiv ℝ (fun y => (cut T y : ℂ)*wave ξ t b y) y u =
      Complex.I*(∑ β, ξ β*u.1 β+t*u.2 : ℝ)*((cut T y : ℂ)*wave ξ t b y)+
        fderiv ℝ (fun y => (cut T y : ℂ)) y u*wave ξ t b y := by
  rw [fderiv_fun_mul (hc.differentiable (by norm_num) y)
    ((wave_tame ξ t b).smooth.differentiable (by norm_num) y)]
  simp only [add_apply, smul_apply, smul_eq_mul, wave_deriv]
  ring

end SparseEdge.MicroLaw.Drift
