module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Gauss.Block
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section


/-! # A smooth function which describes a test after adding indices

The increment `incr` of the count contains the inverse of `swap` + v₁, which is smooth in v₁ only near zero.
`local_test` replaces F(r + `incs` v)-F(r) by a function Φ of the count r and the weighted forms v which is smooth
with compact support and agrees with it whenever v is small. `taylor_line` is Taylor's theorem along a segment, and
`iter_bound` bounds the derivatives of a smooth function with compact support. -/
open Matrix Finset Set Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

section taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ}

/-- The homogeneous Taylor term of degree i. -/
def term (Φ : E → ℝ) (i : ℕ) (x v : E) : ℝ := (i ! : ℝ)⁻¹*iteratedFDeriv ℝ i Φ x (fun _ => v)

/-- The Taylor term is homogeneous. -/
lemma term_smul (i : ℕ) (x v : E) (t : ℝ) : term Φ i x (t • v) = term Φ i x v*t^i := by
  unfold term
  have := (iteratedFDeriv ℝ i Φ x).map_smul_univ (fun _ => t) (fun _ => v)
  simp only [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [this]; ring

/-- The Taylor term of degree zero. -/
lemma term_zero (x v : E) : term Φ 0 x v = Φ x := by simp [term]

/-- A bound of the Taylor term by the derivative. -/
lemma form_le {i : ℕ} {C : ℝ} {x : E} (h : ‖iteratedFDeriv ℝ i Φ x‖ ≤ C) (v : E) :
    |term Φ i x v| ≤ C*‖v‖^i := by
  unfold term
  have a := (iteratedFDeriv ℝ i Φ x).le_opNorm (fun _ => v)
  simp only [prod_const, card_univ, Fintype.card_fin] at a
  have b : (i ! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i ! : ℝ)⁻¹)]
  have c := mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg v) i)
  rw [Real.norm_eq_abs] at a
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (a.trans c)

/-- The Taylor term is continuous. -/
lemma term_continuous (h : ContDiff ℝ ∞ Φ) (i : ℕ) : Continuous fun p : E × E => term Φ i p.1 p.2 := by
  have c := h.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
  have : Continuous fun p : E × E => iteratedFDeriv ℝ i Φ p.1 (fun _ => p.2) :=
    (c.comp continuous_fst).eval (continuous_pi fun _ => continuous_snd)
  exact continuous_const.mul this

/-- The derivatives along a line. -/
lemma iterated_line (h : ContDiff ℝ ∞ Φ) (i : ℕ) (x v : E) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => Φ (x+s • v)) t = iteratedFDeriv ℝ i Φ (x+t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have e : (fun s : ℝ => Φ (x+s • v)) = (fun y => Φ (x+y)) ∘ L := by ext s; simp [L]
  have h' : ContDiff ℝ ∞ fun y => Φ (x+y) := h.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, e, L.iteratedFDeriv_comp_right h' t (i := i) (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp [L]

/-- **Taylor's theorem along a segment.** -/
lemma taylor_line (h : ContDiff ℝ ∞ Φ) (N : ℕ) {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ (N+1) Φ x‖ ≤ C) (x v : E) :
    |Φ (x+v)-∑ i ∈ range (N+1), term Φ i x v| ≤ C*‖v‖^(N+1) := by
  let f : ℝ → ℝ := fun s => Φ (x+s • v)
  have hf : ContDiff ℝ ∞ f := h.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have ud : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have ew : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, iteratedDerivWithin i f (Icc 0 1) t
      = iteratedFDeriv ℝ i Φ (x+t • v) (fun _ => v) := fun i t ht => by
    rw [iteratedDerivWithin_eq_iteratedDeriv ud ((hf.of_le (by exact_mod_cast le_top)).contDiffAt) ht]
    exact iterated_line h i x v t
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  have := taylor_mean_remainder_bound (f := f) (a := 0) (b := 1) (C := C*‖v‖^(N+1)) (x := 1) (n := N)
    (hf.of_le (by exact_mod_cast le_top)).contDiffOn (right_mem_Icc.2 zero_le_one) (fun t ht => by
      rw [ew _ t ht]
      have a := (iteratedFDeriv ℝ (N+1) Φ (x+t • v)).le_opNorm (fun _ => v)
      simp only [prod_const, card_univ, Fintype.card_fin] at a
      exact a.trans (by gcongr; exact hC _))
  rw [taylor_within_apply] at this
  simp only [sub_zero, one_pow, mul_one, Real.norm_eq_abs] at this
  have e : ∀ i, ((i ! : ℝ)⁻¹) • iteratedDerivWithin i f (Icc 0 1) 0 = term Φ i x v := fun i => by
    rw [ew _ 0 (left_mem_Icc.2 zero_le_one), zero_smul, add_zero]; rfl
  simp only [e] at this
  simp only [f, one_smul] at this
  refine this.trans (div_le_self (by positivity) ?_)
  exact_mod_cast N.factorial_pos

/-- The derivatives of a smooth function with compact support are bounded. -/
lemma iter_bound (hF : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hF.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hs.iteratedFDeriv i)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

end taylor

section test
variable {m J : Type*} [Fintype m] [DecidableEq m] [Fintype J]

/-- The swap matrix. -/
abbrev swap (m : Type*) [DecidableEq m] : Matrix (m ⊕ m) (m ⊕ m) ℂ := herm 1

/-- The swap matrix is its own inverse. -/
lemma swap_mul : swap m*swap m = 1 := by
  simp [herm, fromBlocks_multiply, ← fromBlocks_one]

/-- The weighted forms at all widths. -/
abbrev Forms (m J : Type*) := J → Matrix (m ⊕ m) (m ⊕ m) ℂ × Matrix (m ⊕ m) (m ⊕ m) ℂ

/-- The increments of all counts. -/
def incs (η : J → ℝ) (v : Forms m J) : J → ℝ := fun j => incr (η j) (v j).1 (v j).2

/-- Forms of size zero give no increment. -/
lemma incs_zero (η : J → ℝ) : incs η (0 : Forms m J) = 0 := by
  ext j; simp [incs, incr]

/-- The function e/2·Im tr(A⁻¹B) is smooth where A is invertible. -/
lemma smooth_inverse {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] (e : ℝ)
    {A B : E → Matrix ι ι ℂ} {x : E} (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) (h : IsUnit (A x)) :
    ContDiffAt ℝ ∞ (fun y => e/2*((A y)⁻¹*B y).trace.im) x := by
  obtain ⟨u, hu⟩ := h
  have r : ContDiffAt ℝ ∞ (Ring.inverse : Matrix ι ι ℂ → _) (A x) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
  let T : Matrix ι ι ℂ →ₗ[ℝ] ℝ := Complex.imLm.comp ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ)
  simp only [nonsing_inv_eq_ringInverse]
  exact (T.toContinuousLinearMap.contDiff.contDiffAt.comp x ((r.comp x hA).mul hB)).const_smul (e/2)

/-- The increments are smooth near zero, since units form an open set. -/
lemma incs_smooth (η : J → ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : Forms m J, ‖v‖ < ρ → ContDiffAt ℝ ∞ (incs η) v := by
  have c : ∀ j, ContDiff ℝ ∞ fun v : Forms m J => swap m+(v j).1 := fun j =>
    contDiff_const.add (contDiff_fst.comp (contDiff_apply ℝ _ j))
  have u : ∀ᶠ v : Forms m J in 𝓝 0, ∀ j, IsUnit (swap m+(v j).1) := eventually_all.2 fun j =>
    (c j).continuous.continuousAt.eventually (Units.isOpen.mem_nhds (by
      simpa using IsUnit.of_mul_eq_one (swap m) swap_mul))
  obtain ⟨ρ, ρ0, h⟩ := Metric.eventually_nhds_iff.1 u
  exact ⟨ρ, ρ0, fun v hv => contDiffAt_pi.2 fun j => smooth_inverse (η j) (c j).contDiffAt
    (contDiff_snd.comp (contDiff_apply ℝ _ j)).contDiffAt (h (by rwa [dist_zero_right]) j)⟩

/-- The test as a function of the count and the weighted forms, for small forms. -/
theorem local_test (η : J → ℝ) {F : (J → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ (ρ : ℝ) (Φ : (J → ℝ) × Forms m J → ℝ), 0 < ρ ∧ ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r := by
  obtain ⟨ρ, ρ0, hρ⟩ := incs_smooth (m := m) η
  let χ : ContDiffBump (0 : Forms m J) := ⟨ρ/4, ρ/2, by positivity, by linarith⟩
  let g : Forms m J → J → ℝ := fun v => χ v • incs η v
  have zero : ∀ v, ρ/2 < ‖v‖ → χ v = 0 := fun v hv => χ.zero_of_le_dist (by
    rw [dist_zero_right]; exact hv.le)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun v => by
    by_cases h : ‖v‖ < ρ
    · exact χ.contDiffAt.smul (hρ v h)
    · refine (contDiffAt_const (c := (0 : J → ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ w : Forms m J in 𝓝 v, ρ/2 < ‖w‖ :=
        continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
      exact this.mono fun w hw => by simp only [g, zero w hw, zero_smul]
  have gs : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support gs
  obtain ⟨K, hK⟩ := hs.isBounded.exists_norm_le
  have out : ∀ r : J → ℝ, K < ‖r‖ → F r = 0 := fun r hr => by
    by_contra h; exact absurd (hK r (subset_tsupport F h)) (not_le.2 hr)
  refine ⟨ρ/4, fun p => F (p.1+g p.2)-F p.1, by positivity, ?_, ?_, fun r v hv => ?_⟩
  · exact (hF.comp (contDiff_fst.add (hg.comp contDiff_snd))).sub (hF.comp contDiff_fst)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : (J → ℝ) × Forms m J) (max (K+B) (ρ/2)))
      fun p hp => ?_
    rw [mem_closedBall_zero_iff, not_le, max_lt_iff] at hp
    by_cases h : ρ/2 < ‖p.2‖
    · simp only [g, zero _ h, zero_smul, add_zero, sub_self]
    · have : K+B < ‖p.1‖ := by
        rw [Prod.norm_def] at hp
        rcases le_total ‖p.1‖ ‖p.2‖ with w | w
        · rw [max_eq_right w] at hp; exact absurd hp.2 h
        · rw [max_eq_left w] at hp; exact hp.1
      have b0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      have t := norm_sub_norm_le p.1 (-g p.2)
      rw [norm_neg, sub_neg_eq_add] at t
      rw [out _ (by linarith [hB p.2]), out _ (by linarith), sub_zero]
  · have : χ v = 1 := χ.one_of_mem_closedBall (by simpa using hv)
    simp only [g, this, one_smul]

end test

end SparseEdge.MicroLaw
