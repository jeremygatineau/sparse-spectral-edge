module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import SparseEdge.Gauss.TestTaylor

@[expose] public section


/-! # The tests of the comparison

A test is a function of finitely many counts and of the score. `Flat f` says that `f` is smooth with all
derivatives bounded. `Tame F L ρ` collects what the comparison needs: derivatives up to order three bounded by
`L`, and `F = 0` as soon as one count exceeds `ρ`. By `tame_product` this holds for the product of a flat
function of the score and compactly supported smooth functions of the counts.

`Tame.terms` and `Tame.rest` transfer second-order expansions of the coordinates to `F`. They use two sizes
`x ≤ y`: the first-order term is of size `x`, the second-order term of size `xy`, the remainder of size `xy²`. -/
open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace

/-! ### Flat functions -/

section flat
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Smooth functions with bounded derivatives of all orders. -/
def Flat (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C

lemma flat_const (c : ℝ) : Flat (fun _ : E => c) := by
  refine ⟨contDiff_const, fun k => ⟨‖c‖, fun x => ?_⟩⟩
  rcases k with _ | k
  · simp
  · rw [iteratedFDeriv_const_of_ne (by simp)]; simp

/-- Smooth functions with compact support are flat. -/
lemma flat_compact {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Flat f :=
  ⟨hf, fun k => (iter_bound hf hs k).imp fun _ h => h.2⟩

/-- Products of flat functions are flat. -/
lemma Flat.mul {f g : E → ℝ} (hf : Flat f) (hg : Flat g) : Flat fun x => f x*g x := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  choose A hA using hf.2
  choose B hB using hg.2
  refine ⟨∑ i ∈ range (k+1), k.choose i*A i*B (k-i), fun x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast le_top)).trans (sum_le_sum fun i _ => ?_)
  have := hA i x
  have := hB (k-i) x
  have : 0 ≤ A i := (norm_nonneg _).trans (hA i x)
  gcongr

lemma Flat.prod {κ : Type*} (s : Finset κ) {f : κ → E → ℝ} (hf : ∀ i, Flat (f i)) :
    Flat fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flat_const (E := E) 1
  | insert a s ha ih => simp only [prod_insert ha]; exact (hf a).mul ih

lemma Flat.comp {f : E' → ℝ} (hf : Flat f) (g : E →L[ℝ] E') : Flat fun x => f (g x) := by
  refine ⟨hf.1.comp g.contDiff, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨C*‖g‖^k, fun x => ?_⟩
  have e : iteratedFDeriv ℝ k (fun x => f (g x)) x =
      (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ => g :=
    g.iteratedFDeriv_comp_right hf.1 x (by exact_mod_cast le_top)
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- A cosine is a flat function. -/
lemma flat_cos (τ : ℝ) : Flat fun x : ℝ => Real.cos (τ*x) := by
  have : Flat Real.cos := ⟨Real.contDiff_cos, fun k => ⟨1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact Real.abs_iteratedDeriv_cos_le_one k x⟩⟩
  exact this.comp (τ • ContinuousLinearMap.id ℝ ℝ)

/-- A sine is a flat function. -/
lemma flat_sin (τ : ℝ) : Flat fun x : ℝ => Real.sin (τ*x) := by
  have : Flat Real.sin := ⟨Real.contDiff_sin, fun k => ⟨1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact Real.abs_iteratedDeriv_sin_le_one k x⟩⟩
  exact this.comp (τ • ContinuousLinearMap.id ℝ ℝ)

end flat

/-! ### Tame functions of the counts and the score -/

variable {Γ : Type*} [Fintype Γ] {J : Γ → Type*} [∀ r, Fintype (J r)]

/-- The counts of all shifts and widths, and the score. -/
abbrev Slot (J : Γ → Type*) := (Σ r, J r) ⊕ Unit

lemma slot_norm_le {a : Slot J → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, |a (.inl l)| ≤ c) (h' : |a (.inr ())| ≤ c) :
    ‖a‖ ≤ c := (pi_norm_le_iff_of_nonneg hc).2 (Sum.rec h fun _ => h')

/-- The properties of the test which enter the comparison. -/
structure Tame (F : (Slot J → ℝ) → ℝ) (L ρ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  deriv : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ L
  supp : ∀ x l, ρ < x (.inl l) → F x = 0

namespace Tame
variable {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ} (hF : Tame F L ρ)
include hF

lemma nonneg : 0 ≤ L := (norm_nonneg _).trans (hF.deriv 0 (by norm_num) 0)

lemma bound (r : Slot J → ℝ) : |F r| ≤ L := by simpa using hF.deriv 0 (by norm_num) r

lemma first (r a : Slot J → ℝ) : |fderiv ℝ F r a| ≤ L*‖a‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := r) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  exact ((fderiv ℝ F r).le_opNorm a).trans (by have := hF.deriv 1 (by norm_num) r; rw [h]; gcongr)

variable [∀ r, DecidableEq (J r)] [DecidableEq Γ]

lemma second (r a b : Slot J → ℝ) : |hess F r a b| ≤ L*‖a‖*‖b‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ F) (x := r) (n := 0)
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_fderiv] at h
  exact hess_bound r (h.trans_le (hF.deriv 2 (by norm_num) r)) a b

/-- Beyond the support all terms vanish. -/
lemma vanish {r : Slot J → ℝ} {l : Σ r, J r} (h : ρ < r (.inl l)) :
    F r = 0 ∧ (∀ a, fderiv ℝ F r a = 0) ∧ ∀ a b, hess F r a b = 0 := by
  have e0 : F =ᶠ[𝓝 r] fun _ => 0 :=
    ((continuous_apply (Sum.inl l)).continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => hF.supp y l hy
  have e1 : fderiv ℝ F =ᶠ[𝓝 r] fun _ => 0 := e0.fderiv.trans (.of_forall fun y => by simp)
  refine ⟨hF.supp r l h, fun a => by rw [e1.self_of_nhds]; rfl, fun a b => ?_⟩
  rw [hess_apply, e1.fderiv_eq]; simp

variable {r l q d : Slot J → ℝ} {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hxy : x ≤ y)
include hA hx hxy

/-- The first two terms of `F` from those of the coordinates. -/
lemma terms (nl : ‖l‖ ≤ A*x) (nq : ‖q‖ ≤ A*(x*y)) :
    |fderiv ℝ F r l| ≤ L*A*x ∧ |hess F r l l+fderiv ℝ F r q| ≤ L*(A+A^2)*(x*y) := by
  have L0 := hF.nonneg
  refine ⟨(hF.first r l).trans (by rw [mul_assoc]; gcongr), (abs_add_le _ _).trans ?_⟩
  calc _ ≤ L*‖l‖*‖l‖+L*‖q‖ := add_le_add (hF.second r l l) (hF.first r q)
    _ ≤ L*(A*x)*(A*y)+L*(A*(x*y)) := by gcongr; exact nl.trans (by gcongr)
    _ = _ := by ring

/-- The remainder of `F` from the remainders of the coordinates. -/
lemma rest (nl : ‖l‖ ≤ A*x) (nd : ‖d‖ ≤ A*x) (n1 : ‖d-l‖ ≤ A*(x*y)) (n2 : ‖d-l-q‖ ≤ A*(x*y^2)) :
    |F (r+d)-F r-fderiv ℝ F r l-(hess F r l l+fderiv ℝ F r q)| ≤ L*(A+2*A^2+A^3)*(x*y^2) := by
  have L0 := hF.nonneg
  have y0 := hx.trans hxy
  have e : F (r+d)-F r-fderiv ℝ F r l-(hess F r l l+fderiv ℝ F r q) =
      (F (r+d)-F r-fderiv ℝ F r d-hess F r d d)+(hess F r d d-hess F r l l)+fderiv ℝ F r (d-l-q) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  calc _ ≤ L*‖d‖^3+L*(‖d-l‖*(‖d‖+‖l‖))+L*‖d-l-q‖ := (abs_add_three _ _ _).trans (add_le_add
        (add_le_add (taylor_two hF.smooth (hF.deriv 3 le_rfl) r d) (form_split _ (hF.second r) d l)) (hF.first r _))
    _ ≤ L*((A*x)*(A*y)^2)+L*(A*(x*y)*(A*y+A*y))+L*(A*(x*y^2)) := by
        have : A*x ≤ A*y := by gcongr
        rw [pow_succ' _ 2]
        gcongr <;> first | exact nd.trans this | exact nl.trans this
    _ = _ := by ring

end Tame

/-- The product test. -/
def joint (h : ℝ → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (x : Slot J → ℝ) : ℝ :=
  h (x (.inr ()))*∏ r, F r fun j => x (.inl ⟨r,j⟩)

/-- **All products of a flat score test and compactly supported count tests are admissible.** -/
theorem tame_product {h : ℝ → ℝ} (hh : Flat h) {F : ∀ r, (J r → ℝ) → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hs : ∀ r, HasCompactSupport (F r)) : ∃ L ρ, 0 ≤ ρ ∧ Tame (joint h F) L ρ := by
  have fl : Flat (joint h F) :=
    (hh.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot J => ℝ) (.inr ()))).mul (Flat.prod univ fun r =>
      (flat_compact (hF r) (hs r)).comp (ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot J => ℝ) (.inl ⟨r,j⟩)))
  choose C hC using fl.2
  have C0 k : 0 ≤ C k := (norm_nonneg _).trans (hC k 0)
  choose ρ hρ using fun r => (hs r).isCompact.isBounded.exists_norm_le
  refine ⟨∑ k ∈ range 4, C k, ∑ r, |ρ r|, by positivity, fl.1, fun k hk x => (hC k x).trans
    (single_le_sum (fun k _ => C0 k) (mem_range.2 (by omega))), fun x l hl => ?_⟩
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l.1) (by_contra fun ne => hl.not_ge ?_))
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun j => x (.inl ⟨l.1,j⟩)) l.2).trans
    ((hρ _ _ (subset_tsupport _ ne)).trans ((le_abs_self _).trans
      (single_le_sum (f := fun r => |ρ r|) (fun r _ => abs_nonneg _) (mem_univ l.1)))))

end SparseEdge.MicroLaw.Replace
