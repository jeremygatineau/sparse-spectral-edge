module

public import SparseEdge.Noise.Entry
public import SparseEdge.Noise.Flow
public import SparseEdge.Noise.Tests
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # The test as a function of all matrices

A point of `Space` consists of one matrix for each shift and the score. The test `F (coords η Q)` has a
second-order expansion in `Q` with the quadratic term `quadJ`.

* `joint_expansion`: the expansion for all increments. Its constant depends on the dimension, and it is used
  only to differentiate under the expectation.
* `cost_le`: the cost of one entry in the sense of `Noise/Flow`, with a constant that depends only on the
  test. It is at most of the order of `y²`, where `y² = w² energy` contains the sizes of the entry at all shifts
  and widths. If the diagonal of the resolvents is small, there is a small factor `ε` for each entry which is
  not resonant, that is `y ≤ 1/4`. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

variable {Γ : Type*} [Fintype Γ] {J : Γ → Type*} [∀ r, Fintype (J r)]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent is continuous in the matrix. -/
lemma res_continuous {η : ℝ} (he : 0 < η) : Continuous (res η : Matrix n n ℂ → _) := by
  refine continuous_iff_continuousAt.2 fun Q => ?_
  have hc : Continuous (hermL : Matrix n n ℂ →ₗ[ℝ] _) := LinearMap.continuous_of_finiteDimensional _
  have p1 : ContinuousAt (fun Q : Matrix n n ℂ => shift (herm Q) η) Q := (hc.sub continuous_const).continuousAt
  obtain ⟨x, hx⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (shift_unit (herm_isHermitian Q) he)
  have r : ContinuousAt (Ring.inverse : Matrix (n ⊕ n) (n ⊕ n) ℂ → _) (shift (herm Q) η) := by
    rw [← hx]; exact NormedRing.inverse_continuousAt x
  refine (ContinuousAt.comp (g := Ring.inverse) (f := fun Q : Matrix n n ℂ => shift (herm Q) η) r p1).congr
    (Eventually.of_forall fun w => ?_)
  simp only [res, G, Function.comp, nonsing_inv_eq_ringInverse]

/-- The matrices of all shifts and the score. -/
abbrev Space (Γ n : Type*) := (Γ → Matrix n n ℂ) × ℝ

/-- The counts at all shifts and widths, and the score. -/
def coords (η : ∀ r, J r → ℝ) (Q : Space Γ n) : Slot J → ℝ :=
  Sum.elim (fun l => reg (η l.1 l.2) (Q.1 l.1)) fun _ => Q.2

/-- First-order terms of the coordinates. -/
def slopeJ (η : ∀ r, J r → ℝ) (Q : Space Γ n) : Space Γ n →ₗ[ℝ] Slot J → ℝ :=
  LinearMap.pi (Sum.elim (fun l => (d₁L (η l.1 l.2) (Q.1 l.1)).comp
    ((LinearMap.proj l.1).comp (LinearMap.fst ℝ (Γ → Matrix n n ℂ) ℝ))) fun _ => LinearMap.snd ℝ _ _)

/-- Second-order terms of the coordinates. -/
def curveJ (η : ∀ r, J r → ℝ) (Q X Y : Space Γ n) : Slot J → ℝ :=
  Sum.elim (fun l => d₂ (η l.1 l.2) (Q.1 l.1) (X.1 l.1) (Y.1 l.1)) fun _ => 0

variable [DecidableEq Γ] [∀ r, DecidableEq (J r)]

/-- The second-order term of the test. -/
def quadJ (η : ∀ r, J r → ℝ) (F : (Slot J → ℝ) → ℝ) (Q : Space Γ n) : Space Γ n →ₗ[ℝ] Space Γ n →ₗ[ℝ] ℝ :=
  (hess F (coords η Q)).compl₁₂ (slopeJ η Q) (slopeJ η Q)
    +∑ l : Σ r, J r, (fderiv ℝ F (coords η Q) (Pi.single (.inl l) 1)) •
      (d₂L (η l.1 l.2) (Q.1 l.1)).compl₁₂ ((LinearMap.proj l.1).comp (LinearMap.fst ℝ (Γ → Matrix n n ℂ) ℝ))
        ((LinearMap.proj l.1).comp (LinearMap.fst ℝ (Γ → Matrix n n ℂ) ℝ))

variable {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

lemma quadJ_apply (Q X Y : Space Γ n) : quadJ η F Q X Y =
    hess F (coords η Q) (slopeJ η Q X) (slopeJ η Q Y)+fderiv ℝ F (coords η Q) (curveJ η Q X Y) := by
  rw [fderiv_sum, Fintype.sum_sum_type]
  simp only [quadJ, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, curveJ, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
  rfl

/-- The direction of one entry: the same real increment in all matrices, and the score. -/
def dir (Γ : Type*) (w ς : ℝ) (k : n × n) : Space Γ n := (fun _ => single k.1 k.2 (w:ℂ), ς)

lemma dir_neg (w ς : ℝ) (k : n × n) : -dir Γ w ς k = dir Γ (-w) (-ς) k :=
  Prod.ext (funext fun r => by ext i j; by_cases h : k.1 = i ∧ k.2 = j <;> simp [dir, h]) rfl

/-- The sizes of an entry at all shifts and widths, and the score. -/
def energy (η : ∀ r, J r → ℝ) (σ : ℝ) (Q : Space Γ n) (k : n × n) : ℝ :=
  σ^2+∑ l : Σ r, J r, (sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2^2+sizeT (η l.1 l.2) (Q.1 l.1) k.1 k.2^2)

lemma energy_nonneg (σ : ℝ) (Q : Space Γ n) (k : n × n) : 0 ≤ energy η σ Q k := by unfold energy; positivity
positivity_lemma energy_nonneg

lemma energy_slot (σ : ℝ) (Q : Space Γ n) (k : n × n) (l : Σ r, J r) :
    sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2^2+sizeT (η l.1 l.2) (Q.1 l.1) k.1 k.2^2 ≤ energy η σ Q k :=
  (single_le_sum (f := fun l : Σ r, J r => sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2^2
    +sizeT (η l.1 l.2) (Q.1 l.1) k.1 k.2^2) (fun l _ => by positivity) (mem_univ l)).trans
    (le_add_of_nonneg_left (sq_nonneg σ))

section expansion
variable (hF : Tame F L ρ) {Q X : Space Γ n} {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hxy : x ≤ y)
  (hs : |X.2| ≤ A*x) (h : ∀ l : Σ r, J r, |d₁ (η l.1 l.2) (Q.1 l.1) (X.1 l.1)| ≤ A*x ∧
    |d₂ (η l.1 l.2) (Q.1 l.1) (X.1 l.1) (X.1 l.1)| ≤ A*(x*y))
include hF hA hx hxy hs h

lemma joint_terms : |fderiv ℝ F (coords η Q) (slopeJ η Q X)| ≤ L*A*x ∧
    |quadJ η F Q X X| ≤ L*(A+A^2)*(x*y) := by
  have := hx.trans hxy
  rw [quadJ_apply]
  exact hF.terms hA hx hxy (slot_norm_le (by positivity) (fun l => (h l).1) hs)
    (slot_norm_le (by positivity) (fun l => (h l).2) (by simp only [curveJ, Sum.elim_inr, abs_zero]; positivity))

lemma joint_rest (h' : ∀ l : Σ r, J r, let D := reg (η l.1 l.2) (Q.1 l.1+X.1 l.1)-reg (η l.1 l.2) (Q.1 l.1)
      let D₁ := D-d₁ (η l.1 l.2) (Q.1 l.1) (X.1 l.1)
      |D| ≤ A*x ∧ |D₁| ≤ A*(x*y) ∧ |D₁-d₂ (η l.1 l.2) (Q.1 l.1) (X.1 l.1) (X.1 l.1)| ≤ A*(x*y^2)) :
    |F (coords η (Q+X))-F (coords η Q)-fderiv ℝ F (coords η Q) (slopeJ η Q X)-quadJ η F Q X X| ≤
      L*(A+2*A^2+A^3)*(x*y^2) := by
  have := hx.trans hxy
  have s : (coords η (Q+X)-coords η Q) (.inr ()) = X.2 := add_sub_cancel_left _ _
  have t := hF.rest (r := coords η Q) (l := slopeJ η Q X) (q := curveJ η Q X X) (d := coords η (Q+X)-coords η Q)
    hA hx hxy (slot_norm_le (by positivity) (fun l => (h l).1) hs)
    (slot_norm_le (by positivity) (fun l => (h' l).1) (by rwa [s]))
    (slot_norm_le (by positivity) (fun l => (h' l).2.1) (by
      rw [Pi.sub_apply, s]; change |X.2-X.2| ≤ _; rw [sub_self, abs_zero]; positivity))
    (slot_norm_le (by positivity) (fun l => (h' l).2.2) (by
      rw [Pi.sub_apply, Pi.sub_apply, s]; change |X.2-X.2-0| ≤ _; rw [sub_self, sub_zero, abs_zero]; positivity))
  rwa [add_sub_cancel, ← quadJ_apply] at t

end expansion

variable (hF : Tame F L ρ) (he : ∀ r j, 0 < η r j)
include he

lemma coords_smooth : ContDiff ℝ ∞ (coords η : Space Γ n → Slot J → ℝ) :=
  contDiff_pi.2 (Sum.rec (fun l => (reg_smooth (he l.1 l.2)).comp
    ((contDiff_pi.1 contDiff_id l.1).comp contDiff_fst)) fun _ => contDiff_snd)

include hF

/-- **The expansion of the test** in the matrices and the score. The constant can depend on the dimension. -/
theorem joint_expansion : (∀ Q X : Space Γ n, fderiv ℝ (fun Q => F (coords η Q)) Q X =
      fderiv ℝ F (coords η Q) (slopeJ η Q X)) ∧
    ∃ C, Expansion (fun Q : Space Γ n => F (coords η Q)) (quadJ η F) C := by
  choose c c0 hc using fun l : Σ r, J r => reg_bounds (n := n) (he l.1 l.2)
  let A := 1+∑ l, c l
  have s0 : 0 ≤ ∑ l, c l := sum_nonneg fun l _ => c0 l
  have A0 : 0 ≤ A := by positivity
  have L0 := hF.nonneg
  let C := L*(1+A+2*A^2+A^3)
  have C0 : 0 ≤ C := by positivity
  have all (Q X : Space Γ n) : |fderiv ℝ F (coords η Q) (slopeJ η Q X)| ≤ C*‖X‖ ∧ |quadJ η F Q X X| ≤ C*‖X‖^2 ∧
      |F (coords η (Q+X))-F (coords η Q)-fderiv ℝ F (coords η Q) (slopeJ η Q X)-quadJ η F Q X X| ≤ C*‖X‖^3 := by
    have x0 := norm_nonneg X
    have up (l : Σ r, J r) (m : ℕ) : c l*‖X.1 l.1‖^m ≤ A*‖X‖^m := by
      have := (norm_le_pi_norm X.1 l.1).trans (norm_fst_le X)
      have : c l ≤ A := (single_le_sum (f := c) (fun j _ => c0 j) (mem_univ l)).trans (by simp [A])
      have := c0 l
      gcongr
    have b l := hc l (Q.1 l.1) (X.1 l.1)
    have u1 l := up l 1; have u2 l := up l 2; have u3 l := up l 3
    simp only [pow_one] at u1
    rw [show ‖X‖^2 = ‖X‖*‖X‖ by ring] at u2
    rw [show ‖X‖^3 = ‖X‖*‖X‖^2 by ring] at u3
    have hs : |X.2| ≤ A*‖X‖ := (norm_snd_le X).trans (le_mul_of_one_le_left x0 (by simp [A, s0]))
    have h l := And.intro ((b l).1.trans (u1 l)) ((b l).2.1.trans (u2 l))
    obtain ⟨t1, t2⟩ := joint_terms hF A0 x0 le_rfl hs h
    have t3 := joint_rest hF A0 x0 le_rfl hs h fun l =>
      ⟨(b l).2.2.1.trans (u1 l), (b l).2.2.2.1.trans (u2 l), (b l).2.2.2.2.trans (u3 l)⟩
    exact ⟨t1.trans (by simp only [C]; termwise), t2.trans (by simp only [C]; termwise),
      t3.trans (by simp only [C]; termwise)⟩
  have d (Q : Space Γ n) := fderiv_expand (f := fun Q => F (coords η Q)) (Q := Q)
    (l := (fderiv ℝ F (coords η Q)).toLinearMap.comp (slopeJ η Q)) (q := fun X => quadJ η F Q X X) C0
    (fun X => (all Q X).1) (fun X => (all Q X).2.1) fun X => (all Q X).2.2
  refine ⟨fun Q => (d Q).1, C, ⟨(hF.smooth.comp (coords_smooth he)).of_le (by exact_mod_cast le_top),
    fun Q => (hF.bound _).trans ?_, fun Q => (d Q).2, fun Q X => (all Q X).2.1, fun Q X => ?_⟩⟩
  · simp only [C]; termwise
  · have := (all Q X).2.2
    unfold rem; rwa [(d Q).1]

/-! ### One entry -/

lemma joint_rem (Q X : Space Γ n) : rem (fun Q => F (coords η Q)) (quadJ η F) Q X =
    F (coords η (Q+X))-F (coords η Q)-fderiv ℝ F (coords η Q) (slopeJ η Q X)-quadJ η F Q X X :=
  congrArg (fun z => F (coords η (Q+X))-F (coords η Q)-z-quadJ η F Q X X) ((joint_expansion hF he).1 Q X)

/-- **Entry bounds for the test.** Here `y² = v² energy`, and `x ≤ y` bounds the first-order terms. The entry is
resonant if `y > 1/4`. -/
lemma joint_entry {v σ x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (Q : Space Γ n) (k : n × n)
    (hy : |v|^2*energy η σ Q k = y^2) (hσ : |v*σ| ≤ x)
    (hX : ∀ l : Σ r, J r, sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*|v| ≤ x) :
    |quadJ η F Q (dir Γ v (v*σ) k) (dir Γ v (v*σ) k)| ≤ 10^4*L*(x*y) ∧
      |rem (fun Q => F (coords η Q)) (quadJ η F) Q (dir Γ v (v*σ) k)| ≤
        10^6*L*(x*(y*min y 1)+if 1/16 < y^2 then 1 else 0) := by
  set u := dir Γ v (v*σ) k
  have L0 := hF.nonneg
  have y0 := hx.trans hxy
  have xy := mul_nonneg hx y0
  let X (l : Σ r, J r) := sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*|v|
  let T (l : Σ r, J r) := sizeT (η l.1 l.2) (Q.1 l.1) k.1 k.2*|v|
  have X0 l : 0 ≤ X l := by positivity
  have T0 l : 0 ≤ T l := by positivity
  have two l : (T l+X l)^2 ≤ 2*y^2 := by
    have : X l^2+T l^2 ≤ y^2 := by
      simp only [X, T, mul_pow]; rw [← hy, ← add_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (energy_slot σ Q k l) (sq_nonneg _)
    nlinarith [sq_nonneg (T l-X l)]
  have one l : T l+X l ≤ 2*y := abs_le_of_sq_le_sq' (by nlinarith [two l]) (by positivity) |>.2
  have hs : |u.2| ≤ 80*x := hσ.trans (by linarith)
  have h2 (l : Σ r, J r) : |d₂ (η l.1 l.2) (Q.1 l.1) (u.1 l.1) (u.1 l.1)| ≤ 6*(x*y) := by
    refine (entry_terms (Q.1 l.1) k.1 k.2 (he l.1 l.2) v).2.trans ?_
    calc 3*X l*(T l+X l) ≤ 3*x*(2*y) := by gcongr; exacts [hX l, one l]
      _ = _ := by ring
  have h (l : Σ r, J r) : |d₁ (η l.1 l.2) (Q.1 l.1) (u.1 l.1)| ≤ 80*x ∧
      |d₂ (η l.1 l.2) (Q.1 l.1) (u.1 l.1) (u.1 l.1)| ≤ 80*(x*y) :=
    ⟨(entry_terms (Q.1 l.1) k.1 k.2 (he l.1 l.2) v).1.trans ((hX l).trans (by linarith)), (h2 l).trans (by linarith)⟩
  obtain ⟨t1, t2⟩ := joint_terms hF (by norm_num) hx hxy hs h
  refine ⟨t2.trans (by termwise), ?_⟩
  rw [joint_rem hF he]
  rcases le_or_gt y (1/4) with small | large
  · rw [min_eq_left (by linarith), ite_eq_right (by nlinarith), add_zero, ← pow_two]
    refine (joint_rest hF (by norm_num) hx hxy hs h fun l => ?_).trans (by termwise)
    have hT : T l+X l ≤ 1/2 := by linarith [one l]
    have a := (entry_bound (Q.1 l.1) k.1 k.2 (he l.1 l.2) v).2 (by linarith [X0 l] : T l ≤ 1/2)
    have b : _ ≤ 80*(x*y^2) := (entry_taylor (Q.1 l.1) k.1 k.2 (he l.1 l.2) hT).trans (by
      calc 40*X l*(T l+X l)^2 ≤ 40*x*(2*y^2) := by gcongr; exacts [hX l, two l]
        _ = _ := by ring)
    refine ⟨a.trans (by linarith [hX l]), ?_, b⟩
    have small : x*y^2 ≤ x*y*(1/4) := by rw [pow_two, ← mul_assoc]; gcongr
    rw [← sub_add_cancel (_-_) (d₂ (η l.1 l.2) (Q.1 l.1) (u.1 l.1) (u.1 l.1))]
    exact (abs_add_le _ _).trans ((add_le_add b (h2 l)).trans (by linarith))
  · have := hF.bound (coords η (Q+u)); have := hF.bound (coords η Q)
    have m : 1/4 ≤ min y 1 := le_min large.le (by norm_num)
    have h1 : x*y ≤ 4*(x*(y*min y 1)) := by nlinarith [mul_le_mul_of_nonneg_left m xy]
    have h2 : x ≤ 4*(x*y) := by nlinarith
    rw [ite_eq_left (by nlinarith)]
    have : 10^4*L*(1+x+x*y) ≤ 10^4*L*(100*(x*(y*min y 1)+1)) := by gcongr; linarith
    refine le_trans ?_ (this.trans_eq (by ring))
    size; termwise

/-- **The cost of one entry.** The small factor `ε` is lost only for occupied and for resonant entries. -/
theorem cost_le {w σ : ℝ} (hw : 0 ≤ w) (hσ : 0 ≤ σ) (Q : Space Γ n) (k : n × n) (b : Bool) :
    let c := cost (fun Q => F (coords η Q)) (quadJ η F) (dir Γ w (w*σ) k) b Q
    let E := w^2*energy η σ Q k
    c ≤ 10^8*L*E ∧ ∀ ε, w*σ ≤ ε → (∀ l : Σ r, J r, sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*w ≤ ε) →
      c ≤ 10^8*L*(ε*E+(if b then ε else 0)+if 1/16 < E then 1 else 0) := by
  intro c E
  have L0 := hF.nonneg
  have E0 : 0 ≤ E := by positivity
  have y0 := Real.sqrt_nonneg E
  have yE := Real.sq_sqrt E0
  rw [← yE]
  set y := √E
  have both {x : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h1 : w*σ ≤ x)
      (h2 : ∀ l : Σ r, J r, sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*w ≤ x) :
      c ≤ 10^6*L*(x*(y*min y 1)+(if 1/16 < y^2 then 1 else 0)+if b then x*y else 0) := by
    have e {v : ℝ} (hv : |v| = w) := joint_entry hF he hx hxy Q k (by rw [hv]; exact yE.symm)
      (by rwa [abs_mul, hv, abs_of_nonneg hσ]) (by simpa only [hv] using h2)
    have p := e (abs_of_nonneg hw)
    have m := e (show |-w| = w by rw [abs_neg, abs_of_nonneg hw])
    rw [mul_add]; simp only [c, cost]
    cases b
    · simpa using p.2
    · simp only [ite_true, dir_neg, ← neg_mul]
      exact add_le_add m.2 (by linarith [p.1, mul_nonneg L0 (mul_nonneg hx y0)])
  have top {a : ℝ} (h : a^2 ≤ energy η σ Q k) : a*w ≤ y := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_left h (sq_nonneg w))
  have a1 : w*σ ≤ y := mul_comm w σ ▸ top (le_add_of_nonneg_right (by positivity))
  have a2 (l : Σ r, J r) : sizeX (η l.1 l.2) (Q.1 l.1) k.1 k.2*w ≤ y :=
    top (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy_slot σ Q k l))
  have m0 : 0 ≤ min y 1 := le_min y0 zero_le_one
  constructor
  · refine (both y0 le_rfl a1 a2).trans ?_
    have : y*(y*min y 1)+(if 1/16 < y^2 then 1 else 0)+(if b then y*y else 0) ≤ 18*y^2 := by
      have : y*(y*min y 1) ≤ y*(y*1) := by gcongr; exact min_le_right _ _
      split_ifs <;> nlinarith
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by nlinarith [mul_nonneg L0 (sq_nonneg y)])
  · intro ε h1 h2
    have e0 : 0 ≤ ε := le_trans (by positivity) h1
    refine (both (le_min e0 y0) (min_le_right _ _) (le_min h1 a1) fun l => le_min (h2 l) (a2 l)).trans ?_
    have s1 : min ε y*(y*min y 1) ≤ ε*(y*y) := by gcongr <;> exact min_le_left _ _
    have s2 : min ε y*y ≤ ε+ε*(y*y) := by
      have : min ε y*y ≤ ε*(1+y*y) := by gcongr; exacts [min_le_left _ _, by nlinarith]
      linarith
    have s3 : 0 ≤ ε*(y*y) := by positivity
    have : min ε y*(y*min y 1)+(if 1/16 < y^2 then 1 else 0)+(if b then min ε y*y else 0) ≤
        2*(ε*y^2+(if b then ε else 0)+if 1/16 < y^2 then 1 else 0) := by
      rw [pow_two]; split_ifs <;> linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    have : 0 ≤ L*(ε*y^2+(if b then ε else 0)+if 1/16 < y^2 then 1 else 0) := by positivity
    linarith

end SparseEdge.MicroLaw.Replace
