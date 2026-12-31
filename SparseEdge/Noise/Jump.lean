module

public import SparseEdge.Noise.FlowTotal
public import SparseEdge.Noise.Joint

@[expose] public section


/-! # The jumps of the test

By `jump_sq` the square of the jump of a tame test at one entry is at most of the order of the energy of the entry.
Beyond the support it vanishes, since an entry changes the counts by at most 2. A weight which depends on the
coins (`Noise/FlowTotal`) needs only this bound. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

/-- Tame functions are Lipschitz continuous. -/
lemma Tame.lipschitz (hF : Tame F L ρ) (x y : Slot J → ℝ) : |F y-F x| ≤ L*‖y-x‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun x _ => (hF.smooth.differentiable (by simp)).differentiableAt) (fun x _ => ?_) convex_univ trivial trivial
  exact ContinuousLinearMap.opNorm_le_bound _ hF.nonneg fun a => hF.first x a

variable (hF : Tame F L ρ) (he : ∀ r j, 0 < η r j)
include hF he

/-- The change of the test by one entry. -/
lemma change_sq {v σ : ℝ} (Q : Space Γ n) (k : n × n) :
    (F (coords η (Q+dir Γ v (v*σ) k))-F (coords η Q))^2 ≤ 16*L^2*(v^2*energy η σ Q k) := by
  have E0 : 0 ≤ v^2*energy η σ Q k := by positivity
  set y := √(v^2*energy η σ Q k)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have yE : y^2 = v^2*energy η σ Q k := Real.sq_sqrt E0
  have top {a : ℝ} (h : a^2 ≤ energy η σ Q k) : a*|v| ≤ y := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, sq_abs, mul_comm]; exact mul_le_mul_of_nonneg_left h (sq_nonneg v))
  have size : ‖coords η (Q+dir Γ v (v*σ) k)-coords η Q‖ ≤ 4*y := by
    refine slot_norm_le (by positivity) (fun l => ?_) ?_
    · change |reg (η l.1 l.2) (Q.1 l.1+single k.1 k.2 (v:ℂ))-reg (η l.1 l.2) (Q.1 l.1)| ≤ 4*y
      obtain ⟨b, b'⟩ := entry_bound (Q.1 l.1) k.1 k.2 (he l.1 l.2) v
      have hT := top (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (energy_slot σ Q k l))
      have hX := top (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy_slot σ Q k l))
      rcases le_total y (1/2) with h | h
      · exact (b' (hT.trans h)).trans (by linarith)
      · linarith
    · change |Q.2+v*σ-Q.2| ≤ 4*y
      have := top (a := |σ|) (by rw [sq_abs]; exact le_add_of_nonneg_right (by positivity))
      rw [add_sub_cancel_left, abs_mul, mul_comm]; linarith
  rw [← sq_abs, ← yE, show 16*L^2*y^2 = (L*(4*y))^2 by ring]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hF.lipschitz _ _).trans (mul_le_mul_of_nonneg_left size hF.nonneg)) 2

/-- **The square of the jump** at one entry. -/
lemma jump_sq {w σ : ℝ} (Q : Space Γ n) (k : n × n) (b : Bool) :
    jump (fun Q => F (coords η Q)) (dir Γ w (w*σ) k) b Q^2 ≤ 16*L^2*(w^2*energy η σ Q k) := by
  cases b
  · exact change_sq hF he Q k
  · have := change_sq hF he (v := -w) (σ := σ) Q k
    simp only [jump, ite_true, sub_eq_add_neg Q, dir_neg]
    rw [← neg_mul, ← neg_sq, neg_sub]
    simpa using this

/-- Beyond the support an entry does not change the test. -/
lemma jump_outside {w ς : ℝ} {Q : Space Γ n} (h : ∃ l : Σ r, J r, ρ+2 < reg (η l.1 l.2) (Q.1 l.1)) (k : n × n)
    (b : Bool) : jump (fun Q => F (coords η Q)) (dir Γ w ς k) b Q = 0 := by
  obtain ⟨l, h⟩ := h
  have a : F (coords η Q) = 0 := hF.supp _ l (by change ρ < reg _ _; linarith)
  have step (v ς : ℝ) : F (coords η (Q+dir Γ v ς k)) = 0 := hF.supp _ l (by
    have := (abs_le.1 (entry_bound (Q.1 l.1) k.1 k.2 (he l.1 l.2) v).1).1
    change ρ < reg (η l.1 l.2) (Q.1 l.1+single k.1 k.2 (v:ℂ)); linarith)
  cases b <;> simp [jump, sub_eq_add_neg Q, dir_neg, step, a]

end SparseEdge.MicroLaw.Replace
