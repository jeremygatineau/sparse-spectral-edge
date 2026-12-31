module

public import SparseEdge.Rows.Slots

@[expose] public section


/-! # Two shifts which may share their noise

`pair_match` of `Rows/Slots` treats the coins and all Gaussian coordinates of one row together, and the noise enters only
through the covariances E y_j y'_k of the rows of the two matrices. Without conjugation these are the covariances of the
coins alone in two cases: for independent noises, and for one circular noise, since E 𝒩² = 0. So one noise for two nearby
shifts x and y needs no new contraction, only the condition that x y stays away from 1 (`pair_plain`). The product with the
adjoint is needed only for independent noises (`pair_star`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {n : ℕ} {Z : Γ → Noise} {d s ν D κ κ' g c : ℝ} {r r' : Γ} {x y : ℂ}

/-- The matrix at the shift x with the noise r, in units of ν³. -/
abbrev slotAt (Z : Γ → Noise) (d s ν : ℝ) (n : ℕ) (r : Γ) (x : ℂ) (κ : ℝ) :
    Slot (Fin n) (Entry (Fin n) (Tones Z n)) := slot Z (fun _ => x) d s ν n r κ

lemma slot_product (x y : ℂ) : ((ν^3 : ℝ) : ℂ)⁻¹*x*(((ν^3 : ℝ) : ℂ)⁻¹*y) = ((ν^6 : ℝ) : ℂ)⁻¹*(x*y) := by
  push_cast; ring

section pair
variable (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
  (A : (slotAt Z d s ν n r x κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν)
  (B : (slotAt Z d s ν n r' y κ').Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν) (hκ : κ ≤ D) (hκ' : κ' ≤ D)
include L s0 hs A B hκ hκ'

/-- The product without conjugation, for independent noises or one circular noise. -/
theorem pair_plain (tw : r = r' → twist (Z r) = 0) (gap : g ≤ ‖x*y-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slotAt Z d s ν n r x κ).mix (slotAt Z d s ν n r' y κ') ω^2) ((D^47*ν)^2) := by
  refine pair_match L s0 hs A B hκ hκ' (fun _ _ => rfl) (fun _ _ => rfl) ?_ (slot_product x y) gap
  by_cases h : r = r'
  · subst h; exact tone_twist Z (tw rfl)
  · simpa using tone_apart (n := n) (s := s) Z h id rfl

/-- The product with the adjoint, for independent noises. -/
theorem pair_star (h : r ≠ r') (gap : g ≤ ‖conj x*y-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slotAt Z d s ν n r x κ).conj.mix (slotAt Z d s ν n r' y κ') ω^2)
      ((D^47*ν)^2) := by
  refine pair_match L s0 hs A.conj B hκ hκ' (V := (tone Z s r).map conj) (fun y j => ?_) (fun _ _ => rfl)
    (tone_apart Z h _ (map_zero _)) ?_ gap
  · simp [Slot.conj, coinSlot, centred]
  · simp only [coinSlot, Slot.conj, map_mul, map_inv₀, Complex.conj_ofReal]; exact slot_product _ _

end pair
end SparseEdge.Nearby.Shared
