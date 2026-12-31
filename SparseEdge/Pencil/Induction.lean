module

public import SparseEdge.Pencil.Bounds

@[expose] public section


/-! # The downward induction

Integration by parts is repeated until the word is used up or K factors J_q = (herm Δ_q)⁻¹ have been collected. No
expansion is written down. A `Setup` is a pencil with a fixed matrix Θ and a number e such that

* T^l |Tr Θ y| ≤ e for every word y of degree l ≥ 1 in the matrices J_q and the projections, and
* T^(K+1) ‖Θ y‖ ≤ e in the Frobenius norm if l = K.

`core_sym` shows T |⟨s, Θ w⟩| ≤ C e for every good scalar and every word of positive degree, with a constant that depends
only on s, w, K, the widths and the test function. The induction is on the number of missing factors, and one step
(`av_step_sym`) costs a factor T, which is paid by the new factor J_q. The additional terms for real noise have the same
form. If the word is used up, the last step has no factor
T. That is why the power of T in the first condition is l and not l+1. -/

open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A pencil with a fixed matrix Θ whose traces with words in the inverse matrices are controlled. -/
structure Setup (ι : Type) (K : ℕ) : Type 1 where
  n : Type
  [fin : Fintype n]
  [dec : DecidableEq n]
  Δ : ι → Matrix n n ℂ
  J : ι → Big n
  Θ : Big n
  T : ℝ
  e : ℝ
  inv : ∀ q, J q*herm (Δ q) = 1
  one_le : 1 ≤ T
  traces : ∀ y : Word ι, 0 < deg y → T^deg y*‖(Θ*ev J y).trace‖ ≤ e
  last : ∀ y : Word ι, deg y = K → T^(K+1)*‖Θ*ev J y‖ ≤ e

attribute [instance] Setup.fin Setup.dec

/-- Finitely many bounds hold with one constant. -/
lemma list_bound {α : Type} {D : Type 1} {f : α → D → ℝ} {e : D → ℝ} (L : List α)
    (h : ∀ r ∈ L, ∃ C : ℝ, 0 ≤ C ∧ ∀ d, f r d ≤ C*e d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, (L.map fun r => f r d).sum ≤ C*e d := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons r L ih =>
    obtain ⟨C, C0, hC⟩ := h r List.mem_cons_self
    obtain ⟨C', C0', hC'⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    refine ⟨C+C', by positivity, fun d => ?_⟩
    rw [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (hC d) (hC' d)

lemma norm_list_sum {α : Type} (L : List α) (f : α → ℂ) : ‖(L.map f).sum‖ ≤ (L.map fun r => ‖f r‖).sum := by
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (by gcongr)

/-- A setup whose family is closed under conjugation if t ≠ 0. -/
abbrev Sym (t : ℝ) (σ : ι → ι) (K : ℕ) : Type 1 := {D : Setup ι K // Closed t σ D.Δ}

variable {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {K : ℕ}
include hκ

section symmetry
variable {t : ℝ} {σ : ι → ι} (h : Symmetry N t σ κ)
include h

/-- The bound for all new terms of one step from the bounds for each term. -/
lemma new_terms (s : Scal ι) (hs : s.Good) (w : Word ι) {f : Scal ι × Word ι → Sym t σ K → ℝ}
    (hf : ∀ r, r.1.Good → 0 < deg r.2 → ∃ C : ℝ, 0 ≤ C ∧ ∀ D, f r D ≤ C*D.1.e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Sym t σ K,
      ((next κ s w).map fun r => f r D).sum+|t| *((extra σ κ s w).map fun r => f r D).sum ≤ C*D.1.e := by
  obtain ⟨C, C0, hC⟩ := list_bound (e := fun D : Sym t σ K => D.1.e) (next κ s w) fun r hr =>
    hf r (next_good κ hs hr).1 (next_good κ hs hr).2
  obtain ⟨C', C0', hC'⟩ := list_bound (e := fun D : Sym t σ K => D.1.e) (extra σ κ s w) fun r hr =>
    hf r (extra_good σ κ hs hr).1 (extra_good σ κ hs hr).2
  refine ⟨C+|t| * C', by positivity, fun D => ?_⟩
  linarith [hC D, mul_le_mul_of_nonneg_left (hC' D) (abs_nonneg t)]

/-- The norm of the new terms. -/
lemma norm_new_terms (a b : List (Scal ι × Word ι)) (f : Scal ι × Word ι → ℂ) :
    ‖(a.map f).sum+t*(b.map f).sum‖ ≤ (a.map fun r => ‖f r‖).sum+|t| *(b.map fun r => ‖f r‖).sum := by
  refine (norm_add_le _ _).trans (add_le_add (norm_list_sum _ _) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_list_sum _ _) (abs_nonneg t)

/-- **The bound for all terms.** -/
theorem core_sym (L : ℕ) (w : Word ι) (s : Scal ι) (z : Word ι) (hs : s.Good) (hw : 0 < deg w) (hz : deg z+L = K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Sym t σ K,
      D.1.T^(deg z+1)*‖av N κ D.1.Δ D.1.T s (D.1.Θ*ev D.1.J z) w‖ ≤ C*D.1.e := by
  induction L generalizing w s z with
  | zero =>
    obtain ⟨C, C0, hC⟩ := term_bound N hκ hs hw
    refine ⟨C, C0, fun ⟨D, hD⟩ => ?_⟩
    have T0 : 0 ≤ D.T := zero_le_one.trans D.one_le
    calc _ ≤ D.T^(deg z+1)*(C*‖D.Θ*ev D.J z‖) := by gcongr; exact hC _ _ _ _
      _ = C*(D.T^(K+1)*‖D.Θ*ev D.J z‖) := by rw [show K+1 = deg z+1 by omega]; ring
      _ ≤ _ := by gcongr; exact D.last z (by omega)
  | succ L ih =>
    induction w generalizing z with
    | nil => simp at hw
    | cons l w iw =>
      cases l with
      | P b =>
        obtain ⟨C, C0, hC⟩ := iw (z++[.P b]) hw (by simpa using hz)
        refine ⟨C, C0, fun ⟨D, hD⟩ => ?_⟩
        have := hC ⟨D, hD⟩
        rw [deg_append, deg_P, deg_nil, add_zero] at this
        convert this using 3
        simp [av, Matrix.mul_assoc]
      | M q =>
        have dz : deg (z++[.M q]) = deg z+1 := by simp
        -- the three kinds of terms after one step
        obtain ⟨C₁, C₁0, h₁⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Sym t σ K,
            D.1.T^(deg z+1)*‖av N κ D.1.Δ D.1.T s (D.1.Θ*ev D.1.J (z++[.M q])) w‖ ≤ C*D.1.e := by
          rcases Nat.eq_zero_or_pos (deg w) with h0 | h0
          · obtain ⟨C, C0, hC⟩ := flat_bound N hκ hs h0
            refine ⟨C, C0, fun ⟨D, hD⟩ => ?_⟩
            have T0 : 0 ≤ D.T := zero_le_one.trans D.one_le
            have t := D.traces ((z++[.M q])++w) (by simp)
            rw [deg_append, dz, h0, add_zero, ev_append, ← Matrix.mul_assoc] at t
            calc _ ≤ D.T^(deg z+1)*(C*‖(D.Θ*ev D.J (z++[.M q])*ev D.J w).trace‖) := by gcongr; exact hC _ _ _ _ _
              _ = C*(D.T^(deg z+1)*‖(D.Θ*ev D.J (z++[.M q])*ev D.J w).trace‖) := by ring
              _ ≤ _ := by gcongr
          · obtain ⟨C, C0, hC⟩ := ih w s (z++[.M q]) hs h0 (by omega)
            refine ⟨C, C0, fun ⟨D, hD⟩ => le_trans ?_ (hC ⟨D, hD⟩)⟩
            rw [dz]
            gcongr
            · exact D.one_le
            · omega
        obtain ⟨C₂, C₂0, h₂⟩ := ih (.M q :: w) s (z++[.M q]) hs hw (by omega)
        obtain ⟨C₃, C₃0, h₃⟩ := new_terms hκ h s hs (.M q :: w) fun r h1 h2 => ih r.2 r.1 (z++[.M q]) h1 h2 (by omega)
        refine ⟨C₁+κ q*C₂+C₃, by have := hκ q; positivity, fun ⟨D, hD⟩ => ?_⟩
        have T0 : 0 ≤ D.T := zero_le_one.trans D.one_le
        have k := hκ q
        have B : D.Θ*ev D.J z = D.Θ*ev D.J (z++[.M q])*herm (D.Δ q) := by simp [Matrix.mul_assoc, D.inv]
        have b₂ : D.T^(deg z+1)*‖av N κ D.Δ D.T s (D.Θ*ev D.J (z++[.M q])) (.M q :: w)‖ ≤ C₂*D.e := by
          refine le_trans ?_ (h₂ ⟨D, hD⟩)
          rw [dz]
          gcongr
          · exact D.one_le
          · omega
        have b₃ := h₃ ⟨D, hD⟩
        simp only [List.sum_map_mul_left, dz] at b₃
        rw [B, av_step_sym h hκ hD T0 hs]
        let f (r : Scal ι × Word ι) : ℂ := av N κ D.Δ D.T r.1 (D.Θ*ev D.J (z++[.M q])) r.2
        calc _ ≤ D.T^(deg z+1)*(‖av N κ D.Δ D.T s (D.Θ*ev D.J (z++[.M q])) w‖
              +κ q*‖av N κ D.Δ D.T s (D.Θ*ev D.J (z++[.M q])) (.M q :: w)‖
              +D.T*(((next κ s (.M q :: w)).map fun r => ‖f r‖).sum
                +|t| *((extra σ κ s (.M q :: w)).map fun r => ‖f r‖).sum)) := by
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
              · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le]
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg T0]
                gcongr; exact norm_new_terms hκ h _ _ _
          _ ≤ _ := by
              rw [pow_succ] at b₃
              nlinarith [h₁ ⟨D, hD⟩, mul_le_mul_of_nonneg_left b₂ k.le]

/-- The first step, for the words that occur in the derivative of a test of the counts. Here Θ meets the matrix Δ_q. -/
theorem first_step_sym (q : ι) {s : Scal ι} (hs : s.Good) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Sym t σ K, ‖av N κ D.1.Δ D.1.T s (D.1.Θ*herm (D.1.Δ q)) [.M q, .M q]‖ ≤ C*D.1.e := by
  have core (r : Scal ι × Word ι) (h1 : r.1.Good) (h2 : 0 < deg r.2) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Sym t σ K, D.1.T*‖av N κ D.1.Δ D.1.T r.1 D.1.Θ r.2‖ ≤ C*D.1.e := by
    obtain ⟨C, C0, hC⟩ := core_sym (K := K) hκ h K r.2 r.1 [] h1 h2 (by simp)
    exact ⟨C, C0, fun D => by simpa using hC D⟩
  obtain ⟨C₁, C₁0, h₁⟩ := core (s, [.M q]) hs (by simp)
  obtain ⟨C₂, C₂0, h₂⟩ := core (s, [.M q, .M q]) hs (by simp)
  obtain ⟨C₃, C₃0, h₃⟩ := new_terms hκ h s hs [.M q, .M q] core
  refine ⟨C₁+κ q*C₂+C₃, by have := hκ q; positivity, fun ⟨D, hD⟩ => ?_⟩
  have T0 : 0 ≤ D.T := zero_le_one.trans D.one_le
  have k := hκ q
  have b₁ := (le_mul_of_one_le_left (norm_nonneg _) D.one_le).trans (h₁ ⟨D, hD⟩)
  have b₂ := (le_mul_of_one_le_left (norm_nonneg _) D.one_le).trans (h₂ ⟨D, hD⟩)
  have b₃ := h₃ ⟨D, hD⟩
  simp only [List.sum_map_mul_left] at b₃
  rw [av_step_sym h hκ hD T0 hs]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le,
    Complex.norm_real, Real.norm_of_nonneg T0]
  have := mul_le_mul_of_nonneg_left (norm_new_terms hκ h (next κ s [.M q, .M q]) (extra σ κ s [.M q, .M q]) fun r =>
    av N κ D.Δ D.T r.1 D.Θ r.2) T0
  nlinarith [mul_le_mul_of_nonneg_left b₂ k.le]

end symmetry

variable (h : ∑ a, N.e a^2 = 0)
include h

/-- The bound for all terms, for circular noise. -/
theorem core (L : ℕ) (w : Word ι) (s : Scal ι) (z : Word ι) (hs : s.Good) (hw : 0 < deg w) (hz : deg z+L = K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Setup ι K, D.T^(deg z+1)*‖av N κ D.Δ D.T s (D.Θ*ev D.J z) w‖ ≤ C*D.e :=
  (core_sym hκ (.circular h κ) L w s z hs hw hz).imp fun _ h => ⟨h.1, fun D => h.2 ⟨D, closed_zero _ _⟩⟩

/-- The first step for circular noise. -/
theorem first_step (q : ι) {s : Scal ι} (hs : s.Good) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Setup ι K, ‖av N κ D.Δ D.T s (D.Θ*herm (D.Δ q)) [.M q, .M q]‖ ≤ C*D.e :=
  (first_step_sym hκ (.circular h κ) q hs).imp fun _ h => ⟨h.1, fun D => h.2 ⟨D, closed_zero _ _⟩⟩

end SparseEdge.Pencil
