module

public import SparseEdge.Limit.MatchedDiagonal

@[expose] public section


open Matrix Metric Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby Resolvent
variable {k : ℕ} {R r : ℝ} {w : Fin k → ℂ}

namespace MatchedList
variable {A B : MatchedList k R w} {s : ℕ → ℕ} {F G : ℂ → ℂ → ℂ}

lemma KernelLimit.diag_cont (h : A.KernelLimit r s F) :
    ContinuousOn (fun x => F x (conj x)) (ball 0 r) := by
  apply h.cont.comp (f := fun x => (x,conj x)) (by fun_prop)
  intro x hx
  have m := (mem_ball_zero_iff.mp hx).le
  exact mem_closedBall_zero_iff.mpr (max_le m (by simpa using m : ‖conj x‖ ≤ r))

variable (A B) (inj : Function.Injective w) (hr : 0 < r) (lt : r < R)
  {D : Set ℂ} (dense : Dense D) {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (b0 : Tendsto b atTop (𝓝 0))
  (agree : ∀ x ∈ D, ∀ j, Tendsto (fun n => A.countAt n x (b j)-B.countAt n x (b j)) atTop (𝓝 0))

include inj hr lt in
/-- A single extraction works for all pairs whose limits are inside the inner disk. -/
theorem entry_subseq (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ H : Fin k → Fin k → ℂ,
      ∀ i j, ‖w i‖ < r → ‖w j‖ < r →
        Tendsto (fun n => A.entry (s (t n)) i j) atTop (𝓝 (H i j)) := by
  obtain ⟨t,ht,F,h⟩ := A.extract hr lt s
  exact ⟨t,ht,fun i j => F (w i) (conj (w j))/(rootWeight w i*conj (rootWeight w j)),
    fun _ _ hi hj => h.entry_limit (hs.comp ht.tendsto_atTop) inj hi hj⟩

include inj hr lt dense hb b0 agree

/-- Both lists converge on one subsequence to the same normalized overlaps.
The dense set can include limiting roots. -/
theorem common_subseq (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ H : Fin k → Fin k → ℂ,
      ∀ i j, ‖w i‖ < r → ‖w j‖ < r →
        Tendsto (fun n => A.entry (s (t n)) i j) atTop (𝓝 (H i j)) ∧
        Tendsto (fun n => B.entry (s (t n)) i j) atTop (𝓝 (H i j)) := by
  obtain ⟨t,ht,F,h⟩ := A.extract hr lt s
  obtain ⟨u,hu,G,g⟩ := B.extract hr lt (s ∘ t)
  have lim := (hs.comp ht.tendsto_atTop).comp hu.tendsto_atTop
  have f := h.subseq hu.tendsto_atTop
  have d := dense.sdiff_finite (finite_range w)
  have e {a b' : ℂ} (ha : ‖a‖ < r) (hc : ‖b'‖ < r) := recover_kernel (D := ball (0:ℂ) r ∩ (D \ range w)) f.hol g.hol f.diag_cont g.diag_cont
    (fun x hx => isOpen_ball.inter_closure ⟨hx,d x⟩) inter_subset_left
    (fun x hx => f.same_diag g lim lt (mem_ball_zero_iff.mp hx.1) hx.2.2 hb b0 (agree x hx.2.1)) ha hc
  refine ⟨t ∘ u,ht.comp hu,fun i j => F (w i) (conj (w j))/(rootWeight w i*conj (rootWeight w j)),
    fun i j hi hj => ⟨f.entry_limit lim inj hi hj,?_⟩⟩
  have bLimit := g.entry_limit lim inj hi hj
  rw [← e hi hj] at bLimit
  exact bLimit

/-- Asymptotically equal counts determine every matched interior entry. -/
theorem entry_sub {i j : Fin k} (hi : ‖w i‖ < r) (hj : ‖w j‖ < r) :
    Tendsto (fun n => A.entry n i j-B.entry n i j) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨t,_,H,h⟩ := A.common_subseq B inj hr lt dense hb b0 agree s hs
  obtain ⟨a,c⟩ := h i j hi hj
  exact ⟨t,by simpa using a.sub c⟩
end MatchedList
end SparseEdge.Limit
