module

public import SparseEdge.Giant.Comparison

@[expose] public section


/-! # The giant component at the shifts of the joint limit

If the shifts converge to a point of the unit circle at the rate n^(-1/2), then M is invertible with high probability by the
law of the first point. The block M[H,H] of the giant component H is then invertible too, since the number of its singular
values up to a is at most that of M for every a (`giant_regular`). -/
open Finset Matrix Real MeasureTheory Filter Topology Asymptotics
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro MicroLaw MicroLaw.Closing
variable {d p : ℝ} {z : ℕ → ℂ} {v : ℂ} {w : ℝ}

/-- These shifts tend to the unit circle at a polynomial rate. -/
lemma Shift.circle (hz : Shift z v w) : (fun n : ℕ => ‖z n‖-1) =O[atTop] fun n => (n:ℝ)^(-(1/4):ℝ) := by
  refine .of_bound 1 (hz.near.mono fun n ⟨u, u1, hu⟩ => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul, rpow_neg n.cast_nonneg, ← one_div]
  have := (abs_norm_sub_norm_le _ _).trans hu
  rwa [u1] at this

/-- **Both matrices are invertible.** -/
theorem giant_regular (hd : 1 < d) (h : Root d p) (hz : Shift z v w) : ∀ᶠ x in sparse d,
    (∀ j, 0 < singularValues (shifted d (z x.1) x.2) j) ∧
    (∀ j, 0 < singularValues (shifted d (z x.1) (part x.2 (giant x.2))) j) ∧
    (∀ a : ℝ, 0 ≤ a → count (shifted d (z x.1) (part x.2 (giant x.2))) a ≤ count (shifted d (z x.1) x.2) a) := by
  obtain ⟨C, -, all⟩ := giant_all hd h
  have lim : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by simpa [hz.unit] using hz.lim.norm
  filter_upwards [all, tendsto_index.eventually (annulus_of hd lim), least_power hd hz one_pos,
    tendsto_index.eventually (eventually_gt_atTop 0)] with ⟨n, A⟩ all an low hn
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have less (a : ℝ) (ha : 0 ≤ a) := (all _ an a ha).1
  have zero : count (shifted d (z n) A) 0 = 0 := by
    by_contra c
    obtain ⟨V, hk, hV⟩ := (small_iff (shifted d (z n) A) le_rfl).2 (Nat.one_le_iff_ne_zero.2 c)
    have : Nontrivial V := Module.finrank_pos_iff.1 hk
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have k := (low u).trans (hV u u.2)
    rw [zero_mul] at k
    exact hu (Subtype.ext (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right k (mul_pos (by positivity) (scale_pos' n)))))
  have pos {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : count Q 0 = 0) (j) : 0 < singularValues Q j := by
    refine (Real.sqrt_nonneg _).lt_of_ne' fun c => ?_
    exact (card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ j, c.le⟩⟩).ne' hQ
  exact ⟨pos zero, pos (Nat.eq_zero_of_le_zero ((less 0 le_rfl).trans_eq zero)), less⟩

end SparseEdge.Giant
