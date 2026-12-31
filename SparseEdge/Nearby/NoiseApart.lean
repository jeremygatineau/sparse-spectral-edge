module

public import SparseEdge.Nearby.NoiseCorrelation
public import SparseEdge.Process.Separated

@[expose] public section


/-! # Admissible tests and separated directions

`tame_test`: a flat function of the score times a smooth compactly supported function of all counts is a test of the
comparison. `apart_of_limits`: the separation of the shifts in `Nearby/NoiseCorrelation` follows from the convergence of
the directions. Shifts with one circular noise near v need v² ≠ 1, since their product tends to v². -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] (o : Λ → Γ)

/-- A flat function of the score times a compactly supported function of the counts is admissible. -/
theorem tame_test {g : ℝ → ℝ} (hg : Flat g) {F : (Λ → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ L ρ, 0 ≤ ρ ∧ Tame (J := fun _ : Λ => Unit) (fun x => g (x (.inr ()))*F fun l => x (.inl ⟨l, ()⟩)) L ρ := by
  have fl : Flat fun x : Slot (fun _ : Λ => Unit) → ℝ => g (x (.inr ()))*F fun l => x (.inl ⟨l, ()⟩) :=
    (hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot (fun _ : Λ => Unit) => ℝ) (.inr ()))).mul
      ((flat_compact hF hs).comp (ContinuousLinearMap.pi fun l =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot (fun _ : Λ => Unit) => ℝ) (.inl ⟨l, ()⟩)))
  choose C hC using fl.2
  have C0 k : 0 ≤ C k := (norm_nonneg _).trans (hC k 0)
  obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.exists_norm_le
  refine ⟨∑ k ∈ range 4, C k, |ρ|, abs_nonneg _, fl.1, fun k hk x => (hC k x).trans
    (single_le_sum (fun k _ => C0 k) (mem_range.2 (by omega))), fun x l hl => ?_⟩
  refine mul_eq_zero_of_right _ (by_contra fun ne => hl.not_ge ?_)
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun l => x (.inl ⟨l, ()⟩)) l.1).trans
    ((hρ _ (subset_tsupport _ ne)).trans (le_abs_self _)))

/-- Separation of the shifts follows from the convergence of the directions. -/
theorem apart_of_limits {z : Λ → ℕ → ℂ} {v : Γ → ℂ} {Z : Γ → Noise} {α : ℝ} (hα : 0 < α) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ l, Tendsto (z l) atTop (𝓝 (v (o l))))
    (near : ∀ᶠ n : ℕ in atTop, ∀ l, ∃ c : ℂ, ‖c‖ = 1 ∧ ‖z l n-c‖ ≤ 1/(n:ℝ)^α)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ v r ≠ conj (v r)) : ∃ g, Apart o z Z α g := by
  have gap {x : ℕ → ℂ} {y : ℂ} (h : Tendsto x atTop (𝓝 y)) (ne : y ≠ 1) :
      ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, g ≤ ‖x n-1‖ := by
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 ne))] with g hg
    exact ((h.sub_const 1).norm.eventually_const_lt hg.2).mono fun n h => h.le
  have flip {x y : ℂ} (hx : ‖x‖ = 1) (h : x*y = 1) : x = conj y := by
    rw [Decor.unit_mul hx h, Complex.conj_conj]
  have pair : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ l m, ∀ᶠ n in atTop,
      (o l ≠ o m → g ≤ ‖z l n*z m n-1‖ ∧ g ≤ ‖conj (z l n)*z m n-1‖) ∧
      (o l = o m → Z (o l) = realNoise ∨ Z (o l) = complexNoise ∧ g ≤ ‖z l n*z m n-1‖) := by
    refine eventually_all.2 fun l => eventually_all.2 fun m => ?_
    have lim := (converges l).mul (converges m)
    by_cases e : o l = o m
    · rcases kind (o l) with k | ⟨k, ne⟩
      · exact .of_forall fun g => .of_forall fun n => ⟨fun h => absurd e h, fun _ => .inl k⟩
      · filter_upwards [gap lim fun h => ne ((flip (hv _) h).trans (by rw [e]))] with g h
        exact h.mono fun n h => ⟨fun h => absurd e h, fun _ => .inr ⟨k, h⟩⟩
    · filter_upwards [gap lim fun h => (distinct _ _ e).2 (flip (hv _) h),
        gap (((Complex.continuous_conj.tendsto _).comp (converges l)).mul (converges m)) fun h => (distinct _ _ e).1
          ((starRingEnd ℂ).injective (flip (by rw [RCLike.norm_conj]; exact hv _) h))] with g h h'
      filter_upwards [h, h'] with n h h' using ⟨fun _ => ⟨h, h'⟩, fun h => absurd h e⟩
  obtain ⟨g, hg, g0⟩ := (pair.and self_mem_nhdsWithin).exists
  have all := eventually_all.2 fun l => eventually_all.2 fun m => hg l m
  exact ⟨g, hα, g0, near, all.mono fun n h l m => (h l m).1,
    all.mono fun n h l m => (h l m).2⟩

end SparseEdge.Nearby.Shared
