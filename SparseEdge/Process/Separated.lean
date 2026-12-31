module

public import SparseEdge.Matrix.UnitShift
public import SparseEdge.Process.FromTraces
public import SparseEdge.Rows.Correlation

@[expose] public section


/-! # Decorrelation at separated shifts

`correlation` proves it for shifts with `|z_r z_l - 1|` and `|conj z_r z_l - 1|` bounded below for r ≠ l, and with
`|z_r² - 1|` bounded below where the noise is circular (`Apart` in `Rows/Correlation`). At such shifts the resolvents
are nearly uncorrelated. `apart_of_limits` checks this for
fixed limiting shifts: they are distinct, no two are conjugate and circular noise occurs only away
from ±1. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.MicroLaw.Replace.Decor
open Drift Replace Process

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- **The correlation input for walk counts.** -/
theorem correlation {d : ℝ} (hd : 1 < d) {T a : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3)
    {z : Γ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ} (A : Apart z Z α g) : Correlation d T a z Z := by
  intro J _ _ η he
  exact corr_input (η := fun _ : Γ => η) hd (fun _ => he) A ht (ε := 1/8) (by norm_num)
    (by filter_upwards [slow] with n h; rwa [show (1/4-1/8 : ℝ) = 1/8 by norm_num]) scale

lemma unit_mul {x y : ℂ} (hx : ‖x‖ = 1) (h : x*y = 1) : y = conj x := by
  have e : conj x*x = 1 := by rw [Complex.conj_mul', hx]; norm_num
  calc y = conj x*x*y := by rw [e, one_mul]
    _ = conj x := by rw [mul_assoc, h, mul_one]

/-- The radial error is the distance to a unit vector, including at zero. -/
lemma circle_distance (x : ℂ) : ∃ y : ℂ, ‖y‖ = 1 ∧ ‖x-y‖ = |‖x‖-1| := by
  exact ⟨Signed.unitDir x, Signed.unit_dir x, Signed.radial_distance x⟩

/-- Separation only needs qualitative convergence of the directions. -/
theorem apart_of_limits {z : Γ → ℕ → ℂ} {v : Γ → ℂ} {Z : Γ → Noise} {α : ℝ} (hα : 0 < α) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (near : ∀ᶠ n : ℕ in atTop, ∀ r, |‖z r n‖-1| ≤ 1/(n:ℝ)^α)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ v r ≠ conj (v r)) : ∃ g, Apart z Z α g := by
  -- each small g is a gap for each of the finitely many products
  have gap : ∀ {x : ℕ → ℂ} {y : ℂ}, Tendsto x atTop (𝓝 y) → y ≠ 1 → ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, g ≤ ‖x n-1‖ := by
    intro x y h ne
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 ne))] with g hg
    exact ((h.sub_const 1).norm.eventually_const_lt hg.2).mono fun n h => h.le
  have bar := fun r => (Complex.continuous_conj.tendsto _).comp (converges r)
  have pair : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ r l, r ≠ l →
      ∀ᶠ n in atTop, g ≤ ‖z r n*z l n-1‖ ∧ g ≤ ‖conj (z r n)*z l n-1‖ := by
    refine eventually_all.2 fun r => eventually_all.2 fun l => ?_
    by_cases e : r = l
    · exact .of_forall fun g h => absurd e h
    filter_upwards [gap ((converges r).mul (converges l)) fun h => (distinct _ _ e).2 (by
        rw [unit_mul (hv r) h, Complex.conj_conj]),
      gap ((bar r).mul (converges l)) fun h => (distinct _ _ e).1 (by
        rw [unit_mul (by rw [RCLike.norm_conj]; exact hv r) h, Complex.conj_conj])] with g h h' _
    filter_upwards [h, h'] with n h h' using ⟨h, h'⟩
  have single : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ r, v r ≠ conj (v r) → ∀ᶠ n in atTop, g ≤ ‖z r n^2-1‖ := by
    refine eventually_all.2 fun r => ?_
    by_cases e : v r = conj (v r)
    · exact .of_forall fun g h => absurd e h
    filter_upwards [gap ((converges r).pow 2) fun h => e (unit_mul (hv r) (by rw [← pow_two]; exact h))] with g h _
    exact h
  obtain ⟨g, ⟨hp, hs⟩, g0⟩ := ((pair.and single).and self_mem_nhdsWithin).exists
  refine ⟨g, hα, g0, ?_, ?_, fun r => (kind r).imp_right fun ⟨k, h⟩ => ⟨k, hs r h⟩⟩
  · filter_upwards [near] with n h r
    obtain ⟨y, hy, e⟩ := circle_distance (z r n)
    exact ⟨y, hy, e.trans_le (h r)⟩
  · refine eventually_all.2 fun r => eventually_all.2 fun l => ?_
    by_cases e : r = l
    · exact .of_forall fun n h => absurd e h
    · exact (hp r l e).mono fun n h _ => h

end SparseEdge.MicroLaw.Replace.Decor
