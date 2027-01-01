module

public import SparseEdge.Nearby.FirstMoment

@[expose] public section


/-! # The first moment for all widths up to the time

The first moment of the regularized count (`Nearby.First.first_moment`) for every width 1 ≤ κ ≤ K(1+s), κ ≤ n^(1/16),
at a tilt 0 ≤ s ≤ n^(1/16) (`first_moment`). In the library the width is a constant or n^(1/16). Here it may also be n^θ. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace SparseEdge.Prediction.Early
open MicroLaw MicroLaw.Drift Resolvent Nearby.First

/-- The moments for the weight `gridWeight`, if the exponent β is small. -/
theorem grid_moments {d : ℝ} (hd : 1 < d) {s κ : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n)
    (k1 : ∀ n, 1 ≤ κ n) (kT : ∀ᶠ n : ℕ in atTop, κ n ≤ (n:ℝ)^(1/16:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ α α' β C y₀ : ℝ}
    (hρ : 0 < ρ) (β0 : 0 < β) (hβ : 100*β ≤ α) (hβ' : 100*β ≤ α') (hα : 200*α ≤ 1) (tail : TailAt d s κ z ρ α α' C y₀) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, Moments d s κ z ρ β D (fun n => gridWeight d s (z n) ρ α β n) := by
  obtain ⟨D, D1, h⟩ := frames hd hs k1 kT hz hρ β0 hβ hβ' hα tail
  have D0 : 0 ≤ D := by linarith
  have dp : 0 < d := by linarith
  have big : D ≤ 80*d*D := by nlinarith
  refine ⟨80*d*D, fun D' hD => ?_⟩
  have y0 {n} {w} (A : Sample n) : 0 ≤ height d (s n) (κ n) (shiftAt (z n) w n) A :=
    div_nonneg (Resolvent.reg_nonneg (zero_lt_one.trans_le (k1 n)) _) (zero_lt_one.trans_le (k1 n)).le
  constructor
  · filter_upwards [h] with n h w hw
    obtain ⟨⟨E, F, H⟩, -⟩ := h w hw
    refine (FiniteMean.mono fun A => ?_).trans (H.all.trans (big.trans hD))
    by_cases c : gridWeight d s (z n) ρ α β n A = 0
    · rw [c, zero_mul]; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [Set.indicator_of_mem (H.self A c)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (H.W1 A)).trans (pow_le_pow_left₀ (y0 A) (reg_mass H.k1 _).2 2)
  · filter_upwards [h] with n h w hw y hy
    obtain ⟨⟨E, F, H⟩, -⟩ := h w hw
    have yp : 0 < y := by linarith
    refine (FiniteMean.mono fun A => ?_).trans ((H.tail y (big.trans (hD.trans hy))).trans ?_)
    · by_cases c : gridWeight d s (z n) ρ α β n A = 0
      · rw [c, zero_mul]; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      by_cases l : y < height d (s n) (κ n) (shiftAt (z n) w n) A
      · have r := (reg_mass H.k1 (units d (s n) (shiftAt (z n) w n) A)).2
        rw [Set.indicator_of_mem (show A ∈ {A | y < height d (s n) (κ n) (shiftAt (z n) w n) A} from l),
          Set.indicator_of_mem (show A ∈ F ∩ _ from ⟨H.self A c, l.trans_le r⟩)]
        exact (mul_le_of_le_one_left (sq_nonneg _) (H.W1 A)).trans (pow_le_pow_left₀ (y0 A) r 2)
      · rw [Set.indicator_of_notMem (show A ∉ {A | y < height d (s n) (κ n) (shiftAt (z n) w n) A} from l), mul_zero]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    · have x1 := H.unit.x1
      have : 1/((n:ℝ)^β)^100 ≤ (n:ℝ)^(-β) := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ x1 (by norm_num))
      exact mul_le_mul (big.trans hD) (add_le_add le_rfl this) (by positivity) (D0.trans (big.trans hD))
  · filter_upwards [h, log_large hd β0] with n h l w w' hw hw'
    obtain ⟨⟨E, F, H⟩, -⟩ := h w hw
    obtain ⟨⟨E', F', H'⟩, -⟩ := h w' hw'
    refine (frame_pair H H' hd l.1 l.2).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    have np := H.unit.np
    have e : capOf β n/(n:ℝ)^β = (n:ℝ)^(-(β/2)) := by rw [capOf, ← Real.rpow_sub np]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg dp.le D0]) (by positivity)
  · filter_upwards [h] with n h w hw φ hφ v ⟨v0, hv⟩
    obtain ⟨⟨E, F, H⟩, rate⟩ := h w hw
    have e : (n:ℝ)^(-β) = 1/(n:ℝ)^β := by rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [e] at hv ⊢
    refine (first_moment_one H hd rate hφ v0 hv).trans ?_
    have xp := H.unit.xp
    have : 80*d*D/(n:ℝ)^β ≤ D'*(1/(n:ℝ)^β) := by rw [mul_one_div]; gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl this) (by positivity)) le_rfl
/-- **The first moment for finitely many widths and one weight.** -/
theorem first_moment {d : NNReal} (hd : 1 < (d:ℝ)) {ι : Type*} [Finite ι] {s : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) {κ : ι → ℕ → ℝ} {K : ℝ} (k1 : ∀ i n, 1 ≤ κ i n)
    (kT : ∀ i, ∀ᶠ n : ℕ in atTop, κ i n ≤ (n:ℝ)^(1/16:ℝ)) (kK : ∀ i n, κ i n ≤ K*(1+s n)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (W : ∀ n, Sample n → ℝ) (α β D : ℝ), 0 < β ∧ 0 < D ∧ Weighs d s z ρ α 40 W ∧ ∀ i, Moments d s (κ i) z ρ β D W := by
  have := Fintype.ofFinite ι
  have α0 : (0:ℝ) < 1/200 := by norm_num
  obtain ⟨C, y₀, α', -, -, α0', law⟩ := Nearby.tail hd hz ρ 40 K α0 (by norm_num)
  have tail i : TailAt d s (κ i) z ρ (1/200) α' C y₀ := law.mono fun n law w hw y hy => by
    rw [integral_indicator (Set.toFinite _).measurableSet]
    exact (law (s n) (hs n) (κ i n) ⟨k1 i n, kK i n⟩ w hw).1 y hy
  obtain ⟨β, β0, hβ, hβ'⟩ : ∃ β : ℝ, 0 < β ∧ 100*β ≤ 1/200 ∧ 100*β ≤ α' := by
    refine ⟨min (1/200) α'/100, by positivity, ?_, ?_⟩
    · have := min_le_left (1/200) α'; linarith
    · have := min_le_right (1/200) α'; linarith
  choose D₀ hD using fun i => grid_moments hd hs (k1 i) (kT i) hz hρ β0 hβ hβ' (by norm_num : 200*(1/200:ℝ) ≤ 1) (tail i)
  refine ⟨fun n => gridWeight d s (z n) ρ (1/200) β n, 1/200, β, ∑ i, |D₀ i|+1, β0, by positivity,
    ⟨fun n A => weight_nonneg A, fun n A => weight_le A, grid_lim hd hs hz hρ β0 hβ (by norm_num), ?_⟩,
    fun i => hD i _ ((le_abs_self _).trans ((single_le_sum (f := fun i => |D₀ i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans
      (by linarith)))⟩
  filter_upwards [units_large β0 hβ (by norm_num : 200*(1/200:ℝ) ≤ 1) 1000] with n U w hw A hA
  exact tame_self (s := s) U U.xB hA hw

end SparseEdge.Prediction.Early
