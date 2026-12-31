module

public import SparseEdge.Nearby.FirstLarge
public import SparseEdge.Nearby.FirstCouple
public import SparseEdge.Nearby.Tail

@[expose] public section


/-! # The first moment of the regularized count

`first_moment` and `first_moment_uniform` construct the weight. There is one weight W with values in [0,1], which tends to
one in probability, such that for each width up to a given bound the second moment and the tail of W Y_w² are controlled, and

    z_w E φ Tr M₂₁ = -n^(1/4) E φ + n^(-1/4) E φ Y_w² + O(n^(-1/4) (E W Y_w/κ + n^(-β)) + p E ∑ v_ij (|m_ij|+δ₀ x_j y_i))

for every complex function φ of the matrix with |φ| ≤ W, where v bounds the change of φ beyond that of W when one more bit is
set (`Moments`). The direction z is any number of the unit circle, and 1 and -1 are allowed. For φ = W one can take v = 0
(`changes_weight`), and for φ = W Φ the change of Φ (`changes_product`). The field `pair` bounds the last error if v is the
change of the log-determinant and of the capped count at another shift. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift

/-- Setting one more bit at a regular place changes φ at most by v more than W. -/
def Changes {n : ℕ} (d s κ : ℝ) (z : ℂ) (θ : ℝ) (W : Sample n → ℝ) (φ : Sample n → ℂ) (v : Sample n → Fin n → Fin n → ℝ) :
    Prop := (∀ A i j, 0 ≤ v A i j) ∧ ∀ A i j, ¬A i j = true → stepOf d n*‖cell κ (units d s z A) i j‖ ≤ θ →
      ‖φ (setBit A i j)-φ A‖ ≤ |W (setBit A i j)-W A|+v A i j

/-- The cap for the count in the regularized error. -/
def capOf (β : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(β/2)

/-- **The moments of the regularized count** with the weight W at the width κ, for the shifts z+w/√n with |w| ≤ ρ. -/
structure Moments (d : ℝ) (s κ : ℕ → ℝ) (z : ℕ → ℂ) (ρ β D : ℝ) (W : ∀ n, Sample n → ℝ) : Prop where
  second : ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
    ∫ A, W n A*height d (s n) (κ n) (shiftAt (z n) w n) A^2 ∂tiltedLaw d s n ≤ D
  tail : ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ y ≥ D,
    ∫ A, W n A*{A | y < height d (s n) (κ n) (shiftAt (z n) w n) A}.indicator
      (fun A => height d (s n) (κ n) (shiftAt (z n) w n) A^2) A ∂tiltedLaw d s n ≤ D*(1/y+(n:ℝ)^(-β))
  pair : ∀ᶠ n : ℕ in atTop, ∀ w w' : ℂ, ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ →
    (tilt d (s n) n : ℝ)*∫ A, W n A*pairTotal (κ n) (capOf β n) (stepOf d n) (units d (s n) (shiftAt (z n) w n) A)
      (units d (s n) (shiftAt (z n) w' n) A) ∂tiltedLaw d s n ≤
    (n:ℝ)^(-(1/4):ℝ)*(6*√d*(∫ A, W n A*pairMean (κ n) (units d (s n) (shiftAt (z n) w n) A)
      (units d (s n) (shiftAt (z n) w' n) A) ∂tiltedLaw d s n)+D*(n:ℝ)^(-(β/2)))
  trace : ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ φ : Sample n → ℂ, (∀ A, ‖φ A‖ ≤ W n A) →
    ∀ v, Changes d (s n) (κ n) (shiftAt (z n) w n) ((n:ℝ)^(-β)) (W n) φ v →
    ‖shiftAt (z n) w n*∫ A, φ A*crossTrace (κ n) (units d (s n) (shiftAt (z n) w n) A) ∂tiltedLaw d s n
      +((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂tiltedLaw d s n
      -((n:ℝ)^(-(1/4):ℝ) : ℝ)*∫ A, φ A*((height d (s n) (κ n) (shiftAt (z n) w n) A^2 : ℝ) : ℂ) ∂tiltedLaw d s n‖ ≤
    (n:ℝ)^(-(1/4):ℝ)*(2*(∫ A, W n A*height d (s n) (κ n) (shiftAt (z n) w n) A ∂tiltedLaw d s n)/κ n+D*(n:ℝ)^(-β))
      +4*((tilt d (s n) n : ℝ)*∫ A, extra (κ n) (stepOf d n) (units d (s n) (shiftAt (z n) w n) A) (v A) ∂tiltedLaw d s n)

lemma Regime.one_le {s κ : ℕ → ℝ} (R : Regime s κ) (n : ℕ) : 1 ≤ κ n := by
  rcases R.width with ⟨k, k1, h⟩ | h
  · rw [h]; exact k1
  · rw [h]; exact le_max_left _ _

lemma Regime.le {s κ : ℕ → ℝ} (R : Regime s κ) : ∀ᶠ n : ℕ in atTop, κ n ≤ (n:ℝ)^(1/16:ℝ) := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  rcases R.width with ⟨k, k1, h⟩ | h
  · filter_upwards [t.eventually_ge_atTop k] with n hn using (h n).trans_le hn
  · filter_upwards [t.eventually_ge_atTop 1] with n hn
    rw [h]; exact max_le hn le_rfl

/-- The largest change of the log-determinant and of the capped count is at most n^β. -/
lemma log_large {d β : ℝ} (hd : 1 < d) (β0 : 0 < β) : ∀ᶠ n : ℕ in atTop,
    1 ≤ capOf β n ∧ Real.log ((1+stepOf d n)^2+stepOf d n^2)/2+3*capOf β n ≤ (n:ℝ)^β := by
  have t := (tendsto_rpow_atTop (half_pos β0)).comp tendsto_natCast_atTop_atTop
  have l := ((isLittleO_log_rpow_atTop β0).comp_tendsto tendsto_natCast_atTop_atTop).bound (by norm_num : (0:ℝ) < 1/4)
  have t' := (tendsto_rpow_atTop β0).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 12, l, t'.eventually_ge_atTop 100, eventually_ge_atTop 1] with n h1 h2 h3 n1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  have np : (0:ℝ) < n := by linarith
  simp only [Function.comp_apply] at h2 h3
  have e : (n:ℝ)^β = capOf β n^2 := by rw [capOf, ← Real.rpow_natCast, ← Real.rpow_mul np.le]; norm_num
  have h1 : 12 ≤ capOf β n := h1
  refine ⟨by linarith, ?_⟩
  have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have sn : stepOf d n ≤ n := by
    have a : Closing.scale n = (n:ℝ)^(-(3/4):ℝ) := by
      rw [Closing.scale, ite_eq_right (by rintro rfl; simp at np)]; scale []
    rw [stepOf, a, Real.rpow_neg np.le, ← div_eq_mul_inv, one_div_div]
    calc _ ≤ (n:ℝ)^(3/4:ℝ) := div_le_self (by positivity) s1
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      _ = n := Real.rpow_one _
  have s0 : 0 ≤ stepOf d n := by unfold stepOf; have := Closing.scale_pos n; positivity
  have b : (1+stepOf d n)^2+stepOf d n^2 ≤ 5*n^2 := by nlinarith
  have c := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at c
  have l5 : Real.log 5 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  rw [Real.norm_of_nonneg (Real.log_nonneg n1), Real.norm_of_nonneg (by positivity)] at h2
  push_cast at c
  have : 3*capOf β n ≤ (n:ℝ)^β/4 := by rw [e]; nlinarith
  linarith

/-- The tail bound in the form used here. The rate is the same for all widths up to K(1+s). -/
lemma tail_at {d : NNReal} (hd : 1 < (d:ℝ)) (K : ℝ) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (ρ : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α < 1/20) :
    ∃ C y₀ α' : ℝ, 0 < α' ∧ ∀ s κ : ℕ → ℝ, Regime s κ → (∀ n, κ n ≤ K*(1+s n)) → TailAt d s κ z ρ α α' C y₀ := by
  obtain ⟨C, y₀, α', -, -, α0', law⟩ := Nearby.tail hd hz ρ 40 K α0 α1.le
  refine ⟨C, y₀, α', α0', fun s κ R hK => law.mono fun n law w hw y hy => ?_⟩
  rw [integral_indicator (Set.toFinite _).measurableSet]
  exact (law (s n) (R.tilt n) (κ n) ⟨R.one_le n, hK n⟩ w hw).1 y hy

/-- The moments for the weight `gridWeight`, if the exponent β is small. -/
theorem grid_moments {d : ℝ} (hd : 1 < d) {s κ : ℕ → ℝ} (R : Regime s κ) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ α α' β C y₀ : ℝ}
    (hρ : 0 < ρ) (β0 : 0 < β) (hβ : 100*β ≤ α) (hβ' : 100*β ≤ α') (hα : 200*α ≤ 1) (tail : TailAt d s κ z ρ α α' C y₀) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, Moments d s κ z ρ β D (fun n => gridWeight d s (z n) ρ α β n) := by
  obtain ⟨D, D1, h⟩ := frames hd R.tilt R.one_le R.le hz hρ β0 hβ hβ' hα tail
  have D0 : 0 ≤ D := by linarith
  have dp : 0 < d := by linarith
  have big : D ≤ 80*d*D := by nlinarith
  refine ⟨80*d*D, fun D' hD => ?_⟩
  have y0 {n} {w} (A : Sample n) : 0 ≤ height d (s n) (κ n) (shiftAt (z n) w n) A :=
    div_nonneg (Resolvent.reg_nonneg (zero_lt_one.trans_le (R.one_le n)) _) (zero_lt_one.trans_le (R.one_le n)).le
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

/-- **The first moment of the regularized count**, with one weight for all widths up to K(1+s). -/
theorem first_moment_uniform {d : NNReal} (hd : 1 < (d:ℝ)) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) (K : ℝ)
    {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) : ∃ (W : ∀ n, Sample n → ℝ) (α β : ℝ), 0 < β ∧ Weighs d s z ρ α 40 W ∧
      ∀ κ, Regime s κ → (∀ n, κ n ≤ K*(1+s n)) → ∃ D₀ : ℝ, ∀ D ≥ D₀, Moments d s κ z ρ β D W := by
  have α0 : (0:ℝ) < 1/200 := by norm_num
  obtain ⟨C, y₀, α', α0', tail⟩ := tail_at hd K hz ρ α0 (by norm_num : (1/200:ℝ) < 1/20)
  obtain ⟨β, β0, hβ, hβ'⟩ : ∃ β : ℝ, 0 < β ∧ 100*β ≤ 1/200 ∧ 100*β ≤ α' := by
    refine ⟨min (1/200) α'/100, by positivity, ?_, ?_⟩
    · have := min_le_left (1/200) α'; linarith
    · have := min_le_right (1/200) α'; linarith
  refine ⟨fun n => gridWeight d s (z n) ρ (1/200) β n, 1/200, β, β0, ?_, fun κ R hK =>
    grid_moments hd R hz hρ β0 hβ hβ' (by norm_num : 200*(1/200:ℝ) ≤ 1) (tail s κ R hK)⟩
  refine ⟨fun n A => weight_nonneg A, fun n A => weight_le A, grid_lim hd hs hz hρ β0 hβ (by norm_num), ?_⟩
  filter_upwards [units_large β0 hβ (by norm_num : 200*(1/200:ℝ) ≤ 1) 1000] with n U w hw A hA
  exact tame_self (s := s) U U.xB hA hw

/-- The first moment for finitely many widths and one weight. -/
theorem first_moment {d : NNReal} (hd : 1 < (d:ℝ)) {ι : Type*} [Finite ι] {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n)
    {κ : ι → ℕ → ℝ} (R : ∀ i, Regime s (κ i)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (W : ∀ n, Sample n → ℝ) (α β D : ℝ), 0 < β ∧ 0 < D ∧ Weighs d s z ρ α 40 W ∧ ∀ i, Moments d s (κ i) z ρ β D W := by
  have := Fintype.ofFinite ι
  choose K hK using fun i => (R i).slow
  have le (f : ι → ℝ) (i : ι) : f i ≤ ∑ i, |f i| :=
    (le_abs_self _).trans (single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_univ i))
  obtain ⟨W, α, β, β0, hW, h⟩ := first_moment_uniform hd hs (∑ i, |K i|) hz hρ
  choose D₀ hD using fun i => h (κ i) (R i) fun n => (hK i n).trans
    (mul_le_mul_of_nonneg_right (le K i) (by linarith [(hs n).1]))
  exact ⟨W, α, β, ∑ i, |D₀ i|+1, β0, by positivity, hW, fun i => hD i _ (by linarith [le D₀ i])⟩

/-! ### Forms of the statement -/

section
variable {n : ℕ} {d s κ θ : ℝ} {z : ℂ} {W : Sample n → ℝ}

/-- The weight itself. -/
lemma changes_weight : Changes d s κ z θ W (fun A => (W A : ℂ)) (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => le_rfl, fun A i j _ _ => by rw [← Complex.ofReal_sub, Complex.norm_real, add_zero]; exact le_rfl⟩

/-- The product of W with a function Φ bounded by one. -/
lemma changes_product (W0 : ∀ A, 0 ≤ W A) {Φ : Sample n → ℂ} (h : ∀ A, ‖Φ A‖ ≤ 1) :
    Changes d s κ z θ W (fun A => (W A : ℂ)*Φ A)
      (fun A i j => if A i j = true then 0 else W A*‖Φ (setBit A i j)-Φ A‖) := by
  refine ⟨fun A i j => ?_, fun A i j b _ => ?_⟩
  · dsimp only; split_ifs; exacts [le_rfl, mul_nonneg (W0 A) (norm_nonneg _)]
  · dsimp only; rw [ite_eq_right b]
    have e : (W (setBit A i j) : ℂ)*Φ (setBit A i j)-W A*Φ A =
        ((W (setBit A i j)-W A : ℝ) : ℂ)*Φ (setBit A i j)+(W A : ℂ)*(Φ (setBit A i j)-Φ A) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_right (norm_nonneg _) (h _)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W0 A)]

lemma extra_zero (δ₀ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) : extra κ δ₀ P (fun _ _ => 0) = 0 := by simp [extra]
end

end SparseEdge.Nearby.First
