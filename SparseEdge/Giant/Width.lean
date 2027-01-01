module

public import SparseEdge.Giant.InverseSize

@[expose] public section


/-! # The diagonal of the resolvent at a coarse width

Let b = n^(-γ) for a small γ > 0. For shifts that tend to the unit circle at a polynomial rate, all diagonal entries of the
resolvent of M at the width b are at most one with high probability (`diagonal_small`). At a unit shift the trace is of
order b^(1/3) by the cubic equation for its mean, and the diagonal entries are at most n^ε times larger (`diagonal_width`).
A change of the shift by at most b costs a factor 3 (`diag_near`). No local law is needed at this width. -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Resolvent Green Green.Micro
variable {d : ℝ} {z : ℕ → ℂ}

/-- The mean trace at a unit shift and a coarse width. -/
lemma trace_mean (hd : 1 < d) {γ : ℝ} (hγ : 0 < γ) (g : γ ≤ 1/24) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
    ∫ A, normTrace n ((n:ℝ)^(-γ)) (shifted d z A) ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤ 2*(n:ℝ)^(-(γ/3)) := by
  have dd : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d (by linarith)
  have hd' : 1 < ((d.toNNReal : ℝ≥0) : ℝ) := by rwa [dd]
  obtain ⟨Ω, m, P, hP, ⟨M⟩⟩ := exists_bernoulliModel d.toNNReal
  obtain ⟨δ, δ0, disc⟩ := coarse_discrepancy M hd' (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [disc, eventually_gt_atTop 0, power_big hγ δ⁻¹] with n disc hn big z hz
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set t := (n:ℝ)^(-(γ/3)) with ht
  have t0 : 0 < t := by positivity
  have t3 : (n:ℝ)^(-γ) = t^3 := by rw [ht, ← rpow_mul_natCast n0.le]; congr 1; push_cast; ring
  have a := (abs_le.1 (disc z hz ((n:ℝ)^(-γ)) (by positivity)
    (by rw [rpow_neg n0.le]; exact inv_le_of_inv_le₀ δ0 big) (by
      rw [← rpow_mul_natCast n0.le, one_div, ← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le n1 (by push_cast; linarith)))).1
  rw [t3] at a ⊢
  set b := sizeMean M z n (t^3)
  have bp : 0 < b := mean_pos M _ _ (by positivity)
  rw [discrepancy, neg_le_iff_add_nonneg, ← sub_nonneg] at a
  have a' : 0 ≤ (1/2*(t^3+b^3)+(t^3-coeff d.toNNReal*b^3))/(t^3+b^3) := by
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]; linarith
  have a'' := (div_nonneg_iff.1 a').resolve_right fun c => absurd c.2 (not_le.2 (by positivity))
  have l : b ≤ 2*t := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right (one_le_coeff hd') (pow_pos bp 3).le, pow_pos t0 3, a''.1]
  have e : ∫ ω, resolventMean (M.singular z) (t^3) n ω ∂P =
      ∫ A, normTrace n (t^3) (shifted d z A) ∂bernoulliMatrix n (edgeProb d.toNNReal n) := by
    simp only [M.resolventMean_eq z (pow_pos t0 3), dd]
    exact Green.model_mean M fun A => normTrace n (t^3) (shifted d z A)
  rw [← e]
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ t^3)).trans l

/-- **The diagonal at a coarse width.** -/
theorem diagonal_small (hd : 1 < d) {α γ : ℝ} (hγ : 0 < γ) (g : γ ≤ 1/24) (gα : γ ≤ α)
    (hz : ∀ᶠ n : ℕ in atTop, |‖z n‖-1| ≤ (n:ℝ)^(-α)) :
    ∀ᶠ x in sparse d, ∀ i, (res ((x.1:ℝ)^(-γ)) (shifted d (z x.1) x.2) (.inr i) (.inr i)).im ≤ 1 := by
  choose u u1 hu using fun n => unit_near (z n)
  have hε : 0 < γ/12 := by positivity
  have width := diagonal_width hd one_pos (z := u) (.of_forall fun n => ⟨u n, u1 n, by simp⟩)
    (η := fun n : ℕ => (n:ℝ)^(-γ)) (by filter_upwards [eventually_gt_atTop 0] with n hn; positivity) hε
  have tr : ∀ᶠ x in sparse d, normTrace x.1 ((x.1:ℝ)^(-γ)) (shifted d (u x.1) x.2) ≤ (x.1:ℝ)^(γ/12)*(2*(x.1:ℝ)^(-(γ/3))) := by
    refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop))
    filter_upwards [trace_mean hd hγ g, eventually_gt_atTop 0] with n h hn
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    refine (markov (fun A => normTrace_nonneg (by positivity) _ n0.le) (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_right (h (u n) (u1 n)) (by positivity)).trans_eq ?_
    rw [Function.comp_apply, rpow_neg n0.le (γ/12)]; field_simp
  filter_upwards [width, tr, tendsto_index.eventually hz, tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually (power_big hε 12)] with ⟨n, A⟩ w t hz hn big i
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b0 : 0 < (n:ℝ)^(-γ) := by positivity
  have near := diag_near b0 (Q := shifted d (z n) A) (N := shifted d (u n) A) (fun v => by
    have e : lift (shifted d (u n) A) v-lift (shifted d (z n) A) v = (z n-u n) • v := by
      have : shifted d (u n) A = shifted d (z n) A+(z n-u n) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases h : i = j
        · subst h; simp [shifted]
        · simp [shifted, h]
      rw [this]; simp [lift, map_add]
    rw [e, norm_smul]
    gcongr
    exact (hu n).trans (hz.trans (rpow_le_rpow_of_exponent_le n1 (by linarith)))) i
  have w := w (.inr i)
  set y := (n:ℝ)^(γ/12) with hy
  have y0 : 0 < y := by positivity
  have k (m : ℕ) (β : ℝ) (h : β = -(m*(γ/12))) : (n:ℝ)^β = (y^m)⁻¹ := by
    rw [h, hy, ← rpow_mul_natCast n0.le, ← rpow_neg n0.le]; congr 1; ring
  rw [k 4 (-(γ/3)) (by push_cast; ring)] at t
  have b12 := k 12 (-γ) (by push_cast; ring)
  have ny : y^14 ≤ n := by
    rw [hy, ← rpow_mul_natCast n0.le]
    exact (rpow_le_rpow_of_exponent_le n1 (by push_cast; linarith)).trans_eq (rpow_one _)
  have f1 : 1/((n:ℝ)*(n:ℝ)^(-γ)) ≤ (y^2)⁻¹ := by
    rw [b12, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = y^14 := by ring
      _ ≤ _ := ny
  have f2 : (n:ℝ)^(-γ) ≤ (y^2)⁻¹ := by
    rw [b12]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have f3 : y*(2*(y^4)⁻¹) ≤ 2*(y^2)⁻¹ := by
    have : (y^3)⁻¹ ≤ (y^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc _ = 2*(y^3)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  rw [add_div] at w
  change _ ≤ y*(1/_+normTrace n ((n:ℝ)^(-γ)) (shifted d (u n) A)+_) at w
  have : y*(1/((n:ℝ)*(n:ℝ)^(-γ))+normTrace n ((n:ℝ)^(-γ)) (shifted d (u n) A)+(n:ℝ)^(-γ)) ≤ y*(4*(y^2)⁻¹) := by
    gcongr; linarith
  have last : y*(4*(y^2)⁻¹) ≤ 1/3 := by
    rw [show y*(4*(y^2)⁻¹) = 4/y by field_simp, div_le_iff₀ y0]; linarith
  linarith

end SparseEdge.Giant
