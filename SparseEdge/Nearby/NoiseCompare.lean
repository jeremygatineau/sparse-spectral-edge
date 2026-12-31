module

public import SparseEdge.Nearby.NoiseLaw
public import SparseEdge.Noise.TypicalRates

@[expose] public section


/-! # The comparison of the two ends at one matrix size, for shifts which share their noise

`compare_scales` is `replacement_bound` for the law `shared`, at the scales of `Noise/TypicalRates`: with x =
n^(1/40) the entries have the size x^(-30), the time is at most x^5, and the auxiliary width is x^12. The
probability π of irregular samples and the correlation μ remain as hypotheses. All other errors are O(1/x). In
`compare_scales_weight` the test has a weight which depends on the coins. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}

/-- **Comparison of the two ends of the interpolation** for one matrix size, with a weight. -/
theorem compare_scales_weight {d x t μ π L ρ G δ : ℝ} {W W' : ℝ → (Fin n × Fin n → Bool) → ℝ}
    (hd : 1 < d) (hn : d < n) (hx : 1 ≤ x) (h40 : (n:ℝ) = x^40) (ht : 0 < t)
    (tx : t ≤ x^5) (he : ∀ l j, 0 < η l j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (up : ∀ l : Σ l, J l, η l.1 l.2 ≤ x) (big : 32*(1/d*(1+∑ l : Σ l, J l, (1+2/η l.1 l.2))) ≤ x)
    (z : Λ → ℂ) (Z : Γ → Noise)
    (typical : ∀ s ∈ Set.Ioo 0 t, shared o d (1/x^30) z Z n s
      ((Low η (ρ+3) \ Regular η (x^12) (1/x^39) (1/x^34) (x^17)).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 t, shared o d (1/x^30) z Z n s (skew o η Z) ≤ μ)
    (weight : Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) t G δ W W') :
    |sharedW o d (1/x^30) z Z n 0 (W 0) (fun Q => F (coords η Q))-sharedW o d (1/x^30) z Z n t (W t)
      (fun Q => F (coords η Q))| ≤ G*(rate η L ρ*(t*(μ+π))+rate η L ρ*(6+2*d+d^2)*x⁻¹)
        +t*(L*δ+√δ*((16*L^2*mass η ρ+1)/2)) := by
  have d0 : 0 < d := by linarith
  have x0 : 0 < x := by linarith
  have sd := Real.sqrt_pos.2 d0
  have dd := Real.sq_sqrt d0.le
  have n0 : (0:ℝ) < n := d0.trans hn
  have h20 : √(n:ℝ) = x^20 := by
    rw [h40, show x^40 = (x^20)^2 by ring, Real.sqrt_sq (by positivity)]
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  have wd := widths_le hx (Real.one_le_sqrt.2 hd.le)
  have a0 : 0 < 1/x^30 := by positivity
  have hn' : 0 < n := by exact_mod_cast n0
  have w2 : (1/(√d*(1/x^30)))^2 = 1/(d*(1/x^30)^2) := by rw [div_pow, mul_pow, dd, one_pow]
  have dP := tilt_deriv d0 hn.le
  have G0 : 0 ≤ G := (abs_nonneg _).trans (weight.bound 0 fun _ => false)
  simp only [shared_ev o d0 a0 z Z hn', h20] at typical corr
  simp only [sharedW_wev o d0 a0 z Z hn', h20]
  have key := replacement_bound_weight o he hF hρ (n := Fin n) (w := 1/(√d*(1/x^30))) (σ := 1/x^30/x^20)
    (g := d*(1/x^30)^2) (ν := 1/x^30*x^20) (ε := 1/x^9) (β := t/x^20+(t^2+2*d)/x^40) (D := d^2) (R := x^17)
    (P := fun s => (tilt d s n : ℝ)) (γ := fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (by positivity) (by positivity)
    ?_ (by scale) ?_ ?_ (by positivity) (by positivity) (fun l j => (up ⟨l, j⟩).trans (le_self_pow₀ hx (by decide))) ?_
    Z (baseQ d (1/x^30) z n) ht (continuous_iff_continuousAt.2 fun s => (dP s).continuousAt) (fun s _ => dP s)
    (fun s hs => ?_) typical corr weight
  · have err := errors_le (μ := μ+π) (C := 0) hx ht tx d0 le_rfl K0
    have g : (0:ℝ) ≤ 1/x^6+0/x^39 := by positivity
    have b := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right g) K0) ht.le).trans err) G0
    rw [add_zero] at b
    refine key.trans (le_trans (le_of_eq ?_) (add_le_add_left b (t*(L*δ+√δ*((16*L^2*mass η ρ+1)/2)))))
    ring
  · rw [Fintype.card_fin, h40]; exact le_of_eq (by field_simp)
  · exact le_of_eq_of_le (by field_simp) wd.1
  · exact le_of_eq_of_le (by field_simp) wd.2
  · rw [w2, show (1/x^30/x^20)^2 = (1/x^30)^2/x^40 by field_simp]
    exact off_le hx d0 (fun l : Σ l, J l => he l.1 l.2) big
  set q := (tilt d s n : ℝ)
  have q0 : 0 ≤ q := (tilt d s n).2.1
  have q1 : q ≤ 1 := (tilt d s n).2.2
  have hq : q ≤ d/n := tilt_le d0 hn.le hs.1.le
  have g0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
  have g1 : q*(1-q)/√n ≤ d*(1/x^30)^2 := by
    calc _ ≤ d/n/√n := by gcongr; exact (mul_le_of_le_one_right q0 (by linarith)).trans hq
      _ = _ := by rw [h20, h40]; field_simp
  refine ⟨q0, q1, by positivity, g1, ?_, ?_, ?_⟩
  · rw [w2, mul_one_div]; exact (div_le_one (by positivity)).2 g1
  · have e : q*(1-q)/√n*(1/(√d*(1/x^30)))^2 = n*q/d*(1-q) := by rw [w2, h20, h40]; field_simp
    have := tilt_match d0 hn.le hs.1.le hs.2.le
    rw [h20, h40] at this
    rwa [e, h40]
  · rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc _ ≤ d*(1/x^30)^2*(n*n*(d/n)) := by gcongr
      _ = d^2*(1/x^20) := by rw [h40]; field_simp
      _ ≤ d^2*1 := by gcongr; exact (div_le_one (by positivity)).2 (one_le_pow₀ hx)
      _ = _ := mul_one _

/-- **Comparison of the two ends of the interpolation** for one matrix size. -/
theorem compare_scales {d x t μ π L ρ : ℝ} (hd : 1 < d) (hn : d < n) (hx : 1 ≤ x) (h40 : (n:ℝ) = x^40) (ht : 0 < t)
    (tx : t ≤ x^5) (he : ∀ l j, 0 < η l j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (up : ∀ l : Σ l, J l, η l.1 l.2 ≤ x) (big : 32*(1/d*(1+∑ l : Σ l, J l, (1+2/η l.1 l.2))) ≤ x)
    (z : Λ → ℂ) (Z : Γ → Noise)
    (typical : ∀ s ∈ Set.Ioo 0 t, shared o d (1/x^30) z Z n s
      ((Low η (ρ+3) \ Regular η (x^12) (1/x^39) (1/x^34) (x^17)).indicator fun _ => 1) ≤ π)
    (corr : ∀ s ∈ Set.Ioo 0 t, shared o d (1/x^30) z Z n s (skew o η Z) ≤ μ) :
    |shared o d (1/x^30) z Z n 0 (fun Q => F (coords η Q))-shared o d (1/x^30) z Z n t (fun Q => F (coords η Q))| ≤
      rate η L ρ*(t*(μ+π))+rate η L ρ*(6+2*d+d^2)*x⁻¹ := by
  simpa [sharedW_one] using compare_scales_weight o hd hn hx h40 ht tx he hF hρ up big z Z typical corr (.one _ _ t)

end SparseEdge.Nearby.Shared
