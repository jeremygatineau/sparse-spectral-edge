module

public import SparseEdge.Nearby.NoiseCompare
public import SparseEdge.Nearby.NoiseTypical

@[expose] public section


/-! # The replacement for shared noise from its two inputs

`replacement_of_trace` treats shifts which share their noise. Its
inputs are the tail of the count at the auxiliary width x^12, x = n^(1/40), which concerns one shift at a time, and the
correlation of the lower rows. The test is any tame function of all counts and of the score. In
`replacement_of_trace_weight` it carries a weight which depends on the time and on the coins, with small errors. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] (o : Λ → Γ)

/-- **The replacement for shared noise**, from the tail of the count at the auxiliary width and the correlation,
with a weight whose errors δ are small (`Weight`). -/
theorem replacement_of_trace_weight {J : Λ → Type*} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ}
    {T a : ℕ → ℝ} {d α : ℝ} (hd : 1 < d) (hα : 0 < α) (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3)
    (z v : Λ → ℕ → ℂ) (hv : ∀ l n, ‖v l n‖ = 1) (near : ∀ᶠ n in atTop, ∀ l, ‖z l n-v l n‖ ≤ 1/(n:ℝ)^α)
    (he : ∀ l j, 0 < η l j) {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ) (tame : Tame F L ρ) (Z : Γ → Noise)
    (wide : ∀ l, WideTrace d T a (fun _ : Γ => z l) Z) {μ : ℕ → ℝ} (hμ : Tendsto (fun n => T n*μ n) atTop (𝓝 0))
    (corr : ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n), shared o d (a n) (fun l => z l n) Z n s (skew o η Z) ≤ μ n)
    {G : ℝ} {δ : ℕ → ℝ} {W W' : ∀ n, ℝ → (Fin n × Fin n → Bool) → ℝ}
    (weight : ∀ᶠ n in atTop, Weight (fun s => (tilt d s n : ℝ)) (fun s => (tilt d s n : ℝ)*(1-tilt d s n)/√n) (T n)
      G (δ n) (W n) (W' n))
    (hδ : Tendsto (fun n => T n*δ n) atTop (𝓝 0)) (hδ' : Tendsto (fun n => T n*√(δ n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∫ w, W n 0 (fun k => w k.1 k.2)*
        F (Sum.elim (fun l => reg (η l.1 l.2) ((a n:ℂ)⁻¹ • shifted d (z l.1 n) w)) fun _ => score d (d/n) w)
        ∂bernoulliMatrix n (edgeProb d.toNNReal n))
      -∫ w, W n (T n) (fun k => w k.1 k.2)*∫ N, F (Sum.elim (fun l => reg (η l.1 l.2)
          ((a n:ℂ)⁻¹ • tiltedQ d (T n) (z l.1 n) w+√(T n) • (Z (o l.1)).mat (N (o l.1)))) fun _ => S d T n w)
        ∂noises Z n ∂tiltedLaw d T n) atTop (𝓝 0) := by
  have d0 : 0 < d := by linarith
  have sl : ∀ᶠ n in atTop, T n ≤ root40 n^5 := by
    filter_upwards [slow, eventually_gt_atTop 0] with n h hn using h.trans_eq (root_scale hn).2.2
  have m6 := momC_nonneg 6
  let C : ℝ := Fintype.card Λ+(Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*(2+2*momC 6)
  have C0 : 0 ≤ C := by positivity
  let π (n : ℕ) : ℝ := C*(1/root40 n^6)
  have hπ : Tendsto (fun n => T n*π n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (ht n).le (by have := root_pos n; positivity)) ?_
      (by simpa using root_large.inv_tendsto_atTop.const_mul C : Tendsto (fun n => C*(root40 n)⁻¹) atTop (𝓝 0))
    filter_upwards [sl] with n h
    have p := root_pos n
    calc _ ≤ root40 n^5*(C*(1/root40 n^6)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨c, hc, h⟩ := typical_of_trace (Λ := Λ) o hd hα he
  let M := (16*L^2*mass η ρ+1)/2
  have lim : Tendsto (fun n => G*(rate η L ρ*(T n*(μ n+π n))+rate η L ρ*(6+2*d+d^2)*(root40 n)⁻¹)
      +(L*(T n*δ n)+T n*√(δ n)*M)) atTop (𝓝 0) := by
    have key := ((hμ.add hπ).const_mul (rate η L ρ)).add (root_large.inv_tendsto_atTop.const_mul
      (rate η L ρ*(6+2*d+d^2)))
    have key := (key.const_mul G).add ((hδ.const_mul L).add (hδ'.mul_const M))
    simp only [add_zero, mul_zero, zero_mul] at key
    exact key.congr fun n => by rw [mul_add (T n)]; rfl
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [h, sl, scale, near, eventually_all.2 wide, corr, weight, subpower_le (hc.mul (Micro.sp_const 3)),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop d,
    root_large.eventually_ge_atTop (32*(1/d*(1+∑ l : Σ l, J l, (1+2/η l.1 l.2)))),
    eventually_all.2 fun l : Σ l, J l => fixed_cap hc (h.mono fun _ a => a.1) (ρ+3) (he l.1 l.2),
    eventually_all.2 fun l : Σ l, J l => root_large.eventually_ge_atTop (η l.1 l.2)]
    with n h sn sc zn wn cor wt c3 hdn big fn up
  have hn : 0 < n := by exact_mod_cast d0.trans hdn
  have p := root_pos n
  have x1 := root_one n
  obtain ⟨h40, h30, -⟩ := root_scale hn
  rw [h30] at sc
  rw [sc] at cor
  have key := compare_scales_weight o hd hdn x1 h40 (ht n) sn he tame hρ up big (fun l => z l n) Z (π := π n)
    (fun s hs => ?_) cor wt
  · rw [sharedW_zero o d _ _ Z _ F d0 hdn, sharedW_end] at key
    rw [Real.norm_eq_abs, sc]
    exact key.trans_eq (by simp only [M]; ring)
  · refine (h.2 _ _ (by positivity) hs.1.le _ (fun l => v l n) (fun l => hv l n) zn Z 5 _ (ρ+3) (root40 n^17) _ _
      (1/root40 n^6) (by positivity) (fun l j => fn ⟨l, j⟩) (wide_cap hn h.1 c3)
      (fun l => by have := wn l s hs; rwa [sc] at this)).trans ?_
    have r := (risk_cap (c := c n) hn (by linarith [h.1]) hs.1.le (hs.2.le.trans sn)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ x1 (by norm_num : 6 ≤ 39)))
    calc _ ≤ Fintype.card Λ*(1/root40 n^6)
          +(Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*((2+2*momC 6)/root40 n^6) := by gcongr
      _ = _ := by simp only [π, C]; ring

/-- **The replacement for shared noise**, from the tail of the count at the auxiliary width and the correlation. -/
theorem replacement_of_trace {J : Λ → Type*} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ}
    {T a : ℕ → ℝ} {d α : ℝ} (hd : 1 < d) (hα : 0 < α) (ht : ∀ n, 0 < T n)
    (slow : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) (scale : ∀ᶠ n : ℕ in atTop, a n = ((n:ℝ)^(-(1/4) : ℝ))^3)
    (z v : Λ → ℕ → ℂ) (hv : ∀ l n, ‖v l n‖ = 1) (near : ∀ᶠ n in atTop, ∀ l, ‖z l n-v l n‖ ≤ 1/(n:ℝ)^α)
    (he : ∀ l j, 0 < η l j) {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ) (tame : Tame F L ρ) (Z : Γ → Noise)
    (wide : ∀ l, WideTrace d T a (fun _ : Γ => z l) Z) {μ : ℕ → ℝ} (hμ : Tendsto (fun n => T n*μ n) atTop (𝓝 0))
    (corr : ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo 0 (T n), shared o d (a n) (fun l => z l n) Z n s (skew o η Z) ≤ μ n) :
    Tendsto (fun n =>
      (∫ w, F (Sum.elim (fun l => reg (η l.1 l.2) ((a n:ℂ)⁻¹ • shifted d (z l.1 n) w)) fun _ => score d (d/n) w)
        ∂bernoulliMatrix n (edgeProb d.toNNReal n))
      -∫ w, ∫ N, F (Sum.elim (fun l => reg (η l.1 l.2)
          ((a n:ℂ)⁻¹ • tiltedQ d (T n) (z l.1 n) w+√(T n) • (Z (o l.1)).mat (N (o l.1)))) fun _ => S d T n w)
        ∂noises Z n ∂tiltedLaw d T n) atTop (𝓝 0) := by
  simpa only [one_mul] using replacement_of_trace_weight o hd hα ht slow scale z v hv near he hρ tame Z wide hμ corr
    (δ := fun _ => 0) (.of_forall fun n => .one _ _ (T n)) (by simp) (by simp)

end SparseEdge.Nearby.Shared
