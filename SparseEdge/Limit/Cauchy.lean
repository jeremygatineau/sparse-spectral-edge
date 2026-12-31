module

public import SparseEdge.Limit.Data
public import SparseEdge.Ginibre.Data

@[expose] public section


/-! # The counts of Ginibre pencils converge

Let a(m) be the mean of a smooth function F of the counts, at finitely many points w_q and widths κ_q, of the Ginibre
pencil of size m at the time T = √m. By `two_times` the sizes m ≤ m' ≤ m² satisfy

    |a(m) - a(m')| ≤ C m^(-δ)                                                                        (`sizes_close`).

A sequence with this property is a Cauchy sequence (`cauchy_of_square`): one goes from m to m', if m' > m², through m²,
and the errors C m^(-δ), C m^(-2δ), ... are summable. So a(m) converges along all sizes (`counts_cauchy`). -/

open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Pencil MicroLaw Ginibre

/-- If |a(m) - a(m')| ≤ C m^(-δ) for m₀ ≤ m ≤ m' ≤ m², then a is a Cauchy sequence. -/
theorem cauchy_of_square {a : ℕ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) {m₀ : ℕ}
    (h : ∀ m m' : ℕ, m₀ ≤ m → m ≤ m' → m' ≤ m^2 → |a m-a m'| ≤ C*(m:ℝ)^(-δ)) : CauchySeq a := by
  have lim : Tendsto (fun m : ℕ => (m:ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₁, h₁⟩ := eventually_atTop.1 (lim.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))
  have far : ∀ d m m' : ℕ, m'-m ≤ d → max m₀ (max m₁ 2) ≤ m → m ≤ m' → |a m-a m'| ≤ 2*C*(m:ℝ)^(-δ) := by
    intro d
    induction d with
    | zero =>
      intro m m' d0 _ le
      obtain rfl : m = m' := by omega
      rw [sub_self, abs_zero]; positivity
    | succ d ih =>
      intro m m' dm hm le
      simp only [max_le_iff] at hm
      have p0 : 0 ≤ (m:ℝ)^(-δ) := by positivity
      rcases le_total m' (m^2) with s | s
      · refine (h m m' hm.1 le s).trans ?_
        nlinarith [mul_nonneg hC p0]
      · have big : m+1 ≤ m^2 := by nlinarith [hm.2.2]
        have one := h m (m^2) hm.1 (by omega) le_rfl
        have two := ih (m^2) m' (by omega) (by simp only [max_le_iff]; omega) s
        have e : ((m^2 : ℕ):ℝ)^(-δ) = (m:ℝ)^(-δ)*(m:ℝ)^(-δ) := by
          push_cast; rw [pow_two, Real.mul_rpow (by positivity) (by positivity)]
        have half := h₁ m hm.2.1
        rw [e] at two
        have := mul_le_mul_of_nonneg_left half (mul_nonneg hC p0)
        have t := abs_sub_le (a m) (a (m^2)) (a m')
        linarith
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  have small := (lim.const_mul (2*C)).eventually_lt_const (by simpa using hε : 2*C*0 < ε)
  obtain ⟨n, a1, a2⟩ := (small.and (eventually_ge_atTop (max m₀ (max m₁ 2)))).exists
  refine ⟨n, fun k hk => ?_⟩
  rw [dist_comm, Real.dist_eq]
  exact (far _ n k le_rfl a2 hk).trans_lt a1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ}

/-- **Two sizes.** The means at the sizes m ≤ m' ≤ m² differ by at most C m^(-δ). -/
theorem sizes_close (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {z : ℂ} (hz : ‖z‖ = 1) {w : ι → ℂ}
    (closed : ∀ m : ℕ, Closed t₀ σ (slopeLevels z √(m:ℝ) 0 m w)) : ∃ C δ : ℝ, ∃ m₀ : ℕ, 0 ≤ C ∧ 0 < δ ∧
      ∀ m m' : ℕ, m₀ ≤ m → m ≤ m' → m' ≤ m^2 →
        |pencilMean N κ F √(m:ℝ) (slopeLevels z √(m:ℝ) 0 m w)-pencilMean N κ F √(m':ℝ) (slopeLevels z √(m':ℝ) 0 m' w)| ≤
          C*(m:ℝ)^(-δ) := by
  obtain ⟨C, δ, C0, δ0, δ1, main⟩ := two_times h hκ hF hs
  let ρ := ∑ q, ‖w q‖
  have ρ0 : 0 ≤ ρ := sum_nonneg fun _ _ => norm_nonneg _
  have hw (q) : ‖w q‖ ≤ ρ := single_le_sum (f := fun q => ‖w q‖) (fun _ _ => norm_nonneg _) (mem_univ q)
  obtain ⟨D, T₀, D1, -, data⟩ := slope_data (ι := ι) one_pos ρ0
  obtain ⟨T₁, -, adm⟩ := slope_admissible (ι := ι) one_pos ρ0 (show (3/4:ℝ) < 1 by norm_num)
  obtain ⟨T₂, -, adm'⟩ := slope_admissible (ι := ι) one_pos ρ0 (show (1/4:ℝ) < 1 by norm_num)
  have root : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let B := max (max T₀ T₁) (max T₂ (max 256 ((2*ρ+D+1)^2)))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (root.eventually_ge_atTop B)
  refine ⟨C*(2*D+1), δ/2, m₀, by positivity, by positivity, fun m m' hm le sq => ?_⟩
  have param (k : ℕ) : Param 1 √(k:ℝ) 0 k z := ⟨by simp, by simp; positivity, hz⟩
  have b := hm₀ m hm
  have b' := hm₀ m' (hm.trans le)
  simp only [B, max_le_iff] at b b'
  obtain ⟨⟨b0, b1⟩, b2, b3, b4⟩ := b
  obtain ⟨⟨b0', b1'⟩, b2', b3', b4'⟩ := b'
  have TT : √(m:ℝ) ≤ √(m':ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le)
  have T2 : √(m':ℝ) ≤ √(m:ℝ)^2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg m, by exact_mod_cast sq⟩
  obtain ⟨g, u⟩ := data m _ 0 z w b0 (param m) hw
  obtain ⟨g', u'⟩ := data m' _ 0 z w b0' (param m') hw
  have cl := closed m
  have cl' := closed m'
  have A := adm m _ 0 z w b1 (param m) (by simp; positivity) hw
  have A' := adm' m' _ 0 z w b2' (param m') (by simp; positivity) hw
  have er : (m:ℝ)^(-(δ/2)) = √(m:ℝ)^(-δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; ring
  rw [er]
  set T := √(m:ℝ)
  set T' := √(m':ℝ)
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ T := by linarith
  have grow : D*(1+|(0:ℝ)|)/T' ≤ D/T := by rw [abs_zero, add_zero, mul_one]; gcongr
  have same : D*(1+|(0:ℝ)|)/T = D/T := by rw [abs_zero, add_zero, mul_one]
  have DT : 0 ≤ D/T := by positivity
  have D2 : D/T ≤ 2*D/T := by gcongr; linarith
  have key := main (Fin m) (Fin m') _ _ T T' (2*D/T) cl cl' b3 TT T2 (by positivity) A A' (fun q q' => ?_)
    (fun q q' => ?_) (fun q₁ q₂ q₃ q₄ => ?_) (fun q₁ q₂ q₃ q₄ => ?_)
  · refine key.trans ?_
    have p : 1/T ≤ T^(-δ) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le T1 (by linarith)
    calc C*(2*D/T+T^(-δ)) = C*(2*D*(1/T)+T^(-δ)) := by ring
      _ ≤ C*(2*D*T^(-δ)+T^(-δ)) := by gcongr
      _ = _ := by ring
  · have n1 : ‖conj z*w q‖ ≤ ρ := by rw [norm_mul, RCLike.norm_conj, hz, one_mul]; exact hw q
    have n2 : ‖z*conj (w q')‖ ≤ ρ := by rw [norm_mul, RCLike.norm_conj, hz, one_mul]; exact hw q'
    have s : 2*ρ+D+1 ≤ √T := Real.le_sqrt_of_sq_le b4
    have dt : D/T ≤ D := div_le_self (by linarith) T1
    have e : gramT T (slopeLevels z T 0 m w) q q'-T = (gramT T (slopeLevels z T 0 m w) q q'-
      ((T:ℂ)+((0:ℝ):ℂ)-conj z*w q-z*conj (w q')))-conj z*w q-z*conj (w q') := by push_cast; ring
    rw [e]
    refine (norm_sub_le_of_le (norm_sub_le_of_le (g q q') n1) n2).trans ?_
    rw [same]; linarith
  · have e : (gramT T (slopeLevels z T 0 m w) q q'-T)-(gramT T' (slopeLevels z T' 0 m' w) q q'-T') =
      (gramT T (slopeLevels z T 0 m w) q q'-((T:ℂ)+((0:ℝ):ℂ)-conj z*w q-z*conj (w q')))-
      (gramT T' (slopeLevels z T' 0 m' w) q q'-((T':ℂ)+((0:ℝ):ℂ)-conj z*w q-z*conj (w q'))) := by ring
    rw [e]
    refine (norm_sub_le_of_le (g q q') ((g' q q').trans grow)).trans (le_of_eq ?_)
    rw [same]; ring
  · have := u q₁ q₂ q₃ q₄
    rw [same, Complex.ofReal_one] at this
    exact this.trans D2
  · have := (u' q₁ q₂ q₃ q₄).trans grow
    rw [Complex.ofReal_one] at this
    exact this.trans D2

/-- **The counts converge.** The means of a smooth function of the counts of the Ginibre pencils of size m at the time
√m form a Cauchy sequence. -/
theorem counts_cauchy (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {z : ℂ} (hz : ‖z‖ = 1) {w : ι → ℂ}
    (closed : ∀ m : ℕ, Closed t₀ σ (slopeLevels z √(m:ℝ) 0 m w)) :
    CauchySeq fun m : ℕ => pencilMean N κ F √(m:ℝ) (slopeLevels z √(m:ℝ) 0 m w) := by
  obtain ⟨C, δ, m₀, C0, δ0, H⟩ := sizes_close h hκ hF hs hz closed
  exact cauchy_of_square C0 δ0 H

end SparseEdge.Limit
