module

public import SparseEdge.Limit.Radial
public import SparseEdge.Limit.Statistics

@[expose] public section


/-! # A small disk at the center of a Ginibre pencil

Jensen's identity bounds the cost of a zero near the center from below
by a logarithm. Uniformity of the smoothed mass estimate in the test size
is essential because the tests approach an unbounded logarithm. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Real
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process Eigen

private lemma pole_large (C : ℝ) : ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → C ≤ pole 1 z := by
  have pos : 0 < slope (-2) := intervalIntegral.integral_pos (by norm_num)
    bump.continuous.continuousOn (fun _ _ => bump.nonneg)
    ⟨-1, by norm_num, by rw [bump_one (by norm_num) (by norm_num)]; norm_num⟩
  refine ⟨Real.exp (-2-|C|/slope (-2)), Real.exp_pos _, fun z hz hr => ?_⟩
  have h := Real.log_le_log (norm_pos_iff.2 hz) hr
  rw [Real.log_exp] at h
  have le : Real.log ‖z‖ ≤ -2 := h.trans (sub_le_self _ (by positivity))
  rw [pole, div_one, profile_left le]
  have b := (div_le_iff₀' pos).1 (show |C|/slope (-2) ≤ -2-Real.log ‖z‖ by linarith)
  linarith [profile_nonneg (-2), le_abs_self C]

private lemma jensen_hit {Z : Multiset ℂ} {μ : Measure ℂ} {Λ : ℂ → ℝ}
    (g : Girko Z μ Λ) (ct : ContinuousAt Λ 0) (nz : (0:ℂ) ∉ Z)
    {C : ℝ} (big : ∃ z ∈ Z, C ≤ pole 1 z) {B : ℝ} (gap : kerMass*Λ 0 < 2*π*(C-B)) :
    ∀ᶠ k : ℕ in atTop, B ≤ ∫ x, radial 1 (1/((k:ℝ)+1)) x ∂μ := by
  obtain ⟨z, hz, h⟩ := big
  have z0 : z ≠ 0 := by rintro rfl; contradiction
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have a := tendsto_ker_of_continuousAt g.integrable ct _ (fun n => Nat.one_div_pos_of_nat) t
  filter_upwards [a.eventually_lt_const gap, t.eventually_le_const (norm_pos_iff.2 z0)] with k hk sk
  have p : 0 < 1/((k:ℝ)+1) := by positivity
  have q : 1/((k:ℝ)+1) ≤ 1 := div_le_self one_pos.le (by simp)
  have e := g.kernels p q 0
  simp only [sub_zero] at e hk
  have b : C ≤ (Z.map (radial 1 (1/((k:ℝ)+1)))).sum := by
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.map_cons, Multiset.sum_cons]
    refine h.trans (le_add_of_le_of_nonneg ?_ (Multiset.sum_nonneg ?_))
    · rw [radial, ite_eq_right z0]
      change _ ≤ pole 1 z - pole _ z
      rw [pole_zero p sk, sub_zero]
    · simpa using fun x (_ : x ∈ s) => radial_nonneg p q x
  have y : 0 ≤ ∫ x, Λ x*ker 1 x := integral_nonneg fun x => mul_nonneg (g.nonneg x) (ker_nonneg _ _)
  by_contra! l
  nlinarith [Real.pi_pos]

variable {N : Noise} (hN : N = complexNoise ∨ N = realNoise)
include hN

lemma radial_mass_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      (std (Fin m × Fin m × Fin N.c)).real {g | B ≤ ∫ x, radial 1 s x ∂pencilMass 1
        (edgeMatrix N m g) (edgeSlope m)} ≤ ε := by
  obtain ⟨D, D0, size⟩ := radial_size
  obtain ⟨C, T, C1, -, bound⟩ := Ginibre.slope_mass_uniform one_pos one_pos D0
  obtain ⟨ϑ, kind⟩ := (edge_model hN tendsto_id).kind ()
  refine ⟨C/ε, ?_⟩
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T]
    with m hm s hs h
  have param : Ginibre.Param 1 √(m:ℝ) 0 m 1 :=
    ⟨by simp [Real.sq_sqrt], by rw [abs_zero]; positivity, norm_one⟩
  obtain ⟨G, nice, le, mean⟩ := bound _ (radial_test hs h).1 (radial_test hs h).2 (size s hs h)
    N ϑ m _ 0 1 1 kind hm param le_rfl
  have int := Ginibre.nice_integrable nice N (Ginibre.scalar √(m:ℝ) 0 m) √(m:ℝ)
  have mk := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun g => (abs_nonneg _).trans (le (edgeMatrix N m g))) int (C/ε)
  simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at mean
  refine le_trans (measureReal_mono fun g hg => ?_) (le_of_mul_le_mul_left
    ((mk.trans mean).trans_eq (div_mul_cancel₀ C hε.ne').symm) (by positivity : 0 < C/ε))
  exact le_trans hg ((le_abs_self _).trans (le _))

omit hN in
private lemma eventual_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} {ε : ℝ} (h : ∀ k, P.real (E k) ≤ ε) :
    P.real {x | ∀ᶠ k in atTop, x ∈ E k} ≤ ε := by
  let S := fun n : ℕ => {x | ∀ k ≥ n, x ∈ E k}
  have mono : Monotone S := fun _ _ le _ hx k hk => hx k (le.trans hk)
  refine (measureReal_mono (s₂ := ⋃ n, S n) fun x hx => mem_iUnion.2 (eventually_atTop.1 hx)).trans ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ := P) mono)
  exact le_of_tendsto t (.of_forall fun k => (measureReal_mono (show S k ⊆ E k from
    fun _ h => h k le_rfl)).trans (h k))

/-- No positive probability persists in shrinking disks at the center.
The event uses the zeros of the pencil, before changing G to -G. -/
theorem edge_hit {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ m in atTop, (std (Fin m × Fin m × Fin N.c)).real
      {g | ∃ z ∈ pencilZeros (edgeMatrix N m g) (edgeSlope m), ‖z‖ ≤ r} ≤ ε := by
  obtain ⟨B, mass⟩ := radial_mass_bound hN (half_pos hε)
  obtain ⟨A, pot⟩ := edge_log hN one_pos 0 _ (half_pos hε)
  simp only [Complex.ofReal_zero] at pot
  let C := B+(kerMass*A+1)/(2*π)
  obtain ⟨r, hr, big⟩ := pole_large C
  refine ⟨r, hr, ?_⟩
  filter_upwards [mass, pot, (edge_model hN tendsto_id).slopes_ne] with m mb pa sl
  have hl : edgeSlope m ≠ 0 := sl ()
  have hm := eventual_measure (fun k : ℕ => mb (1/((k:ℝ)+1)) (by positivity) (div_le_self one_pos.le (by simp)))
  rw [← add_halves ε]
  refine le_trans (measureReal_mono fun g hg => ?_) ((measureReal_union_le _ _).trans (add_le_add pa hm))
  obtain ⟨z, hz, small⟩ := hg
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
  refine or_iff_not_imp_left.2 fun good => ?_
  rw [not_or, not_lt] at good
  have nz : (0:ℂ) ∉ pencilZeros (edgeMatrix N m g) (edgeSlope m) :=
    fun h => good.1 ((mem_pencilZeros hl _ _).1 h)
  have z0 : z ≠ 0 := by rintro rfl; contradiction
  refine jensen_hit (girko_pencil one_pos hl _) (pencilPot_continuousAt one_pos _ good.1) nz
    ⟨z, hz, big z z0 small⟩ ?_
  rw [show 2*π*(C-B) = kerMass*A+1 by unfold C; field_simp; ring]
  exact (mul_le_mul_of_nonneg_left good.2 kerMass_pos.le).trans_lt (lt_add_one _)

end SparseEdge.Limit
