module

public import SparseEdge.Eigen.Cap
public import SparseEdge.Eigen.SoftCompact
public import SparseEdge.Eigen.SplitFamily
public import SparseEdge.Ginibre.Sequence

@[expose] public section


/-! # The Ginibre pencils satisfy the assumptions of the comparison

For a sequence of Ginibre pencils (`Model`) and all κ ≥ 1, uniformly in large n:

* E Y_w³ ≤ A κ for |w| ≤ ρ (`Model.third`), so the squares Y_w² are uniformly integrable (`Model.tail`),
* E min(|ξ_κ|, |ξ_κ|²) ≤ C κ^(-2/3) + o(1), where C does not depend on κ (`Model.rate`), hence `Model.rigid`,
* E |μ_κ(f)| is bounded (`Model.mass_mean`), and the masses of discs are bounded in law (`Model.mass_bounded`).

These are the assumptions about the model in `SplitInput`, with weights one, and in `soft_compact`. What remains is
the tightness of Λ_κ(w) at real w, which is part of the comparison with the graph (`Model.input`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Metric Filter Topology
open scoped Real Matrix.Norms.Frobenius ENNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : ι → Noise} {c : ℝ} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → ℝ} {m : ℕ → ℕ} {z : ι → ℂ} {p : ∀ n, ι → Ω n → ℝ}
  {G : ∀ n r, Ω n → Coord (N r) (Fin (m n)) → ℝ}

lemma one_le_moment (q : ℝ) : 1+|q| ≤ (1+|q|)^(3/2:ℝ) ∧ 1 ≤ (1+|q|)^(3/2:ℝ) := by
  have a : 1 ≤ 1+|q| := by linarith [abs_nonneg q]
  exact ⟨Real.self_le_rpow_of_one_le a (by norm_num), Real.one_le_rpow a (by norm_num)⟩

lemma invShift_measurable (z t : ℂ) : Measurable (invShift z t) := by unfold invShift; fun_prop

/-- A square above the level k is at most a third power over √k. -/
lemma tail_le {y k : ℝ} (y0 : 0 ≤ y) (k0 : 0 < k) : max (y^2-k) 0 ≤ (√k)⁻¹*y^3 := by
  have s : 0 < √k := Real.sqrt_pos.2 k0
  refine max_le ?_ (by positivity)
  rcases le_total y √k with a | a
  · have : y^2 ≤ k := by rw [← Real.sq_sqrt k0.le]; gcongr
    have : 0 ≤ (√k)⁻¹*y^3 := by positivity
    linarith
  · have : y^2 ≤ (√k)⁻¹*y^3 := by
      rw [inv_mul_eq_div, le_div_iff₀ s]; nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg y)]
    linarith

namespace Model
variable (h : Model N c P T m z p G)
include h

/-- **The third moment for the sequence.** The constant A does not depend on κ. -/
theorem third (r : ι) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ A, 1 ≤ A ∧ ∀ κ ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
    Integrable (fun ω => pencilLevel κ (matrices N T m p G n r ω) (slopes T m z n r) w^3) (P n) ∧
      ∫ ω, pencilLevel κ (matrices N T m p G n r ω) (slopes T m z n r) w^3 ∂P n ≤ A*κ := by
  obtain ⟨ϑ, hN⟩ := h.kind r
  obtain ⟨C, T₀, C1, -, H⟩ := slope_third h.c_pos hρ
  obtain ⟨B, B1, hB⟩ := h.bound r
  refine ⟨2*C*B, by nlinarith, fun κ hκ => ?_⟩
  have k0 : 0 < κ := by linarith
  filter_upwards [hB T₀] with n ⟨hT, hp, hn⟩ w hw
  have nice : Nice fun Q : Matrix (Fin (m n)) (Fin (m n)) ℂ => pencilLevel κ Q (slopes T m z n r) w^3 :=
    nice_pow ((nice_width k0).comp (pencil_base _ w)) 3
  obtain ⟨i, b⟩ := hn (2*C*κ) (fun Q => pencilLevel κ Q (slopes T m z n r) w^3) (by positivity) nice.1.measurable
    (fun Q => pow_nonneg (pencilLevel_nonneg k0 Q _ w) 3) fun q hq => ⟨_, nice, fun _ => le_rfl, by
      refine (H (N r) ϑ (m n) (T n) q κ (z r) w hN hT (hp q hq) (mem_closedBall_zero_iff.1 hw) hκ).trans ?_
      have := (one_le_moment q).2
      generalize (1+|q|)^(3/2:ℝ) = x at *
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hκ), mul_nonneg (by linarith : 0 ≤ x-1) k0.le,
        mul_nonneg (by linarith : 0 ≤ C) (show 0 ≤ 2*κ*x-x-κ by nlinarith)]⟩
  exact ⟨i, b.trans (le_of_eq (by ring))⟩

/-- **(2) of `SplitInput`**: uniform integrability of Y_w². -/
theorem tail (r : ι) (κ : ℝ) (hκ : κ ≥ 1) (ρ : ℝ) (ε : ℝ) (hε : ε > 0) : ∃ k : ℝ, ∀ᶠ n in atTop,
    ∀ w ∈ closedBall (0:ℂ) ρ, ∫ ω, 1*max (pencilLevel κ (matrices N T m p G n r ω) (slopes T m z n r) w^2-k) 0 ∂P n
      ≤ ε := by
  obtain ⟨A, A1, hA⟩ := h.third r (abs_nonneg ρ)
  have k0 : 0 < κ := by linarith
  refine ⟨(A*κ/ε)^2, (hA κ hκ).mono fun n hn w hw => ?_⟩
  obtain ⟨i, b⟩ := hn w (closedBall_subset_closedBall (le_abs_self ρ) hw)
  have s : √((A*κ/ε)^2) = A*κ/ε := Real.sqrt_sq (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity) (i.const_mul (A*κ/ε)⁻¹)
    (.of_forall fun ω => ?_)).trans ?_
  · have := tail_le (pencilLevel_nonneg k0 (matrices N T m p G n r ω) (slopes T m z n r) w)
      (show 0 < (A*κ/ε)^2 by positivity)
    rw [s] at this
    simpa only [one_mul] using this
  · rw [integral_const_mul, inv_mul_le_iff₀ (by positivity)]
    exact b.trans (le_of_eq (by field_simp))

/-- **The error along the sequence.** The error ξ_κ is small for large κ, with a constant C that does not depend on κ.
-/
theorem rate (r : ι) {f : ℂ → ℝ} (tf : Test f) : ∃ C, 0 ≤ C ∧ ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
    ∫ ω, min ‖splitError κ (matrices N T m p G n r ω) (slopes T m z n r) (invShift (z r) (1/T n : ℝ)) f‖
      (‖splitError κ (matrices N T m p G n r ω) (slopes T m z n r) (invShift (z r) (1/T n : ℝ)) f‖^2) ∂P n
        ≤ C*κ^(-(2/3):ℝ)+δ := by
  obtain ⟨ϑ, hN⟩ := h.kind r
  obtain ⟨ρ, hρ⟩ := tf.compact.isBounded.subset_closedBall 0
  have hf : tsupport f ⊆ closedBall 0 (max ρ 1) := hρ.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, T₀, C1, T1, H⟩ := slope_error tf h.c_pos (show 0 < max ρ 1 by positivity) hf
  obtain ⟨B, B1, hB⟩ := h.bound r
  refine ⟨C*B, by positivity, fun κ hκ δ hδ => ?_⟩
  have k0 : 0 < κ := by linarith
  have lim : Tendsto (fun n => C*B*(κ^(8/3:ℝ)/T n^2+κ^(2/3:ℝ)*(1/√(T n)))) atTop (𝓝 0) := by
    have a : Tendsto (fun n => κ^(8/3:ℝ)/T n^2) atTop (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).comp h.T_lim).const_div_atTop _
    have b : Tendsto (fun n => 1/√(T n)) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp h.T_lim).const_div_atTop _
    simpa using (a.add (b.const_mul (κ^(2/3:ℝ)))).const_mul (C*B)
  filter_upwards [hB (max T₀ 4), lim.eventually_le_const hδ] with n ⟨hT, hp, hn⟩ hδn
  have T0 : 4 ≤ T n := (le_max_right _ _).trans hT
  have Tp : 0 < T n := by linarith
  set K := κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T n^2+κ^(2/3:ℝ)*(1/√(T n))
  have K0 : 0 ≤ K := by positivity
  have me := (measurable_splitError (Ω := Matrix (Fin (m n)) (Fin (m n)) ℂ) measurable_id k0 (slopes T m z n r)
    (invShift_measurable (z r) (1/T n : ℝ)) tf).norm
  refine (hn (C*K) _ (by positivity) (me.min (me.pow_const 2)) (fun Q => by positivity) fun q hq => ?_).2.trans ?_
  · obtain ⟨F, nF, le, hF⟩ := H (N r) ϑ (m n) (T n) q κ (z r) hN ((le_max_left _ _).trans hT) (hp q hq) hκ
    refine ⟨F, nF, le, hF.trans ?_⟩
    have a := (one_le_moment q).1
    have b := (root_small T0 hq).2
    have k : κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T n^2+κ^(2/3:ℝ)*(|q|/T n) ≤ K :=
      add_le_add_right (mul_le_mul_of_nonneg_left b (by positivity)) _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul a k (by positivity) (by positivity)) (by linarith)).trans (le_of_eq ?_)
    ring
  · simp only [K]; linarith

/-- The bound with the constant denominator 1/z and the cap at one. -/
theorem capped_rate (r : ι) {f : ℂ → ℝ} (tf : Test f) : ∃ C, 0 ≤ C ∧ ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
    ∫ ω, min 1 ‖splitError κ (matrices N T m p G n r ω) (slopes T m z n r) (fun _ => (z r)⁻¹) f‖ ∂P n
      ≤ C*κ^(-(1/3):ℝ)+δ := by
  obtain ⟨C, C0, rate⟩ := h.rate r tf
  refine ⟨2*C+5, by positivity, cap_rate (P := P) (W := fun _ _ => 1) (t := fun n => (1/T n : ℝ))
    tf (fun n => h.measurable_matrices n r) (fun _ => measurable_const) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) ?_ (h.slopes_ne.mono fun _ hn => hn r) ?_ ?_ (h.tail r) C0 ?_⟩
  · norm_num
  · exact norm_ne_zero_iff.1 (by rw [h.unit]; exact one_ne_zero)
  · have : Tendsto (fun n => 1/T n) atTop (𝓝 0) := h.T_lim.const_div_atTop 1
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  · simpa only [one_mul] using rate

/-- **(4) of `SplitInput`**: the error is small for large κ, uniformly in large n. -/
theorem rigid (r : ι) (f : ℂ → ℝ) (tf : Test f) : ∀ ε > 0, ∀ᶠ κ in atTop, ∀ᶠ n in atTop,
    ∫ ω, 1*min ‖splitError κ (matrices N T m p G n r ω) (slopes T m z n r) (invShift (z r) (1/T n : ℝ)) f‖
      (‖splitError κ (matrices N T m p G n r ω) (slopes T m z n r) (invShift (z r) (1/T n : ℝ)) f‖^2) ∂P n ≤ ε := by
  obtain ⟨C, -, H⟩ := h.rate r tf
  simp only [one_mul]
  refine rigid_of_rate (β := fun κ => C*κ^(-(2/3):ℝ)) ?_ H
  simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).const_mul C

/-- **The mean of the smoothed count is bounded** for each test function f and each κ ≥ 1. -/
theorem mass_mean (r : ι) {f : ℂ → ℝ} (tf : Test f) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ A, 0 < A ∧ ∀ᶠ n in atTop,
    Integrable (fun ω => |∫ w, f w ∂pencilMass κ (matrices N T m p G n r ω) (slopes T m z n r)|) (P n) ∧
      ∫ ω, |∫ w, f w ∂pencilMass κ (matrices N T m p G n r ω) (slopes T m z n r)| ∂P n ≤ A := by
  obtain ⟨ϑ, hN⟩ := h.kind r
  obtain ⟨ρ, hρ⟩ := tf.compact.isBounded.subset_closedBall 0
  have hf : tsupport f ⊆ closedBall 0 (max ρ 1) := hρ.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, T₀, C1, T1, H⟩ := slope_mass tf h.c_pos (show 0 < max ρ 1 by positivity) hf
  obtain ⟨B, B1, hB⟩ := h.bound r
  have k0 : 0 < κ := by linarith
  refine ⟨C*κ^(8/3:ℝ)*B, by positivity, (hB T₀).mono fun n ⟨hT, hp, hn⟩ => ?_⟩
  have me := continuous_abs.measurable.comp
    (measurable_mass_integral (Ω := Matrix (Fin (m n)) (Fin (m n)) ℂ) measurable_id k0 (slopes T m z n r) tf)
  refine hn (C*κ^(8/3:ℝ)) _ (by positivity) me (fun Q => abs_nonneg _) fun q hq => ?_
  obtain ⟨F, nF, le, hF⟩ := H (N r) ϑ (m n) (T n) q κ (z r) hN hT (hp q hq) hκ
  refine ⟨F, nF, le, hF.trans ?_⟩
  have a := (one_le_moment q).1
  calc C*((1+|q|)*κ^(8/3:ℝ)) ≤ C*((1+|q|)^(3/2:ℝ)*κ^(8/3:ℝ)) := by gcongr
    _ = _ := by ring

/-- **The masses of discs are bounded in law**, as `soft_compact` assumes. -/
theorem mass_bounded (r : ι) {κ : ℝ} (hκ : 1 ≤ κ) (ρ : ℝ) : BoundedInLaw P fun n ω =>
    (pencilMass κ (matrices N T m p G n r ω) (slopes T m z n r)).real (closedBall 0 ρ) := by
  have k0 : 0 < κ := by linarith
  let χ : ContDiffBump (0:ℂ) := ⟨|ρ|+1, |ρ|+2, by positivity, by linarith⟩
  have tχ : Test χ := ⟨χ.contDiff, χ.hasCompactSupport⟩
  obtain ⟨A, A0, hA⟩ := h.mass_mean r tχ hκ
  intro ε hε
  refine ⟨A/ε, hA.mono fun n ⟨i, b⟩ => ?_⟩
  have le (Q : Matrix (Fin (m n)) (Fin (m n)) ℂ) (l : ℂ) :
      (pencilMass κ Q l).real (closedBall 0 ρ) ≤ |∫ w, χ w ∂pencilMass κ Q l| := by
    have : IsLocallyFiniteMeasure (pencilMass κ Q l) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (pencil_density_continuous k0 Q)
    refine le_trans ?_ (le_abs_self _)
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_mono_of_nonneg (.of_forall fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
      (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport) (.of_forall fun w => ?_)
    by_cases hw : w ∈ closedBall (0:ℂ) ρ
    · have : w ∈ closedBall (0:ℂ) χ.rIn := closedBall_subset_closedBall (by simp only [χ]; linarith [le_abs_self ρ]) hw
      rw [Set.indicator_of_mem hw, χ.one_of_mem_closedBall this]; exact le_rfl
    · rw [Set.indicator_of_notMem hw]; exact χ.nonneg
  have mk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => abs_nonneg _) i (A/ε)
  have sub : (P n).real {ω | A/ε < |(pencilMass κ (matrices N T m p G n r ω) (slopes T m z n r)).real (closedBall 0 ρ)|}
      ≤ (P n).real {ω | A/ε ≤ |∫ w, χ w ∂pencilMass κ (matrices N T m p G n r ω) (slopes T m z n r)|} :=
    measureReal_mono fun ω hω => by
      rw [Set.mem_ofPred_eq, abs_of_nonneg measureReal_nonneg] at hω
      exact hω.le.trans (le _ _)
  refine sub.trans ?_
  have := mk.trans b
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
  exact le_of_mul_le_mul_left this A0

/-- Very small singular values are negligible for the model if Λ_κ(w) is tight for each real w. -/
theorem soft (r : ι) {κ : ℝ} (hκ : 1 ≤ κ)
    (tΛ : ∀ t : ℝ, TightLog P κ (fun n => matrices N T m p G n r) (fun n => slopes T m z n r) t) :
    SoftSmall P (fun n => matrices N T m p G n r) (fun n => slopes T m z n r) :=
  (soft_compact (by linarith) (fun n => h.measurable_matrices n r) (h.slopes_ne.mono fun _ hn => hn r) tΛ
    (h.mass_bounded r hκ)).2

/-- **The assumptions of the comparison hold for the model**, with weights one, shifts z + w/T and any tight variables
H_n, if Λ_κ(w) is tight for one κ ≥ 1 and each real w. -/
theorem input {H : ∀ n, Ω n → ℝ} (mH : ∀ n, Measurable (H n)) (tH : BoundedInLaw P H) {κ : ℝ} (hκ : 1 ≤ κ)
    (tΛ : ∀ r, ∀ t : ℝ, TightLog P κ (fun n => matrices N T m p G n r) (fun n => slopes T m z n r) t) :
    SplitInput P (matrices N T m p G) (slopes T m z) H (fun _ _ _ => 1) z fun n => (1/T n : ℝ) where
  measurable_pencil := h.measurable_matrices
  measurable_score := mH
  measurable_weight _ _ := measurable_const
  slope := h.slopes_ne
  direction r := norm_ne_zero_iff.1 (by rw [h.unit]; exact one_ne_zero)
  shift := by
    have : Tendsto (fun n => 1/T n) atTop (𝓝 0) := h.T_lim.const_div_atTop 1
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  tight_score := tH
  weight_nonneg _ _ _ := zero_le_one
  weight_le_one _ _ _ := le_rfl
  weight_one r δ hδ := by
    have : ¬(1:ℝ) ≤ 1-δ := by linarith
    simp [this]
  tail := h.tail
  soft r := h.soft r hκ (tΛ r)
  rigid := h.rigid

end Model
end SparseEdge.Ginibre
