module

public import SparseEdge.Limit.Cells

@[expose] public section


/-! # Summing the fixed-shift limits over the Perron cells

A second auxiliary variable can be correlated with the Perron coordinate.
Only the first marginal is used to control the gaps between plateaus. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Closing Assembly Perron
open SingularValues

variable {d : ℝ≥0}

private lemma cell_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (mU : Measurable U) {δ a B : ℝ} (N : ℕ)
    {X : Ω → ℝ} {Y : ℤ → Ω → ℝ} (ix : Integrable X P) (iy : ∀ m, Integrable (Y m) P)
    (bd : ∀ x, |X x| ≤ B)
    (near : ∀ x m, round (U x/δ) = m → |X x-Y m x| ≤ a) :
    |(∫ x, X x ∂P) - ∑ m ∈ indices N, ∫ x, plateau δ N m (U x)*Y m x ∂P| ≤
      a+B*(1-∑ m ∈ indices N, ∫ x, plateau δ N m (U x) ∂P) := by
  have ip (m) : Integrable (fun x => plateau δ N m (U x)) P :=
    Integrable.of_bound (plateau_continuous.measurable.comp mU).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg plateau_nonneg]; exact plateau_le)
  have it (m) : Integrable (fun x => plateau δ N m (U x)*Y m x) P := (iy m).bdd_mul (c := 1) (plateau_continuous (δ := δ) (N := N) (m := m) |>.measurable.comp
    mU |>.aestronglyMeasurable) (.of_forall fun x => by rw [Real.norm_of_nonneg plateau_nonneg]; exact plateau_le)
  have is := integrable_finsetSum (indices N) fun m _ => ip m
  have ib := ((integrable_const (μ := P) (1:ℝ)).sub is).const_mul B
  rw [← integral_finsetSum _ fun m _ => it m, ← integral_sub ix (integrable_finsetSum _ fun m _ => it m),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const a).add ib) (.of_forall fun x => ?_)).trans_eq ?_
  · let j := round (U x/δ)
    let t := ∑ m ∈ indices N, plateau δ N m (U x)
    have t1 : t ≤ 1 := plateau_sum_le _
    have t0 : 0 ≤ t := sum_nonneg fun _ _ => plateau_nonneg
    have e : ∑ m ∈ indices N, plateau δ N m (U x)*Y m x = t*Y j x := by
      unfold t
      rw [sum_mul]
      refine sum_congr rfl fun m _ => ?_
      by_cases h : plateau δ N m (U x) = 0
      · simp [h]
      · rw [show j = m from plateau_round h]
    change ‖_ - _‖ ≤ a+B*(1-t)
    rw [Real.norm_eq_abs, e, show X x-t*Y j x = t*(X x-Y j x)+X x*(1-t) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg t0]
      exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (near x j rfl)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 t1)]
      exact mul_le_mul_of_nonneg_right (bd x) (sub_nonneg.2 t1)
  · rw [integral_add' (integrable_const a) ib, integral_const_mul, integral_sub' (integrable_const _) is,
      integral_finsetSum _ fun m _ => ip m]
    simp

lemma partition_limit (hd : 1 < (d:ℝ)) {X : ℝ → ∀ n, Sample n → ℝ} {Y : ℝ → ℝ × ℝ → ℝ}
    {B : ℝ} (B0 : 0 ≤ B) (bx : ∀ p n A, |X p n A| ≤ B)
    (iy : ∀ p, Integrable (Y p) (pairLaw d))
    {Z : ℝ × ℝ → ℝ} (iz : Integrable Z (pairLaw d)) (bz : ∀ x, |Z x| ≤ B)
    (near : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, |Z x-Y (rounded δ x.1) x| ≤ ε)
    (cell : ∀ δ > 0, ∀ (N : ℕ) (m : ℤ), Tendsto
      (fun n => ∫ A, plateau δ N m (perron d A)*X (δ*m) n A ∂graphLaw d n) atTop
      (𝓝 (∫ x, plateau δ N m x.1*Y (δ*m) x ∂pairLaw d))) :
    ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      |(∫ A, X (rounded δ (perron d A)) n A ∂graphLaw d n) - ∫ x, Z x ∂pairLaw d| ≤ ε := by
  intro ε hε
  have v0 : (1/((d:ℝ)-1)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (one_div_pos.2 (by linarith))).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) v0
  filter_upwards [self_mem_nhdsWithin, near (ε/4) (by positivity)] with δ (δ0 : 0 < δ) ne
  obtain ⟨N, mass⟩ := exists_plateaus (radiusLaw d) δ0 (show 0 < ε/(4*(B+1)) by positivity)
  let f (m : ℤ) : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (plateau δ N m) plateau_continuous 1
    fun x => by rw [Real.norm_of_nonneg plateau_nonneg]; exact plateau_le
  have c (m) := perron_gaussian hd (f m)
  have law (m) : Tendsto (fun n => ∫ A, plateau δ N m (perron d A) ∂graphLaw d n) atTop
      (𝓝 (∫ x, plateau δ N m x.1 ∂pairLaw d)) := by
    have e := integral_map (μ := pairLaw d) measurable_fst.aemeasurable
      (plateau_continuous (δ := δ) (N := N) (m := m)).aestronglyMeasurable
    rw [pairLaw, gaussPair_fst hd] at e
    rw [← e]; exact c m
  have small : B*(1-∑ m ∈ indices N, ∫ x, plateau δ N m x.1 ∂pairLaw d) ≤ ε/4 := by
    rw [integral_finsetSum _ fun m _ => plateau_integrable _] at mass
    have eq (m : ℤ) : ∫ x, plateau δ N m x.1 ∂pairLaw d = ∫ x, plateau δ N m x ∂radiusLaw d :=
      tendsto_nhds_unique (law m) (c m)
    simp_rw [eq]
    refine (mul_le_mul_of_nonneg_left (show _ ≤ ε/(4*(B+1)) by linarith) B0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have y := cell_error (P := pairLaw d) (δ := δ) measurable_fst (a := ε/4) N iz
    (fun m => iy (δ*m)) bz (fun x m hm => by simpa only [rounded, hm] using ne x)
  have t := (((tendsto_finsetSum (indices N) fun m _ => law m).const_sub 1).const_mul B).add
    ((tendsto_finsetSum (indices N) fun m _ => cell δ δ0 N m).sub_const (∫ x, Z x ∂pairLaw d)).abs
  rw [abs_sub_comm] at y
  filter_upwards [t.eventually_le_const (by linarith : _ < ε)] with n hn
  have x := cell_error (P := graphLaw d n) (U := perron d) (δ := δ) .of_discrete (a := 0) N
    (X := fun A => X (rounded δ (perron d A)) n A) (Y := fun m => X (δ*m) n)
    .of_finite (fun _ => .of_finite) (fun A => bx _ n A) (fun A m hm => by simp [rounded, hm])
  exact (abs_sub_le _ _ _).trans ((add_le_add_left x _).trans (by simpa only [zero_add] using hn))

end SparseEdge.Limit
