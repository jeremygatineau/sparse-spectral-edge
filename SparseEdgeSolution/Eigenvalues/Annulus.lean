module

public import SparseEdgeSolution.Eigenvalues.Sort
public import SparseEdge.Bulk.EdgeEntries
public import SparseEdge.Bulk.EdgeVelocity
public import SparseEdge.Further.EdgeIntensity

@[expose] public section

/-!
# Two eigenvalues at the same distance from a point

In the finite Gaussian matrices the density of pairs of eigenvalues is at most `π⁻²`. So the probability of two
eigenvalues in an annulus of area `s` is at most `(s/π)²`. A disk is covered by thin annuli, and the sum of
these bounds tends to zero with their width.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeCanonical Eigen Assembly Limit MicroLaw
open scoped Real ENNReal

/-! ### From the lists to the eigenvalues of a Gaussian matrix -/

/-- A statistic of the points of the pencil has the law of the statistic of the unscaled eigenvalues. -/
lemma law_statistic {m : ℕ} (hm : 0 < m) {f : ℂ → ℝ} (tf : Test f) {s : Set ℝ} (hs : MeasurableSet s) :
    EdgeCanonical.law m {g | statistic f (EdgeCanonical.window m g).roots ∈ s} =
      ensemble m {z | ∑ i, f (z i - √m) ∈ s} := by
  let f' (w : ℂ) := f (w - √m)
  have tf' : Test f' := by simpa [f', sub_eq_add_neg] using tf.affine one_ne_zero (-(√m : ℂ))
  have e0 (g) : statistic f (EdgeCanonical.window m g).roots = statistic f (ginibrePoints complexNoise (-g)) :=
    edge_zeros hm g f
  have n0 : (√m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m)).ne'
  have e1 (g : Fin m × Fin m × Fin complexNoise.c → ℝ) :
      statistic f (ginibrePoints complexNoise g) = statistic f' (matrixGinibrePoints m (complexNoise.mat g)) := by
    have p := eigenvalues_affine (inv_ne_zero n0) 0 (complexNoise.mat g)
    rw [zero_smul, add_zero] at p
    rw [ginibrePoints, Complex.ofReal_inv, p, statistic_map, statistic_map]
    refine congrArg (statistic · _) (funext fun x => ?_)
    simp only [f']
    congr 1; field_simp; ring
  have sm := noise_symmetric (Fin m × Fin m × Fin complexNoise.c)
  have m1 : MeasurableSet {g : Fin m × Fin m × Fin complexNoise.c → ℝ |
      statistic f (ginibrePoints complexNoise g) ∈ s} := measurable_ginibre complexNoise tf hs
  have m2 : MeasurableSet {G | statistic f' (matrixGinibrePoints m G) ∈ s} :=
    measurable_matrixGinibre_statistic m f' tf' hs
  have m3 : MeasurableSet {z | statistic f' (ensemblePoints m z) ∈ s} := measurable_ensemble_statistic m f' tf' hs
  have mp := measurePreserving_complexNoise_mat (Fin m) (Fin m)
  have q := lintegral_matrixGinibrePoints m (F := fun Z => s.indicator 1 (statistic f' Z))
    ((measurable_one.indicator hs).comp (measurable_ensemble_statistic m f' tf'))
  have q' : matrixGinibre m {G | statistic f' (matrixGinibrePoints m G) ∈ s} =
      ensemble m {z | statistic f' (ensemblePoints m z) ∈ s} := by
    rw [← lintegral_indicator_one m2, ← lintegral_indicator_one m3]; exact q
  simp only [e0]
  refine (sm.measure_preimage m1.nullMeasurableSet).trans ?_
  simp only [e1]
  refine (mp.measure_preimage m2.nullMeasurableSet).trans (q'.trans ?_)
  simp only [statistic_ensemblePoints, f']

/-- The points of a list are some of the points of the pencil. -/
lemma sum_read_le (R : ℝ) (A : WindowPencil) {f : ℂ → ℝ} (h0 : ∀ z, 0 ≤ f z) :
    ∑ i, f ((EdgeLists.read R A).2.1 i) ≤ statistic f A.roots := by
  have e : ∑ i, f ((EdgeLists.read R A).2.1 i) = statistic f (A.inside R) := by
    rw [WindowPencil.diskList_eq, statistic, Multiset.map_map]; rfl
  rw [e]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.filter_le (fun z : ℂ => ‖z‖ ≤ R) A.roots)
  have : statistic f A.roots = statistic f (A.inside R) + statistic f t := by
    conv_lhs => rw [ht]
    simp only [statistic, Multiset.map_add, Multiset.sum_add]; rfl
  rw [this]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg (by simp only [Multiset.mem_map]; rintro _ ⟨z, -, rfl⟩; exact h0 z))

lemma sum_read_eq {R : ℝ} (A : WindowPencil) {f : ℂ → ℝ} (h : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) :
    ∑ i, f ((EdgeLists.read R A).2.1 i) = statistic f A.roots := by
  have e : ∑ i, f ((EdgeLists.read R A).2.1 i) = statistic f (A.inside R) := by
    rw [WindowPencil.diskList_eq, statistic, Multiset.map_map]; rfl
  rw [e]
  change statistic f (A.roots.filter fun z => ‖z‖ ≤ R) = _
  induction A.roots using Multiset.induction with
  | empty => rfl
  | cons z X ih =>
    by_cases hz : ‖z‖ ≤ R
    · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => ‖z‖ ≤ R) X hz]; simp only [statistic, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
      rw [ih]
    · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => ‖z‖ ≤ R) X hz, ih]
      simp only [statistic, Multiset.map_cons, Multiset.sum_cons]
      rw [show f z = 0 by by_contra c; exact hz (h z c), zero_add]

/-! ### Two points in a set of small area -/

/-- The probability of two eigenvalues where `f > 0` is at most the square of the area over `π`. -/
lemma pair_bound (m : ℕ) {f b : ℂ → ℝ} (cf : Continuous f) (f1 : ∀ z, f z ≤ 1)
    (cb : Continuous b) (sb : HasCompactSupport b) (b0 : ∀ z, 0 ≤ b z) (fb : ∀ z, f z ≠ 0 → b z = 1) :
    ensemble m {z | 1 < ∑ i, f (z i)} ≤ ENNReal.ofReal (((∫ z, b z) / π) ^ 2) := by
  let g (z : Fin 2 → ℂ) := ∏ i, b (z i)
  have cg : Continuous g := continuous_finsetProd _ fun i _ => cb.comp (continuous_apply i)
  have ig : Integrable g := Integrable.fintype_prod (μ := fun _ : Fin 2 => volume)
    (f := fun _ => b) fun _ => cb.integrable_of_hasCompactSupport sb
  have gp (z) : 0 ≤ g z := Finset.prod_nonneg fun _ _ => b0 _
  have bound (z : Fin 2 → ℂ) : g z * corr (truncKernel m) z ≤ g z * (1 / π) ^ 2 :=
    mul_le_mul_of_nonneg_left (truncCorr_bounds m z).2 (gp z)
  have hi : Integrable (fun z => g z * corr (truncKernel m) z) := by
    refine (ig.mul_const ((1 / π) ^ 2)).mono' (cg.mul (continuous_corr (continuous_truncKernel m) 2)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gp z) (truncCorr_bounds m z).1)]
    exact bound z
  obtain ⟨is, es⟩ := ensemble_ordered m cg hi
  have ms : MeasurableSet {z : Fin m → ℂ | 1 < ∑ i, f (z i)} := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => cf.measurable.comp (measurable_pi_apply i))
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ensemble m) _), ← measureReal_def, ← integral_indicator_one ms]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (integral_mono ((integrable_const _).indicator ms) is ?_) ?_
  · intro z
    by_cases hz : 1 < ∑ i, f (z i)
    · rw [Set.indicator_of_mem (s := {z : Fin m → ℂ | 1 < ∑ i, f (z i)}) hz, Pi.one_apply]
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans hz).ne'
      obtain ⟨j, hj, hij⟩ : ∃ j, f (z j) ≠ 0 ∧ i ≠ j := by
        by_contra! h
        rw [Finset.sum_eq_single i (fun j _ hji => by by_contra c; exact hji (h j c).symm) (by simp)] at hz
        exact hz.not_ge (f1 _)
      let e : Fin 2 ↪ Fin m := ⟨![i, j], by
        intro x y; fin_cases x <;> fin_cases y <;> simp [hij, hij.symm]⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun e : Fin 2 ↪ Fin m => g (z ∘ e))
        (fun _ _ => gp _) (Finset.mem_univ e))
      unfold g; rw [Fin.prod_univ_two]; change 1 ≤ b (z i) * b (z j); rw [fb _ hi, fb _ hj, mul_one]
    · rw [Set.indicator_of_notMem (s := {z : Fin m → ℂ | 1 < ∑ i, f (z i)}) hz]
      exact Finset.sum_nonneg fun _ _ => gp _
  rw [es]
  refine (integral_mono hi (ig.mul_const _) bound).trans_eq ?_
  unfold g
  rw [integral_mul_const, integral_fintype_prod_volume_eq_pow (fun z => b z), Fintype.card_fin]
  ring

/-- The area of an annulus. -/
lemma annulus_area (a : ℂ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    volume.real {z : ℂ | |‖z - a‖ ^ 2 - c| ≤ s} ≤ 2 * π * s := by
  by_cases h : c + s < 0
  · have : {z : ℂ | |‖z - a‖ ^ 2 - c| ≤ s} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
      have := (abs_le.1 (show |‖z - a‖ ^ 2 - c| ≤ s from hz)).2
      nlinarith [sq_nonneg ‖z - a‖]
    rw [this, measureReal_empty]; positivity
  have h := not_lt.1 h
  have sub : {z : ℂ | |‖z - a‖ ^ 2 - c| ≤ s} ⊆ closedBall a √(c + s) \ ball a √(max (c - s) 0) := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 (show |‖z - a‖ ^ 2 - c| ≤ s from hz)
    refine ⟨?_, fun hb => ?_⟩
    · rw [mem_closedBall, dist_eq_norm]; exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [mem_ball, dist_eq_norm, Real.lt_sqrt (norm_nonneg _)] at hb
      rcases lt_max_iff.1 hb with k | k
      · linarith
      · nlinarith [sq_nonneg ‖z - a‖]
  have sb : ball a √(max (c - s) 0) ⊆ closedBall a √(c + s) :=
    (ball_subset_closedBall).trans (closedBall_subset_closedBall (Real.sqrt_le_sqrt (max_le (by linarith) h)))
  refine (measureReal_mono sub (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)).trans ?_
  rw [measureReal_sdiff sb measurableSet_ball measure_closedBall_lt_top.ne]
  have v1 : volume.real (closedBall a √(c + s)) = (c + s) * π := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt h]; rfl
  have v2 : volume.real (ball a √(max (c - s) 0)) = max (c - s) 0 * π := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_right _ _)]; rfl
  rw [v1, v2]
  nlinarith [Real.pi_pos, le_max_left (c - s) 0, mul_le_mul_of_nonneg_right (le_max_left (c - s) 0) Real.pi_pos.le]

end SparseEdge.EigenvalueLimits
