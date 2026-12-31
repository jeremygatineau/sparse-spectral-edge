module

public import SparseEdge.Bulk.MatrixGinibre
public import SparseEdge.Bulk.GaussianLaw
public import SparseEdge.Limit.Process
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section


open MeasureTheory Filter Topology Metric Finset
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeSimple
open Eigen Assembly Limit MicroLaw

def cut (a : ℂ) {r : ℝ} (hr : 0 < r) : ContDiffBump a :=
  ⟨r,2*r,hr,by linarith⟩

lemma disk (m : ℕ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ensemble m {z | 1 < statistic (cut a hr) (ensemblePoints m z)} ≤
      ENNReal.ofReal ((4*r)^4) := by
  let f := cut a hr
  let b := cut a (show 0 < 2*r by positivity)
  let g (z : Fin 2 → ℂ) := ∏ i, b (z i)
  have cg : Continuous g := continuous_finsetProd _ fun i _ => b.continuous.comp (continuous_apply i)
  have ig : Integrable g := Integrable.fintype_prod (μ := fun _ : Fin 2 => volume)
    (f := fun _ => b) fun _ => b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have gp (z) : 0 ≤ g z := prod_nonneg fun _ _ => b.nonneg
  have bound (z : Fin 2 → ℂ) :
      g z * corr (truncKernel m) z ≤ g z * (1/π)^2 :=
    mul_le_mul_of_nonneg_left (truncCorr_bounds m z).2 (gp z)
  have hi : Integrable (fun z => g z * corr (truncKernel m) z) := by
    refine (ig.mul_const ((1/π)^2)).mono' (cg.mul (continuous_corr (continuous_truncKernel m) 2)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gp z) (truncCorr_bounds m z).1)]
    exact bound z
  obtain ⟨is,es⟩ := ensemble_ordered m cg hi
  have ms : MeasurableSet {z | 1 < statistic f (ensemblePoints m z)} :=
    measurableSet_lt measurable_const (measurable_ensemble_statistic m f ⟨f.contDiff,f.hasCompactSupport⟩)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ensemble m) _), ← measureReal_def,
    ← integral_indicator_one ms]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (integral_mono ((integrable_const _).indicator ms) is ?_) ?_
  · intro z
    by_cases hz : 1 < statistic f (ensemblePoints m z)
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      rw [statistic_ensemblePoints] at hz
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans hz).ne'
      obtain ⟨j,hj,hij⟩ : ∃ j, f (z j) ≠ 0 ∧ i ≠ j := by
        by_contra! h
        rw [sum_eq_single i (fun j _ hji => by by_contra c; exact hji (h j c).symm)
          (by simp)] at hz
        exact hz.not_ge f.le_one
      let e : Fin 2 ↪ Fin m := ⟨![i,j], by
        intro x y; fin_cases x <;> fin_cases y <;> simp [hij,hij.symm]⟩
      have one (k : Fin m) (hk : f (z k) ≠ 0) : b (z k) = 1 :=
        b.one_of_mem_closedBall (le_of_not_ge fun h => hk (f.zero_of_le_dist h))
      refine le_trans ?_ (single_le_sum (f := fun e : Fin 2 ↪ Fin m => g (z ∘ e))
        (fun _ _ => gp _) (mem_univ e))
      unfold g; rw [Fin.prod_univ_two]; change 1 ≤ b (z i) * b (z j); rw [one i hi,one j hj,mul_one]
    · rw [Set.indicator_of_notMem hz]
      exact sum_nonneg fun _ _ => gp _
  rw [es]
  refine (integral_mono hi (ig.mul_const _) bound).trans ?_
  have ib := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport (μ := volume)
  have ub : (∫ z, b z) ≤ (4*r)^2 * π := by
    have s := measurableSet_closedBall (x := a) (ε := 4*r)
    have u : (∫ z, b z) ≤ ∫ z, (closedBall a (4*r)).indicator (1 : ℂ → ℝ) z := by
      refine integral_mono ib (integrable_indicator_iff s |>.mpr (integrableOn_const measure_closedBall_lt_top.ne)) ?_
      intro z
      by_cases h : z ∈ closedBall a (4*r)
      · rw [Set.indicator_of_mem h]; exact b.le_one
      rw [Set.indicator_of_notMem h]
      exact le_of_eq (b.zero_of_le_dist (by
        change 2*(2*r) ≤ dist z a
        rw [mem_closedBall] at h; linarith))
    rw [integral_indicator_one s,measureReal_def,Complex.volume_closedBall,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at u
    exact u
  unfold g
  rw [integral_mul_const,integral_fintype_prod_volume_eq_pow (fun z => b z),Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun _ => b.nonneg) ub 2)
    (sq_nonneg _)).trans ?_
  field_simp
  exact le_of_eq (by ring)
end SparseEdge.Bulk.EdgeSimple
