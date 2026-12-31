module

public import SparseEdge.Bulk.EdgeSimpleDisk

@[expose] public section


open MeasureTheory Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeSimple
open Eigen Assembly Limit MicroLaw

lemma transfer (m : ℕ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    matrixGinibre m {G | 1 < statistic (cut a hr) (matrixGinibrePoints m G)} ≤
      ENNReal.ofReal ((4*r)^4) := by
  let f := cut a hr
  have tf : Test f := ⟨f.contDiff,f.hasCompactSupport⟩
  let F (Z : Multiset ℂ) : ℝ≥0∞ := if 1 < statistic f Z then 1 else 0
  have he : MeasurableSet {z | 1 < statistic f (ensemblePoints m z)} :=
    measurableSet_lt measurable_const (measurable_ensemble_statistic m f tf)
  have hm : MeasurableSet {G | 1 < statistic f (matrixGinibrePoints m G)} :=
    measurableSet_lt measurable_const (measurable_matrixGinibre_statistic m f tf)
  have eq := lintegral_matrixGinibrePoints m (F := F) (Measurable.ite he measurable_const measurable_const)
  change (∫⁻ G, {G | 1 < statistic f (matrixGinibrePoints m G)}.indicator (1 : (Fin m → Fin m → ℂ) → ℝ≥0∞) G ∂matrixGinibre m) =
    ∫⁻ z, {z | 1 < statistic f (ensemblePoints m z)}.indicator (1 : (Fin m → ℂ) → ℝ≥0∞) z ∂ensemble m at eq
  rw [lintegral_indicator hm,lintegral_indicator he] at eq
  simp only [Pi.one_apply,setLIntegral_one] at eq
  exact eq.trans_le (disk m a hr)

lemma finite (m : ℕ) (hm : 0 < m) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    std (Fin m × Fin m × Fin complexNoise.c)
      {g | 1 < statistic (cut a hr) (ginibrePoints complexNoise g)} ≤ ENNReal.ofReal ((4*r)^4) := by
  let b : ℂ := a + (Real.sqrt m : ℂ)
  have h := measurePreserving_complexNoise_mat (Fin m) (Fin m)
  have ms : MeasurableSet {G | 1 < statistic (cut b hr) (matrixGinibrePoints m G)} :=
    measurableSet_lt measurable_const (measurable_matrixGinibre_statistic m _
      ⟨(cut b hr).contDiff,(cut b hr).hasCompactSupport⟩)
  refine le_trans ?_ (transfer m b hr)
  change _ ≤ gaussMat (Fin m) (Fin m) _
  rw [← h.map_eq, Measure.map_apply h.measurable ms]
  apply measure_mono
  intro g hg
  change 1 < statistic (cut a hr) (ginibrePoints complexNoise g) at hg
  change 1 < statistic (cut b hr) (eigenvalues (complexNoise.mat g))
  have s : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < m)).ne'
  have e := eigenvalues_affine (inv_ne_zero s) 0 (complexNoise.mat g)
  rw [zero_smul,add_zero] at e
  rw [ginibrePoints,Complex.ofReal_inv,e,statistic_map,statistic_map] at hg
  refine hg.trans_eq (congrArg (fun f => statistic f (eigenvalues (complexNoise.mat g))) ?_)
  funext x
  rw [ContDiffBump.apply,ContDiffBump.apply]
  rw [show (Real.sqrt m : ℂ) * ((Real.sqrt m : ℂ)⁻¹ * x + 0 - 1) - a = x - b by
    unfold b; field_simp; ring]
  rfl

abbrev law := (edgeLaw complexNoise : Measure Configuration)

lemma limit (a : ℂ) {r : ℝ} (hr : 0 < r) :
    law {x | 1 < ∫ z, cut a hr z ∂points x} ≤ ENNReal.ofReal ((4*r)^4) := by
  let f := cut a hr
  have h := (edge_process (N := complexNoise) (.inl rfl) (f := fun _ : Fin 1 => (f : ℂ → ℝ))
    (fun _ => ⟨f.contDiff,f.hasCompactSupport⟩)).continuous_comp (continuous_apply 0)
  have p := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
    (isOpen_Ioi (a := (1:ℝ)))
  simp only [ProbabilityMeasure.coe_mk] at p
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Ioi] at p
  refine p.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro c hc
  obtain ⟨m,hm,hc⟩ := ((eventually_gt_atTop 0).and hc).exists
  refine hc.trans ?_
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable m) measurableSet_Ioi]
  exact finite m hm a hr
end SparseEdge.Bulk.EdgeSimple
