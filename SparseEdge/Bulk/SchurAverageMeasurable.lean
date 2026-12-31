module

public import SparseEdge.Bulk.Ordered

@[expose] public section


/-! # Joint measurability of Schur data and the residual Gaussian mean -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι

theorem measurable_compress :
    Measurable (fun p : Matrix (J) (J) ℂ × (ι → ℂ) => compress p.1 p.2) := by
  have hv := (continuous_chartV (ι := ι)).comp
    (continuous_snd (X := Matrix (J) (J) ℂ))
  exact ((hv.matrix_conjTranspose.matrix_mul continuous_fst).matrix_mul hv).measurable

theorem measurable_lineWeight :
    Measurable (fun p : Matrix (J) (J) ℂ × ℂ × (ι → ℂ) => lineWeight p.1 p.2.1 p.2.2) := by
  have h := continuous_chartVec (ι := ι)
  apply Continuous.measurable
  simp only [lineWeight, mulVec, dotProduct]
  fun_prop

theorem measurable_reduced (n k : ℕ) :
    Measurable (fun p : Square (n+k) × Frame n k => reduced p.1 p.2) := by
  have hr : Continuous (fun p : Square (n+k) × Frame n k => remaining p.2) :=
    continuous_matrix fun i j =>
      (continuous_snd (X := Square (n+k)) (Y := Frame n k)).matrix_elem i (Sum.inr j)
  exact ((hr.matrix_conjTranspose.matrix_mul continuous_fst).matrix_mul hr).measurable

theorem measurable_residualMean (n k : ℕ) {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : (Fin k → ℂ) × Square n => residualMean p.1 h p.2) := by
  unfold residualMean
  apply Measurable.lintegral_prod_right
  have hA : Measurable (fun p : ((Fin k → ℂ) × Square n) × (Fin n → Fin n → ℂ) =>
      p.1.2 + Matrix.of p.2) :=
    measurable_fst.snd.add ((Matrix.measurable_of _ _ ℂ).comp measurable_snd)
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) ?_
  · exact ((continuous_eval_charpoly.measurable.comp
      (hA.prodMk ((measurable_pi_apply i).comp measurable_fst.fst))).norm.pow_const
      2).ennreal_ofReal
  · simp only [← rootArray_map, Multiset.map_map, Finset.prod_map_val]
    exact Finset.measurable_prod _ fun j _ => hh.comp ((measurable_rootArray j).comp hA)

end SparseEdge.Bulk
