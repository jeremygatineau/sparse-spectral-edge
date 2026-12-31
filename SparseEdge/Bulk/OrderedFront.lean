module

public import SparseEdge.Bulk.Ordering

@[expose] public section


/-! # Removing the first selected eigenvalue in a Gaussian integral -/
noncomputable section
open MeasureTheory Matrix
open scoped Real ENNReal
namespace SparseEdge.Bulk
open Assembly

/-- Row and column relabelling of an independent complex Gaussian array. -/
lemma gaussMat_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun g i j => g (e.symm i) (e.symm j)) (gaussMat ι ι) (gaussMat κ κ) := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : ι => gaussVec ι) e.symm).symm
  have h₂ := (measurePreserving_piCongrLeft (fun _ : ι => circular) e.symm).symm
  exact (measurePreserving_pi (fun _ : κ => gaussVec ι) (fun _ => gaussVec κ)
    (f := fun _ x j => x (e.symm j)) fun _ => h₂).comp h₁

variable {n k : ℕ}

lemma schur_front (M : Square (n+1)) {F : ℂ → Multiset ℂ → ℝ≥0∞} (hF : SpectralTest F) :
    (∫⁻ G, markedSum F (eigenvalues (M + Matrix.of G)) ∂gaussMat (Fin (n+1)) (Fin (n+1))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * n.factorial)) *
        ∫⁻ x, ENNReal.ofReal (lineWeight (frontMatrix M) z x) *
          (∫⁻ G, let A := compress (frontMatrix M) x + Matrix.of G
            ENNReal.ofReal (‖A.charpoly.eval z‖^2) * F z (eigenvalues A) ∂gaussMat (Fin n) (Fin n))
          ∂chartLaw (Fin n) := by
  let f := fun A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ =>
    fun z => F z ((eigenvalues A).erase z)
  have hf : Measurable (Function.uncurry f) := hF.measurable_mark
  have hm : Measurable (fun g : (Unit ⊕ Fin n) → (Unit ⊕ Fin n) → ℂ =>
      markedSum F (eigenvalues (frontMatrix M + Matrix.of g))) :=
    (measurable_marked_sum hf).comp (measurable_const (a := fun i j => frontMatrix M i j) |>.add measurable_id)
  have h := source_schur (frontMatrix M) hF
  rw [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  rw [← (gaussMat_reindex (front n)).lintegral_comp hm]
  exact lintegral_congr fun G => congrArg (markedSum F) (congrArg Polynomial.roots
    (Matrix.charpoly_reindex (front n) (M + Matrix.of G)).symm)

def orderedMean {m : ℕ} (M : Square m) (k : ℕ) (g : (Fin k → ℂ) → ℝ≥0∞) (h : ℂ → ℝ≥0∞) :=
  ∫⁻ G, orderedSum k g h (eigenvalues (M + Matrix.of G)) ∂gaussMat (Fin m) (Fin m)

lemma orderedMean_succ (M : Square (n+1)) {g : (Fin (k+1) → ℂ) → ℝ≥0∞} {h : ℂ → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    orderedMean M (k+1) g h =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * n.factorial)) *
        ∫⁻ x, ENNReal.ofReal (lineWeight (frontMatrix M) z x) *
          orderedMean (compress (frontMatrix M) x) k
            (fun w => (∏ i, distances z (w i)) * g (Fin.cons z w))
            (fun u => distances z u * h u) ∂chartLaw (Fin n) := by
  refine (schur_front M (spectral_head hg hh)).trans ?_
  simp only [orderedMean, ← distances_prod, orderedSum_weight]

end SparseEdge.Bulk
