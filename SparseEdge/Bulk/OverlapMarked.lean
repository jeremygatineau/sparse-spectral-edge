module

public import SparseEdge.Bulk.OverlapInner

@[expose] public section


/-! # Joint law of a marked eigenvalue, its overlap and the other eigenvalues

One Schur step turns the overlap into the excess of the residual matrix. The
squared determinant is a function of the residual spectrum, so the law of the
excess given that spectrum applies. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk.Overlap
open Assembly Eigen EdgeCanonical MicroLaw

private lemma measurable_residual (n : ℕ) (z : ℂ) {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) =>
      Φ (excess (Matrix.of p.2) p.1 z) (eigenvalues (Matrix.of p.2)) := by
  have hq : Measurable fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) => ((Matrix.of p.2 : Square n), p.1) :=
    ((Matrix.measurable_of _ _ ℂ).comp measurable_snd).prodMk measurable_fst
  have he := (measurable_excess (ι := Fin n) z).comp hq
  exact (hΦ.measurable_roots (ι := Fin n)).comp (he.prodMk hq.fst)

/-- The law of the excess, weighted by the squared determinant. -/
private lemma residual_law (n : ℕ) {Ψ : ℂ × ℝ → Multiset ℂ → ℝ≥0∞} (hΨ : SpectralTest Ψ) (z : ℂ) :
    (∫⁻ r, ∫⁻ G, ENNReal.ofReal (‖(Matrix.of G).charpoly.eval z‖^2) *
        Ψ (z,excess (Matrix.of G) r z) (eigenvalues (Matrix.of G))
        ∂gaussMat (Fin n) (Fin n) ∂gaussVec (Fin n)) =
      ∫⁻ w, ∫⁻ g, (∏ i, distances z (w i)) * Ψ (z,factors z w g) (ensemblePoints n w)
        ∂gaussVec (Fin n) ∂ensemble n := by
  let Φ (o : ℝ) (Z : Multiset ℂ) := (Z.map (distances z)).prod * Ψ (z,o) Z
  have hd : Measurable (distances z) := by unfold distances; fun_prop
  have hΦ : SpectralTest Φ := fun m => by
    refine Measurable.mul ?_ ((hΨ.comp (measurable_const.prodMk measurable_id)) m)
    simp only [Multiset.map_map, Finset.prod_map_val]
    exact Finset.measurable_prod _ fun i _ => hd.comp ((measurable_pi_apply i).comp measurable_snd)
  have hm := measurable_residual n z hΦ
  simp only [← distances_prod]
  refine (lintegral_lintegral_swap hm.aemeasurable).trans ((inner n z hΦ).trans ?_)
  simp only [Φ, ensemblePoints, Multiset.map_map, Finset.prod_map_val, Function.comp_def]

/-- Joint law of a marked eigenvalue, its overlap and the other eigenvalues. -/
theorem marked_law (n : ℕ) {Ψ : ℂ × ℝ → Multiset ℂ → ℝ≥0∞} (hΨ : SpectralTest Ψ) :
    (∫⁻ G, ((eigenvalues (Matrix.of G)).map fun z =>
        Ψ (z,(overlap (Matrix.of G) 1 z z).re) ((eigenvalues (Matrix.of G)).erase z)).sum
        ∂gaussMat (Fin (n+1)) (Fin (n+1))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * n.factorial)) * ENNReal.ofReal (Real.exp (-‖z‖^2)) *
        ∫⁻ w, ∫⁻ g, (∏ i, distances z (w i)) * Ψ (z,factors z w g) (ensemblePoints n w)
          ∂gaussVec (Fin n) ∂ensemble n := by
  let F (A : Square (n+1)) (z : ℂ) := Ψ (z,(overlap A 1 z z).re) ((eigenvalues A).erase z)
  have hF : Measurable (Function.uncurry F) :=
    (hΨ.erase.measurable_roots (ι := Fin (n+1))).comp
      (((measurable_snd.prodMk measurable_overlap).prodMk measurable_snd).prodMk measurable_fst)
  refine (schur_step hF (fun z r D => Ψ (z,excess D r z) (eigenvalues D))
    (.of_forall fun z => .of_forall fun G hz x r => ?_)).trans (lintegral_congr fun z => ?_)
  · have hu := chartU_star_mul x
    simp only [F]
    rw [overlap_reindex, overlap_unitary _ _ hu, overlap_triangular _ _ _ hz,
      reindex_roots, conjugate_roots _ _ hu, triangular_roots, Multiset.erase_cons_head]
  exact congrArg (_ * ·) (residual_law n hΨ z)

end SparseEdge.Bulk.Overlap
