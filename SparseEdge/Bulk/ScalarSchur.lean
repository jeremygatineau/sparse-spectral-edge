module

public import SparseEdge.Bulk.ScalarSchurColumn

@[expose] public section


/-! # Scalar Schur substitution for unweighted matrix volume -/

noncomputable section
open MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "V" => ι → ℂ
local notation "R" => ι → ι → ℂ

omit [DecidableEq ι] in
private theorem reorder_schur {G : (V × R) → ℂ → V → ℝ≥0∞}
    (hG : Measurable fun p : (V × R) × ℂ × V => G p.1 p.2.1 p.2.2) :
    (∫⁻ b, ∫⁻ z, ∫⁻ x, G b z x) = ∫⁻ z, ∫⁻ x, ∫⁻ b, G b z x := by
  let : SigmaFinite (volume : Measure (R)) := inferInstanceAs
    (SigmaFinite (Measure.pi fun _ : ι => (volume : Measure (V))))
  have hm : Measurable (Function.uncurry fun b => fun p : ℂ × V => G b p.1 p.2) := hG
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume) (ν := volume)
    hm.aemeasurable).trans ?_)
  · refine lintegral_congr fun b => ?_
    exact (lintegral_prod (μ := volume) (ν := volume) _
      (hG.comp measurable_prodMk_left).aemeasurable).symm
  · exact lintegral_prod (μ := volume) (ν := volume) _ hm.lintegral_prod_left.aemeasurable

omit [DecidableEq ι] in
private theorem join_schur {G : (V × R) → ℂ → V → ℝ≥0∞}
    (hG : Measurable fun p : (V × R) × ℂ × V => G p.1 p.2.1 p.2.2) :
    (∫⁻ b, ∫⁻ z, ∫⁻ x, G b z x) =
      ∫⁻ z, ∫⁻ x, ∫⁻ B : J → ι → ℂ, G (B (.inl ()), fun i => B (.inr i)) z x := by
  refine (reorder_schur (G := G) hG).trans ?_
  refine lintegral_congr fun z => lintegral_congr fun x => ?_
  let : SigmaFinite (volume : Measure (R)) := inferInstanceAs
    (SigmaFinite (Measure.pi fun _ : ι => (volume : Measure (V))))
  have mp := volume_measurePreserving_sumPiEquivProdPi (fun _ : J => (V))
  have hj := ((volume_preserving_funUnique Unit (V)).prod
    (MeasurePreserving.id (volume : Measure (R)))).comp mp
  exact (hj.lintegral_comp (f := fun b => G b z x)
    (hG.comp (measurable_prodMk_right (y := (z,x))))).symm

/-- Integrate the multiset of eigenvalues by introducing the unnormalized
eigenvector (1,x) and retaining all columns except the first. -/
theorem lintegral_scalarSchur {F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hroot : Measurable fun A : J → J → ℂ =>
      ((Matrix.of A).charpoly.roots.map (F (Matrix.of A))).sum) :
    (∫⁻ A : J → J → ℂ, ((Matrix.of A).charpoly.roots.map (F (Matrix.of A))).sum) =
      ∫⁻ z : ℂ, ∫⁻ x : V, ∫⁻ B : J → ι → ℂ,
        let r := B (.inl ())
        let D := Matrix.of (fun i => B (.inr i))
        let T := marked (z - r ⬝ᵥ x) r ((z • 1 - D) *ᵥ x) D
        ENNReal.ofReal (‖T.charpoly.derivative.eval z‖ ^ 2) * F T z := by
  refine (lintegral_marked hroot).trans ?_
  refine Eq.trans ?_ (join_schur (G := schurWeight F)
    (measurable_schurWeight hF))
  · exact lintegral_congr_ae (ae_marked_blocks.mono fun b hb => lintegral_schurWeight hF b hb)

end SparseEdge.Bulk
