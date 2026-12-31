module

public import SparseEdge.Bulk.MarkedCoprime
public import Mathlib.MeasureTheory.Constructions.Pi
public import SparseEdge.Bulk.Area
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section


/-! # Splitting off a first row and column in product Lebesgue measure -/

noncomputable section
open MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "V" => ι → ℂ
local notation "R" => ι → ι → ℂ


theorem volume_sumUnit (ι E : Type) [Fintype ι] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] :
    MeasurePreserving (fun p : E × (ι → E) => Sum.elim (fun _ : Unit => p.1) p.2) := by
  exact (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ ι => E)).comp
    (((volume_preserving_funUnique Unit E).symm _).prod (MeasurePreserving.id volume))

omit [DecidableEq ι] in
theorem volume_marked :
    MeasurePreserving (fun p : (V × R) × (ℂ × V) =>
      fun i j => marked p.2.1 p.1.1 p.2.2 (Matrix.of p.1.2) i j) := by
  have rows := measurePreserving_pi (fun _ : J => (volume : Measure (ℂ × V)))
    (fun _ => (volume : Measure (J → ℂ))) (fun _ => volume_sumUnit ι ℂ)
  have join := rows.comp ((volume_measurePreserving_arrowProdEquivProdArrow ℂ (V) (J)).symm _)
  have h := join.comp (((volume_sumUnit ι ℂ).prod (volume_sumUnit ι (V))).comp
    Measure.measurePreserving_swap)
  convert h using 1
  funext p i j
  cases i <;> cases j <;> rfl

omit [DecidableEq ι] in
theorem lintegral_marked {G : (J → J → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ A, G A) = ∫⁻ b : V × R, ∫⁻ c : V, ∫⁻ a : ℂ,
      G (marked a b.1 c (Matrix.of b.2)) := by
  rw [← volume_marked.lintegral_comp hG]
  refine (lintegral_prod (μ := volume) (ν := volume) _
    (hG.comp volume_marked.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun b => ?_
  exact lintegral_prod_symm (μ := volume) (ν := volume) _ ((hG.comp volume_marked.measurable).comp
    measurable_prodMk_left).aemeasurable

theorem ae_marked_blocks :
    ∀ᵐ b : V × R, ∀ᵐ c : V,
      IsCoprime (marked 0 b.1 c (Matrix.of b.2)).charpoly (Matrix.of b.2).charpoly := by
  let : SigmaFinite (volume : Measure (R)) := inferInstanceAs
    (SigmaFinite (Measure.pi fun _ : ι => (volume : Measure (V))))
  have h := ((MeasurePreserving.id (volume : Measure (V))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure (R))) (ν := (volume : Measure (V)))))
  have hh := h.quasiMeasurePreserving.ae (ae_marked_isCoprime ι)
  exact Measure.ae_ae_of_ae_prod
    ((measurePreserving_prodAssoc volume volume volume).quasiMeasurePreserving.ae
      hh)

end SparseEdge.Bulk
