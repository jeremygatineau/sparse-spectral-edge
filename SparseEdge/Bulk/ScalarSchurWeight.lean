module

public import SparseEdge.Bulk.ScalarSchurBlocks
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section


/-! # Measurable weights in the two scalar Schur substitutions -/

noncomputable section
open MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "V" => ι → ℂ
local notation "R" => ι → ι → ℂ

local notation "Test" => Matrix (J) (J) ℂ → ℂ → ℝ≥0∞

theorem continuous_eval_charpoly :
    Continuous fun p : Matrix ι ι ℂ × ℂ => p.1.charpoly.eval p.2 := by
  simp only [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
  exact (continuous_snd.smul continuous_const |>.sub continuous_fst).matrix_det

theorem measurable_eval_derivative_charpoly :
    Measurable fun p : Matrix ι ι ℂ × ℂ => p.1.charpoly.derivative.eval p.2 := by
  simpa only [Polynomial.deriv] using measurable_deriv_with_param
    (f := fun A : Matrix ι ι ℂ => fun z : ℂ => A.charpoly.eval z)
    continuous_eval_charpoly

omit [DecidableEq ι] [Fintype ι] in
theorem continuous_marked {α : Type} [TopologicalSpace α]
    {a : α → ℂ} {r c : α → V} {D : α → Matrix ι ι ℂ}
    (ha : Continuous a) (hr : Continuous r) (hc : Continuous c) (hD : Continuous D) :
    Continuous fun t => marked (a t) (r t) (c t) (D t) := by
  apply continuous_matrix
  rintro (i|i) (j|j)
  · exact ha
  · exact (continuous_apply j).comp hr
  · exact (continuous_apply i).comp hc
  · exact (continuous_apply j).comp ((continuous_apply i).comp (show Continuous
      (fun t => fun i j => D t i j) from hD))

/-- The derivative factor after substituting the marked scalar. The explicit
quotient rule gives a measurable extension across the finitely many poles. -/
def pencilWeight (F : Test) (r : V) (D : Matrix ι ι ℂ) (c : V) (z : ℂ) : ℝ≥0∞ :=
  let P := (marked 0 r c D).charpoly
  let Q := D.charpoly
  let w := (P.derivative.eval z * Q.eval z - P.eval z * Q.derivative.eval z) / Q.eval z ^ 2
  ENNReal.ofReal (‖w‖ ^ 2) * F (marked (P.eval z / Q.eval z) r c D) z

theorem measurable_pencilWeight {F : Test} (hF : Measurable (Function.uncurry F))
    (r : V) (D : Matrix ι ι ℂ) : Measurable (Function.uncurry (pencilWeight F r D)) := by
  have h := (continuous_marked (a := fun _ : V × ℂ => 0) (r := fun _ => r)
    (D := fun _ => D) continuous_const continuous_const continuous_fst continuous_const).prodMk
      continuous_snd
  have d := (continuous_const (y := D) (X := V × ℂ)).prodMk continuous_snd
  have hp := (continuous_eval_charpoly.comp h).measurable
  have hq := (continuous_eval_charpoly.comp d).measurable
  have hp' := measurable_eval_derivative_charpoly.comp h.measurable
  have hq' := measurable_eval_derivative_charpoly.comp d.measurable
  have m := continuous_marked (a := fun p : ℂ × V => p.1) (r := fun _ => r)
    (D := fun _ => D) continuous_fst continuous_const continuous_snd continuous_const
  exact (((((hp'.mul hq).sub (hp.mul hq')).div (hq.pow_const 2)).norm.pow_const 2).ennreal_ofReal).mul
    (hF.comp ((m.measurable.comp ((hp.div hq).prodMk measurable_fst)).prodMk measurable_snd))

def schurWeight (F : Test) (b : V × R) (z : ℂ) (x : V) : ℝ≥0∞ :=
  let D := Matrix.of b.2
  let T := marked (z - b.1 ⬝ᵥ x) b.1 ((z • 1 - D) *ᵥ x) D
  ENNReal.ofReal (‖T.charpoly.derivative.eval z‖ ^ 2) * F T z

theorem measurable_schurWeight {F : Test} (hF : Measurable (Function.uncurry F)) :
    Measurable fun p : (V × R) × ℂ × V => schurWeight F p.1 p.2.1 p.2.2 := by
  have ht : Continuous fun p : (V × R) × ℂ × V =>
      marked (p.2.1 - p.1.1 ⬝ᵥ p.2.2) p.1.1
        ((p.2.1 • 1 - Matrix.of p.1.2) *ᵥ p.2.2) (Matrix.of p.1.2) := by
    apply continuous_marked
    · unfold dotProduct
      fun_prop
    · fun_prop
    · apply continuous_pi
      intro i
      simp only [mulVec, dotProduct]
      fun_prop
    · exact continuous_fst.snd
  have m := (ht.prodMk continuous_snd.fst).measurable
  exact (((measurable_eval_derivative_charpoly.comp m).norm.pow_const 2).ennreal_ofReal).mul
    (hF.comp m)

end SparseEdge.Bulk
