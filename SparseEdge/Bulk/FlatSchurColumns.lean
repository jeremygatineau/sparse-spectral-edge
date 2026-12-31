module

public import SparseEdge.Bulk.Chart
public import SparseEdge.Bulk.ScalarSchurWeight
public import SparseEdge.Bulk.Volume

@[expose] public section


/-! # Substituting the images of the orthogonal frame for the free columns -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "V" => ι → ℂ
local notation "R" => ι → ι → ℂ
local notation "Test" => Matrix (J) (J) ℂ → ℂ → ℝ≥0∞

/-- The eigenvector equation determines the first column from all the others. -/
private theorem marked_of_chart (x : V) (z : ℂ) (A : Matrix (J) (J) ℂ)
    (h : A *ᵥ chartVec x = z • chartVec x) :
    marked (z - (A (.inl ()) ∘ Sum.inr) ⬝ᵥ x) (A (.inl ()) ∘ Sum.inr)
      ((z • 1 - A.toBlocks₂₂) *ᵥ x) A.toBlocks₂₂ = A := by
  let r := A (.inl ()) ∘ Sum.inr
  let M := marked (z - r ⬝ᵥ x) r ((z • 1 - A.toBlocks₂₂) *ᵥ x) A.toBlocks₂₂
  have he : M *ᵥ chartVec x = A *ᵥ chartVec x :=
    (marked_chart_mulVec r x A.toBlocks₂₂ z).trans h.symm
  have ht (i : J) (j : ι) : M i (.inr j) = A i (.inr j) := by cases i <;> rfl
  change M = A
  ext i (j|j)
  · have e := congrFun he i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, ht,
      add_left_inj] at e
    exact mul_right_cancel₀ (by simp [chartVec_eq, (chartScale_pos x).ne']) e
  · exact ht i j

omit [Fintype ι] [DecidableEq ι] in
/-- Separate the first row of the free columns from their square lower block. -/
def splitFreeRows (B : J → ι → ℂ) : V × R :=
  (B (.inl ()), fun i => B (.inr i))

private theorem weight_chart (F : Test) (x : V) (z : ℂ) (b : Matrix (J) ι ℂ) :
    schurWeight F (splitFreeRows (fun i j => chartMatrix x z b i (.inr j))) z x =
      ENNReal.ofReal (‖((chartV x)ᴴ * b).charpoly.eval z‖ ^ 2) * F (chartMatrix x z b) z := by
  have he := marked_of_chart x z _ (chartMatrix_mulVec x z b)
  simp only [schurWeight, splitFreeRows]
  simp only [Function.comp_def, toBlocks₂₂] at he
  rw [he, chartMatrix_derivative]

/-- At a fixed marked line and root the change of free columns is affine.
Its linear determinant occurs once for each of the output rows. -/
theorem lintegral_flatSchur_columns {F : Test} (hF : Measurable (Function.uncurry F))
    (z : ℂ) (x : V) :
    (∫⁻ B : J → ι → ℂ, schurWeight F (splitFreeRows B) z x) =
      ENNReal.ofReal ((1 + ∑ i, ‖x i‖ ^ 2)⁻¹) ^ (Fintype.card ι + 1) *
        ∫⁻ b : J → ι → ℂ, ENNReal.ofReal (‖((chartV x)ᴴ * Matrix.of b).charpoly.eval z‖ ^ 2) *
          F (chartMatrix x z (Matrix.of b)) z := by
  let L := ((chartV x).submatrix Sum.inr id)ᴴ
  let shift := fun (i : J) (j : ι) =>
    (z • vecMulVec (chartVec x) (star (chartVec x))) i (.inr j)
  have hd : ‖L.det‖ ^ 2 = (1 + ∑ i, ‖x i‖ ^ 2)⁻¹ := by
    simp only [L, det_conjTranspose, norm_star, chartV_det]
  have hn : L.det ≠ 0 := by
    have hp : 0 < ‖L.det‖ ^ 2 := by rw [hd]; positivity
    exact fun e => by simp [e] at hp
  have hm : Measurable fun B : J → ι → ℂ => schurWeight F (splitFreeRows B) z x := by
    have hs : Measurable (splitFreeRows (ι := ι)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    have hzx : Measurable fun _ : J → ι → ℂ => (z, x) := measurable_const
    have h := (measurable_schurWeight hF).comp (hs.prodMk hzx)
    exact h
  rw [lintegral_rows_add L shift hn hm, hd, Fintype.card_sum, Fintype.card_unit, Nat.add_comm 1]
  congr 1
  refine lintegral_congr fun b => ?_
  have he : (fun i => (b i ᵥ* L) + shift i) =
      (fun i j => chartMatrix x z (Matrix.of b) i (.inr j)) := by
    funext i j
    exact add_comm _ _
  rw [he, weight_chart]

end SparseEdge.Bulk
