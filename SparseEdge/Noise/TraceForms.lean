module

public import SparseEdge.Noise.TraceLists

@[expose] public section


/-! # Identifying the two Schur inputs with energies of fresh lists -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

lemma input_eq (R : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) {w : ℝ} (hw : 0 < w) :
    input w R y = w + (∑ i, ∑ j, y i*(res w R (.inr i) (.inr j)*conj (y j))).im := by
  rw [input, image,weightRow_form hw,add_right_inj,div_eq_iff hw.ne']
  simp only [dotProduct, mulVec,Pi.star_apply,Complex.star_def, Finset.mul_sum,
    Complex.re_sum, Complex.im_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [res_blocks hw,gramWeight,-Complex.ofReal_pow]
  ring

lemma input_star (R : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) {w : ℝ} (hw : 0 < w) :
    input w Rᴴ y = w + (∑ i, ∑ j, y i*(res w R (.inl i) (.inl j)*conj (y j))).im := by
  rw [input_eq Rᴴ y hw]
  simp [res_blocks hw]

lemma bit_inputs (M : Draw n S.F) (y : Fin n → Bool) {w : ℝ} (hw : 0 < w) :
    input w (S.mat M) (S.bits y) = outForm d S.p (herm (S.mat M)) w y ∧
    input w (S.mat M)ᴴ (S.bits y) = inForm d S.p (herm (S.mat M)) w y := by
  rw [input_eq _ _ hw,input_star _ _ hw]
  constructor <;>
    simp [bits,inForm,outForm,quadratic,imagBlock,res,Complex.im_sum] <;>
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_ <;> ring

lemma legs (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) (i : Fin n) :
    let R := S.full (assemble S.F k (M,y))
    R k (k.succAbove i) = S.row y.2.2 i ∧ R (k.succAbove i) k = conj (S.col y.1 i) := by
  simp [full,Q,Matrix.add_apply,core,row,col,bits,Green.Micro.coord,centerBit,perturb_apply,rowDraw,
    conjugated,assemble,stitch,Fin.succAbove_ne,Ne.symm (Fin.succAbove_ne k i),t,p]

lemma columns (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) (i : Fin n) :
    let J := Green.incident k (S.full (assemble S.F k (M,y)))
    J (.inl i) 0 = 0 ∧ J (.inl i) 1 = conj (S.col y.1 i) ∧
    J (.inr i) 0 = conj (S.row y.2.2 i) ∧ J (.inr i) 1 = 0 := by
  simp [Green.incident,herm,Green.keep,Green.root,(S.legs k M y i).1,(S.legs k M y i).2]

lemma assembled_minor (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) :
    deleted k (S.full (assemble S.F k (M,y))) = S.mat M := by
  rw [full,← minor_eq,remove_assembled]

lemma forms_assembled (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) {w : ℝ} (hw : 0 < w) :
    S.form k (assemble S.F k (M,y)) w 0 = input w (S.mat M) (S.row y.2.2) ∧
    S.form k (assemble S.F k (M,y)) w 1 = input w (S.mat M)ᴴ (S.col y.1) := by
  rw [form,assembled_minor,input_eq _ _ hw,input_star _ _ hw]
  constructor <;> rw [schurInput, Matrix.mul_assoc, Matrix.mul_apply] <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.mul_sum, res, (S.columns k M y _).1,
      (S.columns k M y _).2.1, (S.columns k M y _).2.2.1, (S.columns k M y _).2.2.2]

end SparseEdge.TraceLaw.Noisy.Trial
