module

public import SparseEdge.Noise.TraceWard
public import SparseEdge.Gauss.Quadratic

@[expose] public section


/-! # A fresh Gaussian list in the resolvent quadratic form

The first moment changes by exactly t² times the unnormalized trace.
The second moment is estimated by averaging the two signs of the
Gaussian list, eliminating the first-order change. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal RealInnerProductSpace ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues

set_option maxHeartbeats 900000 in
lemma affine_square {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (v : I → E) :
    Integrable (fun g => ‖x+∑ i, g i • v i‖^2) (std I) ∧
      ∫ g, ‖x+∑ i, g i • v i‖^2 ∂std I = ‖x‖^2+∑ i, ‖v i‖^2 := by
  obtain ⟨a,b⟩ := std_lin (innerₗ E x) v
  obtain ⟨c,e⟩ := white_std.bilin (innerₗ E) v
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at a b c e
  simp_rw [norm_add_sq_real]
  refine ⟨((integrable_const _).add (a.const_mul _)).add c,?_⟩
  rw [integral_add (f := fun g : I → ℝ => ‖x‖^2+2*⟪x, ∑ i, g i • v i⟫) ((integrable_const (‖x‖^2)).add (a.const_mul 2)) c,
    integral_add (integrable_const _) (a.const_mul _), integral_const_mul,b,e]
  simp

variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def image (η : ℝ) (Q : Mat) (x : Fin n → ℂ) := ∑ i, x i • weightRow η Q i
def input (η : ℝ) (Q : Mat) (x : Fin n → ℂ) := η + ‖image η Q x‖^2/η

lemma image_add (η : ℝ) (Q : Mat) (x y : Fin n → ℂ) :
    image η Q (x+y) = image η Q x+image η Q y := by
  simp [image, add_smul,sum_add_distrib]

lemma noise_image (F : Noise) (t η : ℝ) (Q : Mat) (g : RowG n F) :
    image η Q (rowDraw F t g) =
    ∑ p : Fin n × Fin F.c, g p • (((t:ℂ)*F.e p.2) • weightRow η Q p.1) := by
  simp only [image,rowDraw,Fintype.sum_prod_type,Finset.sum_smul,mul_smul,Complex.coe_smul]

lemma energy_mean (F : Noise) (t : ℝ) (Q : Mat) (he : 0 < η) (x : Fin n → ℂ) :
    Integrable (fun g : RowG n F => ‖image η Q (x+rowDraw F t g)‖^2) (std _) ∧
    ∫ g : RowG n F, ‖image η Q (x+rowDraw F t g)‖^2 ∂std _ = ‖image η Q x‖^2+t^2*reg η Q := by
  have e : ∑ p : Fin n × Fin F.c, ‖((t:ℂ)*F.e p.2) • weightRow η Q p.1‖^2 = t^2*reg η Q := by
    rw [← sum_weightRow_sq he Q,Fintype.sum_prod_type]
    simp only [norm_smul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ← Finset.sum_mul,← Finset.mul_sum,F.unit,mul_one]
  simp_rw [image_add,noise_image,← e]
  exact affine_square (image η Q x) fun p : Fin n × Fin F.c => ((t:ℂ)*F.e p.2) • weightRow η Q p.1

lemma input_mean (F : Noise) (t : ℝ) (Q : Mat) (he : 0 < η) (x : Fin n → ℂ) :
    Integrable (fun g : RowG n F => input η Q (x+rowDraw F t g)) (std _) ∧
    ∫ g : RowG n F, input η Q (x+rowDraw F t g) ∂std _ = input η Q x+t^2*reg η Q/η := by
  obtain ⟨a,b⟩ := energy_mean F t Q he x
  unfold input
  refine ⟨(integrable_const _).add (a.div_const _),?_⟩
  rw [integral_add (integrable_const _) (a.div_const _),integral_div,b,add_div,← add_assoc]
  simp

lemma input_nonneg (Q : Mat) (he : 0 < η) (x : Fin n → ℂ) : 0 ≤ input η Q x := by
  unfold input; positivity

lemma input_add (Q : Mat) (he : 0 < η) (x y : Fin n → ℂ) :
    input η Q (x+y) ≤ 2*input η Q x+2*(‖image η Q y‖^2/η) := by
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (image η Q x) (image η Q y)) 2).trans add_sq_le
  rw [input,input,image_add]
  field_simp
  nlinarith

end SparseEdge.TraceLaw.Noisy
