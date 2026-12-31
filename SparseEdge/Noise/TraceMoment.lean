module

public import SparseEdge.Noise.TraceGaussian

@[expose] public section


/-! # The second moment of a fresh list -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal RealInnerProductSpace
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

lemma sign_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (he : 0 < η) :
    (η+‖x+y‖^2/η)^2+(η+‖x-y‖^2/η)^2 ≤
      2*((η+‖x‖^2/η)^2+6*(η+‖x‖^2/η)*(‖y‖^2/η)+(‖y‖^2/η)^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs,mul_pow] at h
  rw [norm_add_sq_real,norm_sub_sq_real]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖y‖)]

set_option maxHeartbeats 700000 in
lemma input_moment (F : Noise) (t : ℝ) (Q : Mat) (he : 0 < η) (x : Fin n → ℂ) :
    let e := t^2*reg η Q/η
    Integrable (fun g : RowG n F => input η Q (x+rowDraw F t g)^2) (std _) ∧
    ((∫ g : RowG n F, input η Q (x+rowDraw F t g)^2 ∂std _) - input η Q x^2) ∈
      Set.Icc 0 (6*input η Q x*e+momC 2*e^2) := by
  intro e
  let C := input η Q x
  let Y := fun g : RowG n F => input η Q (x+rowDraw F t g)
  let Z := fun g : RowG n F => ‖image η Q (rowDraw F t g)‖^2/η
  have e0 : 0 ≤ e := div_nonneg (mul_nonneg (sq_nonneg _) (reg_nonneg he Q)) he.le
  have C0 := input_nonneg Q he x
  have iz : Integrable Z (std _) ∧ ∫ g, Z g ∂std _ = e := by
    obtain ⟨a,b⟩ := energy_mean F t Q he 0
    simp only [zero_add, show image η Q 0 = 0 by simp [image], norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at a b
    exact ⟨a.div_const _, (integral_div _ _).trans (by rw [b])⟩
  have iz2 : Integrable (fun g => Z g^2) (std _) ∧ ∫ g, Z g^2 ∂std _ ≤ momC 2*e^2 := by
    have a := (Drift.row_moment F t Q he 1).integrable
    have b := (integral_mono a a.abs fun _ => le_abs_self _).trans (Drift.row_moment F t Q he 1).le
    simp only [Z,div_pow,e]
    refine ⟨a.div_const _,?_⟩
    rw [integral_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right b (sq_nonneg _)
  have sum (g : RowG n F) : Y g^2+Y (-g)^2 ≤ 2*((C^2+6*C*Z g)+Z g^2) := by
    have neg : image η Q (rowDraw F t (-g)) = -image η Q (rowDraw F t g) := by
      simp [noise_image, sum_neg_distrib]
    simp only [Y,input,image_add,neg,← sub_eq_add_neg]
    exact sign_pair _ _ he
  have i : Integrable (fun g => C^2+6*C*Z g) (std _) := (integrable_const _).add (iz.1.const_mul _)
  have j : Integrable (fun g => C^2+6*C*Z g+Z g^2) (std _) := i.add iz2.1
  have iy : Integrable Y (std _) := (input_mean F t Q he x).1
  have i2 : Integrable (fun g => Y g^2) (std _) :=
    (j.const_mul 2).mono' (iy.aestronglyMeasurable.pow _) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (sum g))
  refine ⟨i2,?_,?_⟩
  · have h := integral_mono (μ := std _) ((iy.const_mul (2*C)).sub (integrable_const (C^2))) i2
      (fun g => show 2*C*Y g-C^2 ≤ Y g^2 by nlinarith [sq_nonneg (Y g-C)])
    rw [integral_sub' (iy.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul,show ∫ g, Y g ∂std _ = C+e from (input_mean F t Q he x).2] at h
    change 0 ≤ (∫ g, Y g^2 ∂std _) - C^2
    nlinarith only [h,mul_nonneg C0 e0]
  · have neg := std_neg (Fin n × Fin F.c)
    have eq : ∫ g, Y (-g)^2 ∂std _ = ∫ g, Y g^2 ∂std _ := by
      have a := integral_map neg.measurable.aemeasurable
        (by rw [neg.map_eq]; exact i2.aestronglyMeasurable : AEStronglyMeasurable (fun g => Y g^2) _)
      rw [neg.map_eq] at a
      exact a.symm
    have ineg : Integrable (fun g => Y (-g)^2) (std _) := (neg.integrable_comp i2.aestronglyMeasurable).2 i2
    have h := integral_mono (i2.add ineg) (j.const_mul 2) sum
    rw [integral_add' i2 ineg,eq,integral_const_mul,integral_add i iz2.1,
      integral_add (integrable_const _) (iz.1.const_mul _),integral_const_mul,iz.2,
      integral_const,probReal_univ,one_smul] at h
    change (∫ g, Y g^2 ∂std _) - C^2 ≤ 6*C*e+momC 2*e^2
    linarith only [h,iz2.2]

end SparseEdge.TraceLaw.Noisy
