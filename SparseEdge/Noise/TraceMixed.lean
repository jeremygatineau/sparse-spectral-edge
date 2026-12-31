module

public import SparseEdge.Noise.TraceLinear

@[expose] public section


/-! # Conditional Ward bounds for the mixed Schur terms -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

def J (y : ListDraw n S.F) : Matrix (Copy n) Unit ℂ :=
  of fun i _ => Sum.elim (fun j => conj (S.col y j)) (fun _ => 0) i

def linE (M : Draw n S.F) (y : ListDraw n S.F) (w : ℝ) (j : Fin n) :=
  -(res w (S.mat M)*S.J y) (.inr j) ()
def linV (M : Draw n S.F) (y : ListDraw n S.F) (w : ℝ) (j : Fin n) :=
  (-(w:ℂ)*Complex.I)*(res w (S.mat M)*res w (S.mat M)*S.J y) (.inr j) ()

lemma J_value (M : Draw n S.F) (y : ListDraw n S.F) {w : ℝ} (hw : 0 < w) :
    schurInput (herm (S.mat M)) w (S.J y) () = input w (S.mat M)ᴴ (S.col y) := by
  rw [input_star _ _ hw,schurInput,Matrix.mul_assoc,Matrix.mul_apply]
  simp [J,res,Matrix.mul_apply,Fintype.sum_sum_type,Finset.mul_sum]

lemma sandwich (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists)
    (D : Matrix (Copy n) (Copy n) ℂ) :
    let U := Green.incident k (S.full (assemble S.F k (M,y)))
    (Uᴴ*D*U) 0 1 = ∑ i, S.row y.2.2 i*(D*S.J y.1) (.inr i) () := by
  intro U
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp [U,Matrix.mul_apply,Fintype.sum_sum_type,J,(S.columns k M y _).1,
    (S.columns k M y _).2.2.1,(S.columns k M y _).2.1,(S.columns k M y _).2.2.2]

lemma mixed_assembled (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) (w : ℝ) :
    let x := assemble S.F k (M,y)
    S.err k x w = S.linear 1 (S.linE M y.1 w) y.2 ∧
    dotE k (S.full x) w = S.linear 0 (S.linV M y.1 w) y.2 := by
  have loop_eq : S.full (assemble S.F k (M,y)) k k = S.loop y.2.1-S.z := by
    simp [full,Q,Matrix.add_apply,core,loop,centerBit,perturb_apply,rowDraw,assemble,stitch,t,p]
    ring
  dsimp only
  constructor
  · rw [err,schurShift,assembled_minor,sandwich,loop_eq]
    simp only [linear,linE,mul_one,mul_neg,sum_neg_distrib]
    ring
  · rw [dotE,assembled_minor]
    simp only [insertion,Matrix.add_apply,Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      zero_add,sandwich,linear,linV,mul_zero,Finset.mul_sum,res]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def mixed (M : Draw n S.F) (y : ListDraw n S.F) (w : ℝ) (x : S.Fresh) :=
  ‖S.linear 1 (S.linE M y w) x‖^2 + ‖S.linear 0 (S.linV M y w) x‖^2

lemma mixed_mean (M : Draw n S.F) (y : ListDraw n S.F) {w : ℝ} (hw : 0 < w) :
    Integrable (S.mixed M y w) S.ν ∧
    ∫ x, S.mixed M y w x ∂S.ν ≤ 4*(1/(size n*w))*input w (S.mat M)ᴴ (S.col y) := by
  obtain ⟨ie,ee⟩ := S.linear_second 1 (S.linE M y w)
  obtain ⟨iv,ev⟩ := S.linear_second 0 (S.linV M y w)
  refine ⟨ie.add iv,?_⟩
  unfold mixed
  rw [integral_add ie iv,ee,ev]
  simp only [norm_one,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,linE,norm_neg,linV,res]
  have np := size_pos n
  have l := S.L1
  have a := S.variance.1.2
  have t : S.t^2 ≤ 1/size n := by
    unfold t
    rw [mul_pow,sq_sqrt S.admissible.1]
    exact (mul_le_mul_of_nonneg_left S.admissible.2 (by positivity)).trans (by scale [one_le_size n])
  have v : bitVar d S.p+S.t^2 ≤ 2/size n := by
    have b : bitVar d S.p ≤ 1/size n := (le_div_iff₀' np).mpr a
    exact (add_le_add b t).trans_eq (by ring)
  have v0 := add_nonneg (bitVar_nonneg d S.p) (sq_nonneg S.t)
  obtain ⟨a,b⟩ := ward_subset (herm_isHermitian (S.mat M)) hw (S.J y) () (a := Sum.inr) Sum.inr_injective
  rw [S.J_value M y hw] at a b
  rw [mul_comm,← le_div_iff₀ hw,sub_div,div_self hw.ne'] at a b
  have e := mul_le_mul_of_nonneg_left (add_le_add a b) v0
  have b0 := input_nonneg (S.mat M)ᴴ hw (S.col y)
  refine (by linarith : _ ≤ (bitVar d S.p+S.t^2)*(2*(input w (S.mat M)ᴴ (S.col y)/w))).trans ?_
  calc _ ≤ 2/size n*(2*(input w (S.mat M)ᴴ (S.col y)/w)) := by gcongr
    _ = _ := by field_simp; ring

end SparseEdge.TraceLaw.Noisy.Trial
