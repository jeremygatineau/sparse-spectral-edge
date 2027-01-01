module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import SparseEdge.Coarse.LocalLaw
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The regularized potential and its radial derivative

For `Q = A/√d - z` the potential `pot = (1/n) ∑ log (λᵢ + η²)` over the eigenvalues of `QᴴQ` is
`(1/n) log det (QᴴQ + η²)`, a smooth function of `z`. Jacobi's formula differentiates the determinant. In the
direction of `log ‖z‖²` the derivative is the paired trace of the coarse local law (`pot_deriv`). -/
noncomputable section
open Matrix Finset Real SparseEdge.SingularValues SparseEdge.Resolvent
open scoped NNReal ComplexConjugate
namespace SparseEdge.RegularizedPotential
variable {n : ℕ} {η : ℝ}

/-- `(2/n) log |det (A/√d - z)|` with regularizer `η`. -/
def pot (d : ℝ≥0) (η : ℝ) (ω : Sample n) (z : ℂ) : ℝ :=
  (∑ i, log (gramEigenvalues (shifted d z ω) i + η^2))/n

/-- Jacobi's formula along a curve of matrices. -/
theorem hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ}
    {x : ℝ} (h : ∀ i j, HasDerivAt (fun y => M y i j) (M' i j) x) (hu : IsUnit (M x).det) :
    HasDerivAt (fun y => (M y).det) ((M x).det*((M x)⁻¹*M').trace) x := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℂ) ℂ :=
    ⟨(detRowAlternating (R := ℂ)).toMultilinearMap.restrictScalars ℝ,Continuous.matrix_det continuous_id⟩
  have r (i : ι) : HasDerivAt (fun y => M y i) (M' i) x := hasDerivAt_pi.mpr (h i)
  have j := (HasFDerivAt.multilinear_comp D fun i => (r i).hasFDerivAt).hasDerivAt
  refine j.congr_deriv ?_
  have row (i : ι) : ((M x).updateRow i (M' i)).det = ∑ k, M' i k*(M x).adjugate k i := by
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
    simp [mulVec,dotProduct,mul_comm]
  have e : (M x).det*((M x)⁻¹*M').trace = ((M x).adjugate*M').trace := by
    rw [← smul_eq_mul,← trace_smul,← smul_mul_assoc,Matrix.inv_def,smul_smul,Ring.mul_inverse_cancel _ hu,one_smul]
  rw [e,trace_mul_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,← row]
  simp [_root_.sum_apply]
  rfl

/-- The potential is the logarithm of a positive determinant. -/
theorem pot_det (d : ℝ≥0) (he : 0 < η) (ω : Sample n) (z : ℂ) :
    let D := (Resolvent.gram η (shifted d z ω)).det
    D = D.re ∧ D.re ≠ 0 ∧ pot d η ω z = log D.re/n := by
  have g (i : Fin n) : gramEigenvalues (shifted d z ω) i + η^2 ≠ 0 := by
    have := gramEigenvalues_nonneg (shifted d z ω) i
    positivity
  intro D
  have e : D = ((∏ i, (gramEigenvalues (shifted d z ω) i+η^2) : ℝ) : ℂ) := gram_det η _
  rw [e,Complex.ofReal_re]
  exact ⟨rfl,prod_ne_zero_iff.mpr fun i _ => g i,by rw [log_prod fun i _ => g i,pot]⟩

/-- The regularized potential has no singularities. -/
theorem continuous_pot (d : ℝ≥0) (he : 0 < η) (ω : Sample n) : Continuous (pot d η ω) := by
  have c : Continuous fun z => shifted d z ω := continuous_matrix fun i j => by
    simp only [shifted,of_apply]; split_ifs <;> fun_prop
  simp_rw [funext fun z => (pot_det d he ω z).2.2]
  exact (Continuous.log (Complex.continuous_re.comp (Continuous.matrix_det
    ((c.matrix_conjTranspose.matrix_mul c).add continuous_const))) fun z => (pot_det d he ω z).2.1).div_const _

/-- **Radial derivative.** Along `ζ` with `ζ' = ζ/2` the potential has the paired trace as derivative. -/
theorem pot_deriv {d : ℝ≥0} (he : 0 < η) (ω : Sample n) {ζ : ℝ → ℂ} {x : ℝ}
    (h : HasDerivAt ζ (ζ x/2) x) : HasDerivAt (fun y => pot d η ω (ζ y)) (Green.pairedTrace d (ζ x) η ω) x := by
  obtain ⟨real,ne,-⟩ := pot_det d he ω (ζ x)
  set z := ζ x with hz
  let Q := shifted d z ω
  have q (i j) : HasDerivAt (fun y => shifted d (ζ y) ω i j) (-(if i = j then z/2 else 0)) x := by
    simp only [shifted,of_apply]
    refine HasDerivAt.const_sub _ ?_
    split_ifs
    exacts [h,hasDerivAt_const x _]
  have g (i j) : HasDerivAt (fun y => Resolvent.gram η (shifted d (ζ y) ω) i j)
      ((-(conj (z/2) • Q + (z/2) • Qᴴ)) i j) x := by
    refine ((HasDerivAt.fun_sum (u := univ) fun k _ => (q k i).star.mul (q k j)).add_const _).congr_deriv ?_
    simp [sum_add_distrib,apply_ite (conj),Q,← hz]
    ring
  have D := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_det g (by
    rw [isUnit_iff_ne_zero,real]; exact_mod_cast ne))).log ne
  simp_rw [fun y => (pot_det d he ω (ζ y)).2.2]
  refine (D.div_const (n:ℝ)).congr_deriv ?_
  let R := K η Q
  have hR : Rᴴ = R := K_star η Q
  have c : (R*Qᴴ).trace = conj (R*Q).trace := by
    rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,hR,trace_mul_comm]
  have p : Green.pairedTrace d z η ω = -(conj z*(R*Q).trace).re/n := by
    rw [Green.pairedTrace,Green.observe,sum_neg_distrib,← Complex.re_sum,← mul_sum,trace_mul_comm,res_blocks he]
    rfl
  rw [p]
  congr 1
  change (_*(R*_).trace : ℂ).re/(Resolvent.gram η Q).det.re = _
  rw [real,Complex.re_ofReal_mul,Complex.ofReal_re,mul_div_cancel_left₀ _ ne]
  simp only [mul_neg,mul_add,Matrix.mul_smul,trace_neg,trace_add,trace_smul,c,smul_eq_mul,
    map_div₀,Complex.conj_ofNat]
  simp
  ring

end SparseEdge.RegularizedPotential
