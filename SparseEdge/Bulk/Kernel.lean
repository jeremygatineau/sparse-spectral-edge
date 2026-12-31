module

public import SparseEdge.Bulk.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section


/-! # Finite Gaussian monomial kernels and their plane limit -/

noncomputable section
open Filter Topology Matrix
open scoped Real ComplexConjugate ComplexOrder
namespace SparseEdge.Bulk

theorem truncKernel_tendsto (z w : ℂ) :
    Tendsto (fun m => truncKernel m z w) atTop (𝓝 (kernel z w)) := by
  unfold kernel truncKernel
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tendsto_const_nhds.mul (NormedSpace.expSeries_div_summable _).hasSum.tendsto_sum_nat

private theorem weight_cancel (z : ℂ) :
    weight z * weight z * Real.exp (‖z‖^2) = 1 / π := by
  unfold weight
  rw [div_mul_div_comm, ← sq (√π), Real.sq_sqrt Real.pi_pos.le, div_mul_eq_mul_div,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

theorem kernel_diag (z : ℂ) : kernel z z = ((1 / π : ℝ) : ℂ) := by
  unfold kernel
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, weight_cancel]

theorem truncKernel_diag_le (m : ℕ) (z : ℂ) : (truncKernel m z z).re ≤ 1 / π := by
  have eq : truncKernel m z z = ((weight z * weight z *
      ∑ j ∈ Finset.range m, (‖z‖ ^ 2)^j / j.factorial : ℝ) : ℂ) := by
    unfold truncKernel
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [eq, Complex.ofReal_re, ← weight_cancel z]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (sq_nonneg _) _)
    (mul_self_nonneg _)

variable {k m : ℕ}

def features (m : ℕ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin m) ℂ :=
  Matrix.of fun i j => (weight (z i) : ℂ) * (z i)^j.val / (√(j.val.factorial : ℝ) : ℂ)

theorem truncKernel_gram (m : ℕ) (z : Fin k → ℂ) :
    (Matrix.of fun i j => truncKernel m (z i) (z j)) = features m z * (features m z)ᴴ := by
  ext i j
  simp only [Matrix.of_apply, truncKernel, Matrix.mul_apply, Matrix.conjTranspose_apply,
    features, Complex.star_def, map_div₀, map_mul, map_pow, Complex.conj_ofReal]
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_mul_div_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast, mul_pow]
  ring

theorem truncCorr_zero (h : m < k) (z : Fin k → ℂ) : corr (truncKernel m) z = 0 := by
  unfold corr
  rw [truncKernel_gram]
  suffices (features m z * (features m z)ᴴ).det = 0 by rw [this, Complex.zero_re]
  by_contra hn
  have hr := (Matrix.rank_mul_le_left (features m z) (features m z)ᴴ).trans
    (features m z).rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin, Fintype.card_fin] at hr
  exact h.not_ge hr

/-- Apply the tangent-line bound for the exponential to the normalized eigenvalues.
This form of AM-GM works for the empty matrix as well. -/
theorem det_re_bounds {A : Matrix (Fin k) (Fin k) ℂ} (h : A.PosSemidef)
    {a : ℝ} (ha : 0 < a) (hd : ∀ i, (A i i).re ≤ a) :
    A.det.re ∈ Set.Icc 0 (a ^ k) := by
  let e := h.isHermitian.eigenvalues
  have he : ∀ i, 0 ≤ e i := h.eigenvalues_nonneg
  have ht : ∑ i, e i ≤ k * a := by
    have ht' := congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, diag_apply, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] at ht'
    change (∑ i, (A i i).re) = ∑ i, e i at ht'
    rw [← ht']
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  have d : A.det = ((∏ i, e i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact h.isHermitian.det_eq_prod_eigenvalues
  rw [d, Complex.ofReal_re]
  refine ⟨Finset.prod_nonneg fun i _ => he i, ?_⟩
  have hs : ∑ i, (e i / a - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_nonpos, div_le_iff₀ ha]
    simpa using ht
  calc
    _ ≤ ∏ i, (a * Real.exp (e i / a - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => he i) fun i _ => ?_
      rw [mul_comm, ← div_le_iff₀ ha]
      simpa using Real.add_one_le_exp (e i / a - 1)
    _ ≤ a ^ k := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hs)

theorem truncCorr_bounds (m : ℕ) (z : Fin k → ℂ) :
    corr (truncKernel m) z ∈ Set.Icc 0 ((1 / π) ^ k) := by
  apply det_re_bounds _ (by positivity) (fun i => truncKernel_diag_le m (z i))
  rw [truncKernel_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem truncCorr_tendsto (z : Fin k → ℂ) :
    Tendsto (fun m => corr (truncKernel m) z) atTop (𝓝 (corr kernel z)) := by
  have hc : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  exact (hc.tendsto (Matrix.of fun i j => kernel (z i) (z j))).comp
    (show Tendsto (fun m => Matrix.of fun i j => truncKernel m (z i) (z j)) atTop _ from
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => truncKernel_tendsto _ _)

theorem corr_bounds (z : Fin k → ℂ) : corr kernel z ∈ Set.Icc 0 ((1 / π) ^ k) :=
  isClosed_Icc.mem_of_tendsto (truncCorr_tendsto z) (.of_forall fun m => truncCorr_bounds m z)

end SparseEdge.Bulk
