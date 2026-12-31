module

public import SparseEdge.Pencil.Words
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # The noise and the resolvent of one pencil

The resolvent of Δ + Q is a smooth field of Q (`smooth_res`). `parts_dir` is integration by parts in one coordinate of
the noise for a complex field. -/

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped ContDiff Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The resolvent as a field -/

/-- The resolvent of a pencil is a smooth field. -/
lemma smooth_res {η : ℝ} (he : 0 < η) (Δ : Matrix n n ℂ) :
    Smooth (fun Q => res η (Δ+Q)) fun Q X => -(res η (Δ+Q)*herm X*res η (Δ+Q)) := by
  let S (Q : Matrix n n ℂ) : Big n := shift (herm (Δ+Q)) η
  have inv (Q) : res η (Δ+Q) = Ring.inverse (S Q) := nonsing_inv_eq_ringInverse _
  have unit (Q) : ∃ x : (Big n)ˣ, (x : Big n) = S Q ∧ ((x⁻¹ : (Big n)ˣ) : Big n) = res η (Δ+Q) := by
    obtain ⟨x, hx⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (shift_unit (herm_isHermitian (Δ+Q)) he)
    exact ⟨x, hx, by rw [res, G, ← hx, Matrix.coe_units_inv]⟩
  have line (Q X) (s : ℝ) : S (Q+s • X) = S Q+s • herm X := by
    simp only [S, shift, herm_add, herm_smul]; abel
  have cS : Continuous S := by
    have : Continuous (herm : Matrix n n ℂ → Big n) := (hermL (n := n)).continuous_of_finiteDimensional
    exact (this.comp (continuous_const.add continuous_id)).sub continuous_const
  have c : Continuous fun Q : Matrix n n ℂ => res η (Δ+Q) := by
    refine continuous_iff_continuousAt.2 fun Q => ?_
    obtain ⟨x, hx, -⟩ := unit Q
    simp only [inv]
    exact (hx ▸ NormedRing.inverse_continuousAt x : ContinuousAt Ring.inverse (S Q)).comp cS.continuousAt
  have N : Nice fun Q : Matrix n n ℂ => res η (Δ+Q) := ⟨c, _, fun Q => res_norm he _⟩
  refine ⟨N, fun X => ((N.mul (nice_const (herm X))).mul N).neg, fun Q X => ?_⟩
  obtain ⟨x, hx, hi⟩ := unit Q
  have g : HasDerivAt (fun s : ℝ => S (Q+s • X)) (herm X) 0 := by
    simp only [line]
    exact (((hasDerivAt_id (0:ℝ)).smul_const (herm X)).const_add (S Q)).congr_deriv (one_smul _ _)
  simp only [inv]
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) x).comp_hasDerivAt_of_eq (0:ℝ) g (by simp [hx])).congr_deriv ?_
  simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hi, ← inv]

/-! ### The noise -/

/-- Integration by parts in one direction of the noise. -/
lemma parts_real (N : Noise) (s : ℝ) {f : Matrix n n ℂ → ℝ} {df : Matrix n n ℂ → Matrix n n ℂ → ℝ} (h : Smooth f df)
    (p : n × n × Fin N.c) : Integrable (fun g => g p*f (s • N.mat g)) (std (n × n × Fin N.c)) ∧
      ∫ g, g p*f (s • N.mat g) ∂(std (n × n × Fin N.c))
        = s*∫ g, df (s • N.mat g) (unitDir N p) ∂(std (n × n × Fin N.c)) := by
  have cm : Continuous fun g : n × n × Fin N.c → ℝ => s • N.mat g := by
    simp only [mat_sum]; fun_prop
  have move (g : n × n × Fin N.c → ℝ) (x) :
      s • N.mat (update g p x) = s • N.mat g+(s*(x-g p)) • unitDir N p := by
    have term (q) : update g p x q • unitDir N q = g q • unitDir N q+if q = p then (x-g p) • unitDir N p else 0 := by
      by_cases e : q = p
      · subst e; simp [← add_smul]
      · simp [e]
    simp only [mat_sum, term, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    module
  obtain ⟨c1, A, hA⟩ := h.nice.comp cm
  obtain ⟨c2, B, hB⟩ := (nice_const s).mul ((h.slope (unitDir N p)).comp cm)
  have d (g : n × n × Fin N.c → ℝ) : HasDerivAt (fun x => f (s • N.mat (update g p x)))
      (s*df (s • N.mat g) (unitDir N p)) (g p) := by
    have a : HasDerivAt (fun x : ℝ => s*(x-g p)) s (g p) := by
      simpa using ((hasDerivAt_id (g p)).sub_const (g p)).const_mul s
    simp only [move]
    exact HasDerivAt.scomp_of_eq (g p) (h.deriv (s • N.mat g) (unitDir N p)) a (by simp)
  rw [← integral_const_mul]
  have hA' : ∀ g : n × n × Fin N.c → ℝ, |f (s • N.mat g)| ≤ A := hA
  have hB' : ∀ g : n × n × Fin N.c → ℝ, |s*df (s • N.mat g) (unitDir N p)| ≤ B := hB
  have c1' : Continuous fun g : n × n × Fin N.c → ℝ => f (s • N.mat g) := c1
  have c2' : Continuous fun g : n × n × Fin N.c → ℝ => s*df (s • N.mat g) (unitDir N p) := c2
  clear hA hB c1 c2 move cm
  exact std_parts p c1' c2' hA' hB' d

/-- Integration by parts in one direction of the noise, for complex fields. -/
lemma parts_dir (N : Noise) (s : ℝ) {φ : Matrix n n ℂ → ℂ} {dφ : Matrix n n ℂ → Matrix n n ℂ → ℂ} (h : Smooth φ dφ)
    (p : n × n × Fin N.c) : Integrable (fun g => (g p:ℂ)*φ (s • N.mat g)) (std (n × n × Fin N.c)) ∧
      ∫ g, (g p:ℂ)*φ (s • N.mat g) ∂(std (n × n × Fin N.c))
        = s*∫ g, dφ (s • N.mat g) (unitDir N p) ∂(std (n × n × Fin N.c)) := by
  have cm : Continuous fun g : n × n × Fin N.c → ℝ => s • N.mat g := by
    simp only [mat_sum]; fun_prop
  let μ := std (n × n × Fin N.c)
  let f (g : n × n × Fin N.c → ℝ) : ℂ := φ (s • N.mat g)
  let d (g : n × n × Fin N.c → ℝ) : ℂ := dφ (s • N.mat g) (unitDir N p)
  have i1 : Integrable (fun g => g p*(f g).re) μ := (parts_real N s (h.clm Complex.reCLM) p).1
  have e1 : ∫ g, g p*(f g).re ∂μ = s*∫ g, (d g).re ∂μ := (parts_real N s (h.clm Complex.reCLM) p).2
  have i2 : Integrable (fun g => g p*(f g).im) μ := (parts_real N s (h.clm Complex.imCLM) p).1
  have e2 : ∫ g, g p*(f g).im ∂μ = s*∫ g, (d g).im ∂μ := (parts_real N s (h.clm Complex.imCLM) p).2
  have id : Integrable d μ := by
    obtain ⟨c, C, hC⟩ := (h.slope (unitDir N p)).comp cm
    exact .of_bound c.aestronglyMeasurable C (.of_forall hC)
  have j1 : ∫ g, (d g).re ∂μ = (∫ g, d g ∂μ).re := Complex.reCLM.integral_comp_comm id
  have j2 : ∫ g, (d g).im ∂μ = (∫ g, d g ∂μ).im := Complex.imCLM.integral_comp_comm id
  have split : (fun g => (g p:ℂ)*f g) = fun g => ((g p*(f g).re : ℝ) : ℂ)+((g p*(f g).im : ℝ) : ℂ)*Complex.I := by
    ext g
    conv_lhs => rw [← Complex.re_add_im (f g)]
    push_cast; ring
  change Integrable (fun g => (g p:ℂ)*f g) μ ∧ ∫ g, (g p:ℂ)*f g ∂μ = s*∫ g, d g ∂μ
  rw [split]
  have k1 : Integrable (fun g => ((g p*(f g).re : ℝ) : ℂ)) μ := i1.ofReal
  have k2 : Integrable (fun g => ((g p*(f g).im : ℝ) : ℂ)*Complex.I) μ := i2.ofReal.mul_const _
  refine ⟨k1.add k2, (integral_add k1 k2).trans ?_⟩
  rw [integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, e1, e2, j1, j2]
  push_cast
  linear_combination (s:ℂ)*Complex.re_add_im (∫ g, d g ∂μ)

end SparseEdge.Pencil
