module

public import SparseEdge.Bulk.EdgePositiveLog
public import SparseEdge.Further.Decomposition
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section


/-! # The circular edge profile from the finite projection kernel

Write the truncated exponential as a Poisson probability. With s = √m,
the event N < m is a fixed half-line for Re z + (m-N)/(2s).
The characteristic function proof keeps the full offset |s+z|². -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real ENNReal NNReal
noncomputable section
namespace SparseEdge.Further.Edge
open Bulk Bulk.EdgePositive

def rate (z : ℂ) (s : ℝ) : ℝ≥0 := ⟨‖z+s‖^2,sq_nonneg _⟩

def law (z : ℂ) (s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(((poissonMeasure (rate z s)).map (Nat.cast : ℕ → ℝ)).map
    ((-1/(2*s)) * ·)).map (· + (z.re+s/2)), by
      apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
      apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
      exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance⟩

private lemma expansion (u a b : ℂ) :
    Tendsto (fun s : ℝ => ((s:ℂ)^2+a*s+b)*(Complex.exp (u/s)-1) - s*u - a*u)
      atTop (𝓝 (u^2/2)) := by
  have v : Tendsto (fun s : ℝ => (s:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have w : Tendsto (fun s : ℝ => u/(s:ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using v.const_mul u
  have r := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.comp w
  simp only [Function.comp_def,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,
    pow_zero,pow_one,div_one,zero_add] at r
  have t := (((tendsto_const_nhds (x := (1:ℂ))).add (v.const_mul a)).add
    ((v.pow 2).const_mul b)).mul ((r.add_const (1/2:ℂ)).mul_const (u^2))
  have l := t.add (w.const_mul b)
  norm_num at l
  rw [show u^2/2 = 1/2*u^2 by ring]
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  by_cases hu : u = 0
  · simp [hu]
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  ring

lemma fourier (z : ℂ) (s t : ℝ) :
    let u := -(t:ℂ)*Complex.I/2
    charFun (law z s : Measure ℝ) t =
      Complex.exp (((s:ℂ)^2+2*z.re*s+↑(‖z‖^2))*(Complex.exp (u/s)-1) - s*u - 2*z.re*u) := by
  intro u
  simp only [law,ProbabilityMeasure.coe_mk,charFun_map_add_const,charFun_map_mul,
    charFun_map_cast_poissonMeasure,Real.inner_apply,← Complex.exp_add]
  have q : (rate z s : ℝ) = s^2+2*z.re*s+‖z‖^2 := by
    change ‖z + ↑s‖^2 = _
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im]; ring
  rw [q]
  push_cast
  unfold u
  rw [show -1 / (2*(s:ℂ))*t*Complex.I = -t*Complex.I/2/s by ring]
  congr 1
  ring

set_option maxHeartbeats 500000 in
lemma normal (z : ℂ) : Tendsto (fun m : ℕ => law z √m) atTop
    (𝓝 (⟨gaussianReal 0 (1/4),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  let u := -(t:ℂ)*Complex.I/2
  have e : u^2/2 = -(1/4:ℂ)*t^2/2 := by
    unfold u; rw [div_pow,mul_pow,Complex.I_sq]; ring
  have r := (expansion u (2*z.re) (‖z‖^2)).cexp.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [e] at r
  simp only [fourier,ProbabilityMeasure.coe_mk,charFun_gaussianReal]
  convert r using 2
  · simp [Function.comp_def,u]
  · norm_num; ring_nf

lemma tail (z : ℂ) (m : ℕ) (hm : 0 < m) :
    rho m (z+√m) = 1/π * (law z √m : Measure ℝ).real (Ioi z.re) := by
  have p : 0 < √(m:ℝ) := by positivity
  have e : ((fun x : ℝ => x + (z.re+√m/2)) ∘
      ((-1/(2*√m)) * ·) ∘ (Nat.cast : ℕ → ℝ)) ⁻¹' Ioi z.re = ↑(Finset.range m) := by
    ext k
    simp only [mem_preimage,Function.comp_apply,mem_Ioi,Finset.mem_coe,Finset.mem_range]
    rw [← Nat.cast_lt (α := ℝ)]
    field_simp
    constructor <;> intro hk <;> nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
  rw [rho_eq,Fin.sum_univ_eq_sum_range (fun j => density j (z+√m)),measureReal_def]
  simp only [law,ProbabilityMeasure.coe_mk]
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop)
    Measurable.of_discrete,Measure.map_apply Measurable.of_discrete measurableSet_Ioi,Function.comp_assoc,e,
    ← sum_measure_singleton,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← measureReal_def,poissonMeasure_real_singleton,density,weight_sq]
  change _ = 1/π * (Real.exp (-‖z+↑√m‖^2) * (‖z+↑√m‖^2)^k / k.factorial)
  ring

theorem profile (z : ℂ) :
    Tendsto (fun m : ℕ => rho m (z+√m)) atTop (𝓝 (edgeDensity 1 z).toReal) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (normal z) (E := Ioi z.re)
    (by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1/4) (by norm_num)
      rw [frontier_Ioi,ProbabilityMeasure.coe_mk]; exact measure_singleton _)
  simp only [ProbabilityMeasure.coe_mk] at h
  have l := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h).const_mul (1/π)
  have d : edgeDensity 1 z = ENNReal.ofReal (1/π)*gaussianReal 0 (1/4) (Ioi z.re) := by
    rw [gaussian_tail (by norm_num),← ENNReal.ofReal_mul (by positivity),edgeDensity]
    norm_num
    rw [mul_comm z.re]
    congr 1; ring_nf
  rw [d,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact l.congr' ((eventually_gt_atTop 0).mono fun m hm => (tail z m hm).symm)

end SparseEdge.Further.Edge
