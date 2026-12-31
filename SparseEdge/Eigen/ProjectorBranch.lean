module

public import SparseEdge.Eigen.Projector
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Differentiability along a continuous branch at a simple eigenvalue -/

open Matrix Filter Topology
noncomputable section
namespace SparseEdge.Eigen

set_option maxHeartbeats 800000 in
theorem velocity_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N]
    {Q W : Matrix N N ℂ} {f : ℂ → ℂ}
    (h : (pencilZeros Q 1).count (f 0) = 1) (hf : ContinuousAt f 0)
    (root : ∀ᶠ t in 𝓝 0, (pencil (Q + t • W) 1 (f t)).det = 0) :
    HasDerivAt f (velocity Q W (f 0)) 0 := by
  let M (t : ℂ) := pencil (Q + t • W) 1 (f t)
  let P := projector Q 1 (f 0)
  let A (t : ℂ) := (M 0).adjugate.trace⁻¹ • (M t).adjugate
  have a : A 0 = P := by simp [A,M,P,projector]
  have pp : P * P = P := projector_idem one_ne_zero h
  have pt : P.trace = 1 := projector_trace one_ne_zero h
  have hw := Multiset.count_pos.mp (show 0 < (pencilZeros Q 1).count (f 0) by omega)
  have pk : P * pencil Q 1 (f 0) = 0 := (projector_killed one_ne_zero hw).2
  have cm : ContinuousAt M 0 := by unfold M pencil; fun_prop
  have ca : ContinuousAt A 0 := (continuousAt_const (y := (M 0).adjugate.trace⁻¹)).smul
    ((continuous_id (X := Matrix N N ℂ)).matrix_adjugate.continuousAt.comp cm)
  let B (t : ℂ) := (P * W * A t).trace
  let D (t : ℂ) := (P * A t).trace
  have cb : ContinuousAt B 0 := (continuous_id (X := Matrix N N ℂ)).matrix_trace.continuousAt.comp
    ((continuousAt_const (y := P * W)).mul ca)
  have cd : ContinuousAt D 0 := (continuous_id (X := Matrix N N ℂ)).matrix_trace.continuousAt.comp
    ((continuousAt_const (y := P)).mul ca)
  have d : D 0 = 1 := by simp only [D,a,pp,pt]
  have dn : D 0 ≠ 0 := by simp [d]
  have lim := (cb.div cd dn).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rw [Pi.div_apply,d,div_one,show B 0 = velocity Q W (f 0) by
    unfold B; rw [a,trace_mul_comm,← Matrix.mul_assoc,pp]; rfl] at lim
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds root,
    nhdsWithin_le_nhds (cd.eventually_ne dn)] with t ht hr hd
  have z : M t * A t = 0 := by
    change (M t).det = 0 at hr
    unfold A; rw [Matrix.mul_smul,mul_adjugate,hr,zero_smul,smul_zero]
  have mt : M t = pencil Q 1 (f 0) + t • W - (f t - f 0) • (1 : Matrix N N ℂ) := by
    simp only [M,pencil,one_mul,sub_smul]
    abel
  have e : P * M t * A t = 0 := by rw [Matrix.mul_assoc,z,mul_zero]
  have pm : P * M t = t • (P * W) - (f t - f 0) • P := by
    rw [mt,Matrix.mul_sub,Matrix.mul_add,pk,zero_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
  rw [pm,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,sub_eq_zero] at e
  have k := congrArg Matrix.trace e
  rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at k
  rw [Pi.div_apply,slope_def_field,sub_zero,div_eq_div_iff hd (show t ≠ 0 from ht),mul_comm]
  exact k

end SparseEdge.Eigen
