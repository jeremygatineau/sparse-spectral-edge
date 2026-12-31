module

public import SparseEdge.Assembly.Points
public import SparseEdge.Perron.Statement

@[expose] public section


/-! # The points measured from the radius of the graph itself

Let ρ be the Perron root of the graph and P_n = √n(ρ/d-1). `ownPoints` are the points √(n/c) v̄ (λ_j(A/√d) -
√(ρ/d) v), measured from the radius √(ρ/d) of this graph instead of 1. They are the points of `graphPoints`
moved by -t_n, where t_n = √(n/c)(√(ρ/d)-1) differs from P_n/(2√c) by at most P_n²/(2√n) (`ownShift_close`). -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Own
open MicroLaw MicroLaw.Closing Walks Assembly Eigen Perron

/-- **The points of the graph at the direction v, measured from its own radius**: √(n/c) v̄ (λ_j(A/√d) -
√(ρ/d) v), where ρ is the Perron root of the adjacency matrix A and c = d/(d-1). -/
def ownPoints (d : ℝ) (v : ℂ) {n : ℕ} (A : Sample n) : Multiset ℂ :=
  (eigenvalues (normalized d A)).map fun x => (√(n/(d/(d-1))) : ℝ)*conj v*(x-(√(perronRoot A/d) : ℝ)*v)

/-- The distance of the two origins in the scale of the points. -/
def ownShift (d : ℝ) {n : ℕ} (A : Sample n) : ℝ := √(n/(d/(d-1)))*(√(perronRoot A/d)-1)

lemma statistic_own (d : ℝ) {v : ℂ} (hv : ‖v‖ = 1) {n : ℕ} (A : Sample n) (f : ℂ → ℝ) :
    statistic f (ownPoints d v A) = statistic (fun x => f (x-ownShift d A)) (graphPoints d v A) := by
  have one : conj v*v = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  simp only [statistic, ownPoints, graphPoints, Multiset.map_map, Function.comp_def]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => congrArg f ?_)
  rw [ownShift]; push_cast
  linear_combination (√(n/(d/(d-1))) : ℂ)*(1-(√(perronRoot A/d) : ℂ))*one

/-- The two origins differ by P_n/(2√c), up to an error of order 1/√n. -/
lemma ownShift_close {d : ℝ} (hd : 1 < d) {n : ℕ} (hn : 0 < n) (A : Sample n) :
    |ownShift d A-perron d A/(2*√(d/(d-1)))| ≤ perron d A^2/(2*√n) := by
  have s1 : 1 ≤ √(d/(d-1)) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  have q0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have r0 : 0 ≤ perronRoot A/d := div_nonneg ENNReal.toReal_nonneg (by linarith)
  have u0 := Real.sqrt_nonneg (perronRoot A/d)
  have u2 := Real.sq_sqrt r0
  rw [ownShift, perron, Real.sqrt_div n.cast_nonneg, ← u2]
  generalize √(perronRoot A/d) = u at u0
  generalize √(d/(d-1)) = s at s1
  generalize √(n:ℝ) = q at q0
  have e : q/s*(u-1)-q*(u^2-1)/(2*s) = -(q*(u-1)^2/(2*s)) := by field_simp; ring
  rw [Real.sqrt_sq u0, e, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have w : 1 ≤ (u+1)^2 := by nlinarith
  have w' : 1 ≤ (u+1)^2*s := one_le_mul_of_one_le_of_one_le w s1
  calc q*(u-1)^2*(2*q) = (2*(q*(u-1))^2)*1 := by ring
    _ ≤ (2*(q*(u-1))^2)*((u+1)^2*s) := by gcongr
    _ = (q*(u^2-1))^2*(2*s) := by ring

end SparseEdge.Own
