module

public import SparseEdge.Limit.Process
public import SparseEdge.Own.Main

@[expose] public section


/-! # The eigenvalues at the edge, without a hypothesis

Let A have independent Bernoulli(d/n) entries, d > 1, and fix finitely many directions v_r on the unit circle, no two
equal or complex conjugate. The Ginibre edge processes E_r are the limits in law of the points √m (λ_j(G/√m) - 1) of
standard Gaussian matrices, real for v_r = ±1 and circular otherwise. They exist by `edge_limit`, so the limit theorems hold
without a hypothesis:

* `joint_points_limit`: the points at the directions v_r, the Perron root and the number of edges, all jointly,
* `perron_points_limit` and `edge_points_limit`: the same with one of the two numbers,
* `own_joint_limit`: the points measured from the own radius of each graph, the Perron root and the number of edges,
* `own_points_limit`: the same without the number of edges.

`ω r` is a configuration with the law `edgeLaw`, independent for different r, and `points (ω r)` is its counting
measure, which is integer valued and locally finite. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Perron Own

/-- The noise of a direction is real or circular. -/
lemma symmetry_cases (v : ℂ) : symmetry v = complexNoise ∨ symmetry v = realNoise := by
  unfold symmetry; split_ifs
  exacts [.inr rfl, .inl rfl]

variable {Γ : Type*} [Fintype Γ]

/-- The law of independent Ginibre edge processes, one for each direction. -/
abbrev edgeProduct (v : Γ → ℂ) : Measure (Γ → Configuration) :=
  Measure.pi fun r => (edgeLaw (symmetry (v r)) : Measure Configuration)

variable [DecidableEq Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
include hd hv distinct

section
variable
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i))
include hz lim real tf

/-- The two centers, jointly with both graph statistics, in moving directions.
Each test chooses the graph's own center (true) or the unit circle (false).
A direction can occur repeatedly in either role. The same configuration is used in every occurrence. -/
theorem moving_centers_limit (center : Fin k → Bool) :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (centerPoints d (z n (r i)) (center i) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) =>
        (x.1, fun i => ∫ y, f i (y+(if center i then 0 else x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  centers_universality hd hv distinct z hz lim real (fun _ => measurable_points) (fun _ => points_finite)
    (fun r => edge_limit (symmetry_cases (v r))) center r f tf

/-- **The points of the graph, the Perron root and the number of edges.** The number P_n = √n(ρ(A)/d-1), the centered and
normalized number of edges H_n and the points √(n/c) v̄_r (λ_j(A/√d) - v_r) of the graph converge jointly in law to P, H
and to the points of independent Ginibre edge processes, all moved by P/(2√c). Here x = ((P, H), ω), and (P, H) is a
centered Gaussian pair with variances 1/(d-1) and 1 and covariance 1/√d, independent of the processes. -/
theorem moving_joint_limit :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (graphPoints d (z n (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) =>
        (x.1, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  moving_centers_limit hd hv distinct z hz lim real r f tf (fun _ => false)

/-- **The points of the graph measured from its own radius, the Perron root and the number of edges.** The numbers P_n and
H_n and the points √(n/c) v̄_r (λ_j(A/√d) - √(ρ(A)/d) v_r) converge jointly in law to P, H and to the points of independent
Ginibre edge processes, which are independent of the pair (P, H) and not moved. -/
theorem moving_own_joint_limit :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (ownPoints d (z n (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) => (x.1, fun i => ∫ y, f i y ∂points (x.2 (r i)))) (graphLaw d)
      ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  by simpa only [centerPoints, ↓reduceIte, Complex.ofReal_zero, add_zero] using
    moving_centers_limit hd hv distinct z hz lim real r f tf (fun _ => true)

end

variable {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i))
include tf

/-- **The points of the graph, the Perron root and the number of edges.** The number P_n = √n(ρ(A)/d-1), the centered and
normalized number of edges H_n and the points √(n/c) v̄_r (λ_j(A/√d) - v_r) of the graph converge jointly in law to P, H
and to the points of independent Ginibre edge processes, all moved by P/(2√c). Here x = ((P, H), ω), and (P, H) is a
centered Gaussian pair with variances 1/(d-1) and 1 and covariance 1/√d, independent of the processes. -/
theorem joint_points_limit :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (graphPoints d (v (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) =>
        (x.1, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  moving_joint_limit hd hv distinct (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds)
    (fun _ h _ => h) r f tf

/-- **The points of the graph measured from its own radius, the Perron root and the number of edges.** The numbers P_n and
H_n and the points √(n/c) v̄_r (λ_j(A/√d) - √(ρ(A)/d) v_r) converge jointly in law to P, H and to the points of independent
Ginibre edge processes, which are independent of the pair (P, H) and not moved. -/
theorem own_joint_limit :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (ownPoints d (v (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) => (x.1, fun i => ∫ y, f i y ∂points (x.2 (r i)))) (graphLaw d)
      ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  moving_own_joint_limit hd hv distinct (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds)
    (fun _ h _ => h) r f tf

omit [DecidableEq Γ] hv distinct tf in
/-- The law of (P, ω) is that of ((P, H), ω) without H. -/
lemma forget_edges : ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)).map (fun x => (x.1.1, x.2)) =
    (gaussianReal 0 (1/((d:ℝ)-1)).toNNReal).prod (edgeProduct v) := by
  rw [← gaussPair_fst hd]
  exact (Measure.map_prod_map _ _ measurable_fst measurable_id).symm.trans (by rw [Measure.map_id])

/-- **The points of the graph with the number of edges.** The centered and normalized number of edges H_n and the points of
the graph converge jointly in law to H and to the points of independent Ginibre edge processes, all moved by P/(2√c). Here
x = ((P, H), ω), and (P, H) is independent of the processes. -/
theorem edge_points_limit :
    TendstoInDistribution (fun n A => (graphScore d n A, fun i => statistic (f i) (graphPoints d (v (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) =>
        (x.1.2, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) :=
  (joint_points_limit hd hv distinct r f tf).continuous_comp
    (g := fun y : (ℝ × ℝ) × (Fin k → ℝ) => (y.1.2, y.2)) (by fun_prop)

/-- **Eigenvalues at fixed points.** The number P_n = √n(ρ(A)/d-1) and the points √(n/c) v̄_r (λ_j(A/√d) - v_r) of the graph converge
jointly in law to P and to the points of independent Ginibre edge processes, all moved by P/(2√c). Here x = (P, ω), and
P ~ N(0,1/(d-1)) is independent of the processes. -/
theorem perron_points_limit :
    TendstoInDistribution (fun _ A => (perron d A, fun i => statistic (f i) (graphPoints d (v (r i)) A))) atTop
      (fun x : ℝ × (Γ → Configuration) =>
        (x.1, fun i => ∫ y, f i (y+(x.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussianReal 0 (1/((d:ℝ)-1)).toNNReal).prod (edgeProduct v)) :=
  limit_of_map (by fun_prop) (forget_edges hd) (measurable_fst.prodMk
    ((measurable_sums (fun _ => measurable_points) (fun _ => points_finite) r f tf).comp
      (f := fun x : ℝ × (Γ → Configuration) => (x.1/(2*√((d:ℝ)/(d-1))), x.2)) (by fun_prop)))
    ((joint_points_limit hd hv distinct r f tf).continuous_comp
      (g := fun y : (ℝ × ℝ) × (Fin k → ℝ) => (y.1.1, y.2)) (by fun_prop))

/-- **Eigenvalues at the graph's own radius.** The number P_n = √n(ρ(A)/d-1) and the points √(n/c) v̄_r (λ_j(A/√d) - √(ρ(A)/d) v_r), measured
from the own radius of the graph, converge jointly in law to P and to the points of independent Ginibre edge processes,
which are independent of P and not moved. -/
theorem own_points_limit :
    TendstoInDistribution (fun _ A => (perron d A, fun i => statistic (f i) (ownPoints d (v (r i)) A))) atTop
      (fun x : ℝ × (Γ → Configuration) => (x.1, fun i => ∫ y, f i y ∂points (x.2 (r i)))) (graphLaw d)
      ((gaussianReal 0 (1/((d:ℝ)-1)).toNNReal).prod (edgeProduct v)) :=
  limit_of_map (by fun_prop) (forget_edges hd) (measurable_fst.prodMk (by
      simpa [Function.comp_def] using (measurable_sums (fun _ => measurable_points) (fun _ => points_finite) r f tf).comp
        (f := fun x : ℝ × (Γ → Configuration) => ((0:ℝ), x.2)) (by fun_prop)))
    ((own_joint_limit hd hv distinct r f tf).continuous_comp
      (g := fun y : (ℝ × ℝ) × (Fin k → ℝ) => (y.1.1, y.2)) (by fun_prop))

end SparseEdge.Limit
