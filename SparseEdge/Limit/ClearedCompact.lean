module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import SparseEdge.Eigen.Polarization
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section


open Filter Topology Metric Set
open scoped ComplexConjugate NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen

def kernelDisk (R : ℝ) := closedBall (0 : ℂ × ℂ) R

theorem kernel_compact {R B L : ℝ} (K : ℕ → ℂ → ℂ → ℂ)
    (hol : ∀ n, AnalyticKernel R (K n))
    (bd : ∀ n x, x ∈ kernelDisk R → ‖K n x.1 x.2‖ ≤ B)
    (lip : ∀ n x, x ∈ kernelDisk R → ∀ y ∈ kernelDisk R,
      dist (K n x.1 x.2) (K n y.1 y.2) ≤ L * dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℂ → ℂ, AnalyticKernel R F ∧
      TendstoUniformlyOn (fun n x => K (φ n) x.1 x.2) (fun x => F x.1 x.2) atTop (kernelDisk R) := by
  classical
  let X := ↥(kernelDisk R)
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ × ℂ) R)
  let f (n : ℕ) (x : X) := K n x.val.1 x.val.2
  have h (n) : LipschitzWith L.toNNReal (f n) := LipschitzWith.of_dist_le_mul fun x y =>
    (lip n x x.property y y.property).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)
  let g (n) : X →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨f n, (h n).continuous⟩
  have c : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:ℂ) B) _ ?_ ?_
    · rintro _ x ⟨n,rfl⟩
      exact mem_closedBall_zero_iff.mpr (bd n x x.property)
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ L.toNNReal
      rintro ⟨_,n,rfl⟩
      exact h n
  obtain ⟨G, -, φ, mono, lim⟩ := c.tendsto_subseq (fun n => subset_closure (mem_range_self (f := g) n))
  let F (x y : ℂ) := if h : (x,y) ∈ kernelDisk R then G ⟨(x,y),h⟩ else 0
  have conv : TendstoUniformlyOn (fun n x => K (φ n) x.1 x.2) (fun x => F x.1 x.2) atTop (kernelDisk R) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at lim
    intro s hs
    filter_upwards [lim s hs] with n hn x hx
    simp only [F, dite_eq_left hx]
    exact hn ⟨x,hx⟩
  refine ⟨φ,mono,F,?_,conv⟩
  intro p q
  let a (t : ℂ) := (p+t*q, conj p+t*conj q)
  let U := {t : ℂ | ‖p+t*q‖ < R ∧ ‖conj p+t*conj q‖ < R}
  have o : IsOpen U := (isOpen_lt (show Continuous (fun t : ℂ => ‖p+t*q‖) by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous (fun t : ℂ => ‖conj p+t*conj q‖) by fun_prop) continuous_const)
  have sub : U ⊆ a ⁻¹' kernelDisk R := fun t ht =>
    mem_closedBall_zero_iff.mpr (max_le ht.1.le ht.2.le)
  exact (((conv.comp a).mono sub).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (hol (φ n) p q).differentiableOn) o).analyticOnNhd o
end SparseEdge.Limit
