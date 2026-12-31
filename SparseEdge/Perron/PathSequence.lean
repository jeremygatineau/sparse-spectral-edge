module

public import SparseEdge.Perron.PathCoupling
public import SparseEdge.Perron.PathLimit
public import SparseEdge.Perron.PathTransfer
public import SparseEdge.Perron.Outlier
public import SparseEdge.Walks.PathCouplRate

@[expose] public section


/-! # The path sequence on the retained graph, jointly with its sum -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.Perron.PathCoupling
open Walks Walks.PathCoupling MicroLaw MicroLaw.Drift MicroLaw.Closing PathTransfer SingularValues

variable {d : ℝ} {μ : ProbabilityMeasure WalkVector}

def vector (d : ℝ) (n : ℕ) (A : Sample n) : WalkVector :=
  (Z d (retained d n) A, fun j => coeff d (retained d n) j A)

lemma project_fst {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : ∀ n, Sample n → E) :
    distLaw (law d) (fun n A => f n A.1) = distLaw (Perron.graph d) f := by
  funext n
  refine Subtype.ext (Eq.trans (Measure.map_map (measurable_of_finite (f n)) measurable_fst).symm ?_)
  rw [law, fst_map]; rfl

lemma project_snd {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : ∀ n, Sample n → E) :
    distLaw (law d) (fun n A => f n A.2) = distLaw (tiltedLaw d time) f := by
  funext n
  refine Subtype.ext (Eq.trans (Measure.map_map (measurable_of_finite (f n)) measurable_snd).symm ?_)
  rw [law, snd_map]; rfl

theorem retained_limit (h : WalkLimit d id μ) :
    Tendsto (distLaw (tiltedLaw d time) (vector d)) atTop (𝓝 μ) := by
  have hd := h.degree
  rw [← project_snd]
  refine transfer (X := fun n A => walkVector d n A.1) ?_ ?_
  · rw [project_fst]; exact h.conv
  · exact (perron_paths hd).prodMk_nhds (tendsto_pi_nhds.2 fun j => coefficient (by linarith) j)

/-- The graph and the retained graph converge to the same
sequence law. The coupling errors are on the common uniforms, and the
outlier assertion uses algebraic multiplicity and a strict modulus bound. -/
theorem paths_outlier (hd : 1 < d) :
    ∃ μ : ProbabilityMeasure WalkVector, WalkLimit d id μ ∧
      Tendsto (distLaw (tiltedLaw d time) (vector d)) atTop (𝓝 μ) ∧
      iIndepFun WalkLimit.X (μ : Measure WalkVector) ∧
      (∀ j, (μ : Measure WalkVector).map (WalkLimit.X j) = WalkLimit.normal d j) ∧
      (∀ n, ∫ A, (vector d n A).1^2 ∂tiltedLaw d time n ≤ 1/(d-1)) ∧
      Tendsto (fun w : Pair => perron d w.2.1 - (vector d w.1 w.2.2).1) (coupled d) (𝓝 0) ∧
      Tendsto (fun w : Pair => score d (d/w.1) w.2.1 - √d*(vector d w.1 w.2.2).2 0) (coupled d) (𝓝 0) ∧
      (∀ k, 1 ≤ k → Tendsto (fun w : Pair => growth d k w.2.1 - WalkLimit.S k (vector d w.1 w.2.2))
        (coupled d) (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Perron.graph d n).real
        {A | (perronRoot A : ℂ) ∈ spectrum ℂ (cx (adjacency A)) ∧
          (cx (adjacency A)).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1 ∧
          ∀ l ∈ spectrum ℂ (cx (adjacency A)), l ≠ perronRoot A → ‖l‖ < (1+ε)*√d}) atTop (𝓝 1) := by
  obtain ⟨μ,h⟩ := WalkLimit.exists_full hd
  exact ⟨μ,h,retained_limit h,h.increments.1,h.increments.2,second_moment hd,perron_paths hd,
    edge_score (by linarith),fun _ hk => growth_ratio (by linarith) hk,fun _ he => perron_simple hd he⟩

end SparseEdge.Perron.PathCoupling
