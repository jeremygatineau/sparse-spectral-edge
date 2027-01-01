module

public import SparseEdge.Bulk.EdgeListsPositive
public import SparseEdge.Bulk.EdgeMarksLaw
public import SparseEdge.Bulk.EdgeReference

@[expose] public section


/-! # Eigenvalues with their projector overlaps at the two centers

For each occurrence of a direction the test reads a sum over ordered pairs
of points, including diagonal pairs, of a continuous compactly supported
function of the two positions and their matrix entry. The same realization
is used in all occurrences, with either center. At a simple configuration
one can isolate an entry by localizing each position separately.

No theorem here has a literature hypothesis. Strict positivity uses the
conditional law of Bourgade and Dubach, proved in `Bulk/BourgadeDubach.lean`.
-/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMarks
open Limit Eigen Assembly MicroLaw MicroLaw.Closing WindowPencil Perron EdgeCompare EdgeIndependent
open scoped EdgePositive

variable {Γ I : Type*} [Fintype Γ] [Fintype I]

abbrev jointLaw (d : ℝ) (Γ : Type*) [Fintype Γ] (D : Disks) :=
  (gaussPair (1/(d-1)) (1/√d)).prod (copies Γ D)

/-- All diagonal marks in the chosen countable family are strictly positive,
by the conditional Ginibre law of Bourgade and Dubach. -/
theorem positive (D : Disks) :
    ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i, ∀ j, 0 < ((x i).2.2 j j).re :=
  EdgeLists.chosen_positive D.R D.pos D.clear

/-- **The marked edge limit.** Each test uses the points at the Perron
radius if its flag is true and at the unit circle otherwise. The normalized
overlaps are unchanged by that choice. The limit uses the product of the
Gaussian pair law and independent circular Ginibre list laws. -/
theorem marked_edge_limit [Nonempty Γ] [DecidableEq Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (nonreal : ∀ r, (v r).im ≠ 0)
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (D : Disks) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (out : ∀ i, tsupport (f i) ⊆ closedBall 0 (S i)) (own : I → Bool) :
    TendstoInDistribution
      (fun n A => ((perron d A,graphScore d n A),graphValues d z r f own n A)) atTop
      (output d r f S own) (graphLaw d) (jointLaw d Γ D) := by
  have sf (i) : HasCompactSupport (f i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (out i)
  have mo := measurable_output d r cf S own
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable, mo.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F₀ ⟨C,hC⟩ ⟨L,hL⟩
  let F : Score × (I → ℝ) →ᵇ ℝ := ⟨⟨F₀,hL.continuous⟩,C,hC⟩
  have size := even_sized hd
  have h := canonical_compare hd hv distinct z hz lim (fun i h => (nonreal i h).elim) size
    r cf sf own F hL (fun j => nonreal (r j))
  have t := converge hd nonreal r cf sf own F hL (sized_large hd size)
  rw [target_eq D d r cf sf S (fun i => spatial_of (out i)) own F hL] at t
  have a := h.add t
  rw [zero_add] at a
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map mo.aemeasurable hL.continuous.aestronglyMeasurable]
  refine a.congr fun n => ?_
  rw [integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable]
  exact sub_add_cancel _ _

end SparseEdge.Bulk.EdgeMarks
