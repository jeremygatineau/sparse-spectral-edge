module

public import SparseEdge.Bulk.EdgeIndependentApprox

@[expose] public section


/-! # The reference mean and uniformity in the two Gaussian coordinates -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeIndependent
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil EdgeCanonical

variable {Γ I : Type*} [Fintype Γ] [Fintype I]
  (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (center : I → Bool) (F : Score × (I → ℝ) →ᵇ ℝ)
  {L : ℝ≥0} (hF : LipschitzWith L F)

/-- At fixed scores the conditional mean uses independent circular pencils, one per direction. -/
def limitMean (d : ℝ) (r : I → Γ) (f : I → TestFn) (center : I → Bool)
    (F : Score × (I → ℝ) →ᵇ ℝ) (y : Score) : ℝ :=
  limUnder atTop (fun m => mean d r f center F m y)

include cf sf hF

theorem fixed (y : Score) :
    Tendsto (fun m => mean d r f center F m y) atTop (𝓝 (limitMean d r f center F y)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε he => ?_)
  obtain ⟨D,t⟩ := approximate d r cf sf center F hF y (show 0 < ε/3 by positivity)
  obtain ⟨s,hs,u,hu,h⟩ := mem_prod_iff.1 t
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  refine ⟨N,fun m hm n hn => ?_⟩
  have b (k) (hk : k ≥ N) : |mean d r f center F k y - reference r F y D| ≤ ε/3 :=
    h (show (k,y) ∈ s ×ˢ u from ⟨hN k hk,mem_of_mem_nhds hu⟩)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_le.mp (b m hm)).1,(abs_le.mp (b m hm)).2,
    (abs_le.mp (b n hn)).1,(abs_le.mp (b n hn)).2]

lemma equi (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y ∈ closedBall (0:Score) R, ∀ y' ∈ closedBall (0:Score) R,
      dist y y' ≤ δ → |mean d r f center F m y - mean d r f center F m y'| ≤ ε := by
  choose D t using fun y => approximate d r cf sf center F hF y (half_pos he)
  choose s hs u hu h using fun y => mem_prod_iff.1 (t y)
  have hc := isCompact_closedBall (0:Score) R
  obtain ⟨a,_,cov⟩ := hc.elim_nhds_subcover (fun y => interior (u y))
    (fun y _ => interior_mem_nhds.mpr (hu y))
  obtain ⟨δ,hδ,ball⟩ := lebesgue_number_lemma_of_metric (c := fun y : a => interior (u y)) hc
    (fun _ => isOpen_interior) (by simpa only [iUnion_subtype] using cov)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [(eventually_all_finset a).2 fun y _ => show ∀ᶠ m in atTop, m ∈ s y from hs y]
    with m hm y hy w _ hw
  obtain ⟨z,hz⟩ := ball y hy
  have b (x) (hx : dist x y < δ) : |mean d r f center F m x - reference r F z (D z)| ≤ ε/2 :=
    h z (show (m,x) ∈ s z ×ˢ u z from ⟨hm z z.property,interior_subset (hz hx)⟩)
  have b1 := b y (by simpa)
  have b2 := b w (by rw [dist_comm]; linarith)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp b1).1,(abs_le.mp b1).2,(abs_le.mp b2).1,(abs_le.mp b2).2]

end SparseEdge.Bulk.EdgeIndependent
