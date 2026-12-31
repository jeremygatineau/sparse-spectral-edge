module

public import SparseEdge.Bulk.EdgeMarks

@[expose] public section


/-! # Independent circular marks over a convergent base vector -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare EdgeCanonical EdgeIndependent EdgeMarks
open scoped EdgePositive

abbrev Base (J : Type*) := Score × (J → ℝ)
abbrev Data (J I : Type*) := Base J × (I → ℝ)
variable {Γ I J : Type*} [Fintype Γ] [Fintype I] [Fintype J]
  (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (center : I → Bool)
  (F : Data J I →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)

def freeze (F : Data J I →ᵇ ℝ) (w : J → ℝ) : Score × (I → ℝ) →ᵇ ℝ :=
  F.compContinuous ⟨fun x => ((x.1,w),x.2),by fun_prop⟩

include hF in
lemma freeze_lip (w : J → ℝ) : LipschitzWith L (freeze F w) := by
  refine LipschitzWith.of_dist_le_mul fun x y => hF.dist_le_mul_of_le ?_
  simp [Prod.dist_eq,dist_nonneg]

def avg (d : ℝ) (r : I → Γ) (f : I → TestFn) (center : I → Bool)
    (F : Data J I →ᵇ ℝ) (m : ℕ) (x : Base J) := mean d r f center (freeze F x.2) m x.1

omit [Fintype I] [Fintype J] in
lemma avg_bound (f : I → TestFn) (m : ℕ) (x : Base J) : |avg d r f center F m x| ≤ ‖F‖ :=
  (norm_integral_le_of_norm_le_const (.of_forall fun _ => F.norm_coe_le_norm _)).trans (by simp)

include cf
lemma measurable_avg (m : ℕ) : Measurable (avg d r f center F m) :=
  (F.continuous.measurable.comp (measurable_fst.prodMk ((measurable_values d r center m cf).comp
    (measurable_fst.fst.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable

include hF in
lemma vary (m : ℕ) (y : Score) (w z : J → ℝ) {ε : ℝ} (he : 0 < ε) (hc : L*dist w z ≤ ε/2) :
    |mean d r f center (freeze F w) m y - mean d r f center (freeze F z) m y| ≤ ε/2 := by
  let V := values d r f center m y
  have mv : Measurable V := (measurable_values d r center m cf).comp (f := fun g : Γ → Index m → ℝ => (y,g)) (by fun_prop)
  unfold EdgeIndependent.mean
  have b := mean_close (P := noise Γ m) (s := ∅) (X := fun g => F ((y,w),V g))
    (Y := fun g => F ((y,z),V g))
    (F.continuous.measurable.comp (measurable_const.prodMk mv)) (F.continuous.measurable.comp (measurable_const.prodMk mv))
    (B := ‖F‖) (δ := ε/2) (half_pos he).le (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _) fun g _ => by
      rw [← Real.dist_eq]
      exact (hF.dist_le_mul_of_le (show dist ((y,w),V g) ((y,z),V g) ≤ dist (y,w).2 z by
        simp [Prod.dist_eq,dist_nonneg])).trans hc
  rw [measureReal_empty,mul_zero,add_zero] at b
  exact b

include sf hF

set_option maxHeartbeats 350000 in
lemma approx_avg (x : Base J) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, |avg d r f center F p.1 p.2-a| ≤ ε := by
  obtain ⟨D,t⟩ := approximate d r cf sf center _ (freeze_lip F hF x.2) x.1 (half_pos he)
  have h : Tendsto (fun p : ℕ × Base J => (p.1,p.2.1)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 x.1) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
  have c : Tendsto (fun p : ℕ × Base J => L*dist p.2.2 x.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa using (((continuous_snd.tendsto x).comp
      (show Tendsto (Prod.snd : ℕ × Base J → Base J) (atTop ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)).dist
      (tendsto_const_nhds (x := x.2))).const_mul (L:ℝ)
  refine ⟨reference r (freeze F x.2) x.1 D,?_⟩
  filter_upwards [h.eventually t,c.eventually_le_const (half_pos he)] with p hp hc
  have b := vary d r cf center F hF p.1 p.2.1 p.2.2 x.2 he hc
  unfold avg
  exact (abs_sub_le _ _ _).trans ((add_le_add b hp).trans (add_halves ε).le)

lemma avg_equi (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y ∈ closedBall (0:Base J) R, ∀ y' ∈ closedBall (0:Base J) R,
      dist y y' ≤ δ → |avg d r f center F m y - avg d r f center F m y'| ≤ ε := by
  choose A t using fun y => approx_avg d r cf sf center F hF y (half_pos he)
  choose s hs u hu h using fun y => mem_prod_iff.1 (t y)
  have hc := isCompact_closedBall (0:Base J) R
  obtain ⟨a,_,cov⟩ := hc.elim_nhds_subcover (fun y => interior (u y))
    (fun y _ => interior_mem_nhds.mpr (hu y))
  obtain ⟨δ,hδ,ball⟩ := lebesgue_number_lemma_of_metric (c := fun y : a => interior (u y)) hc
    (fun _ => isOpen_interior) (by simpa only [iUnion_subtype] using cov)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [(eventually_all_finset a).2 fun y _ => show ∀ᶠ m in atTop, m ∈ s y from hs y]
    with m hm y hy w _ hw
  obtain ⟨z,hz⟩ := ball y hy
  have b (x) (hx : dist x y < δ) : |avg d r f center F m x - A z| ≤ ε/2 :=
    h z (show (m,x) ∈ s z ×ˢ u z from ⟨hm z z.property,interior_subset (hz hx)⟩)
  have b1 := b y (by simpa)
  have b2 := b w (by rw [dist_comm]; linarith)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp b1).1,(abs_le.mp b1).2,(abs_le.mp b2).1,(abs_le.mp b2).2]

end SparseEdge.Bulk.EdgeMixed
