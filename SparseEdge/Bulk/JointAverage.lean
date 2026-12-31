module

public import SparseEdge.Bulk.JointMotion
public import SparseEdge.Bulk.JointFixed
public import SparseEdge.Limit.Families

@[expose] public section


/-! # Averaging over the two scores after fixing the common translation -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

private lemma continuous_sum {g : ℝ → ℂ → ℝ} (h : ∀ w, Continuous fun t => g t w) (Z : Multiset ℂ) :
    Continuous fun t => statistic (g t) Z := by
  induction Z using Multiset.induction_on with
  | empty => simp [statistic]; exact continuous_const
  | cons x Z ih =>
    simp only [statistic,Multiset.map_cons,Multiset.sum_cons] at *
    exact (h x).add ih

lemma continuous_observe (d : ℝ) (A : WindowPencil) (q : View) :
    Continuous (fun p => q.observe d p A) := by
  cases q with
  | trace => exact continuous_const
  | zero f tf own =>
    exact continuous_sum (g := fun p w => f (w+shift d own p)) (fun _ => tf.smooth.continuous.comp (continuous_const.add (View.ct d own))) _
  | mark f cf _ _ own =>
    simp only [View.observe,pairs]
    refine continuous_sum (fun x => continuous_sum (fun y => cf.comp ?_) _) _
    exact (continuous_const.add (View.ct d own)).prodMk
      ((continuous_const.add (View.ct d own)).prodMk continuous_const)

variable {Γ I : Type*} [Fintype Γ] [Fintype I] (v : Γ → ℂ) (d : ℝ) (a : I → Γ) (q : I → View)
    (F : Score × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (lip : LipschitzWith L F)

def avg (m : ℕ) (y : Score) := ∫ g, F (frozen v d a q m y g) ∂mixedLaw v m

omit [Fintype I] in
lemma avg_bound (m y) : |avg v d a q F m y| ≤ ‖F‖ :=
  by unfold avg; exact (norm_integral_le_of_norm_le_const (.of_forall fun _ => F.norm_coe_le_norm _)).trans (by simp)

lemma avg_meas (m : ℕ) : Measurable (avg v d a q F m) := by
  have c (g : Noises v m) : Continuous (fun y => frozen v d a q m y g) :=
    continuous_id.prodMk (continuous_pi fun i => (continuous_observe d _ (q i)).comp continuous_fst)
  have h := measurable_uncurry_of_continuous_of_measurable (u := frozen v d a q m)
    c (frozen_meas d q v a m)
  exact (F.continuous.measurable.comp h).stronglyMeasurable.integral_prod_right'.measurable

include lip in
lemma avg_close {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {y : ℕ → Score} {x : Score}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => avg v d a q F (s n) (y n) - avg v d a q F (s n) x) atTop (𝓝 0) := by
  let P := fun n => mixedLaw v (s n)
  let U := fun n => frozen v d a q (s n) (y n)
  let V := fun n => frozen v d a q (s n) x
  have h := canonical_family (P := P) (N := fun i => symmetry (v i))
    (fun _ => Limit.symmetry_cases _) hs (G := fun _ j ω => ω j)
    (fun _ j => measurePreserving_eval _ j)
  have close (i : I) : Tendsto (fun z : Σ n, Noises v (s n) =>
      (U z.1 z.2).2 i - (V z.1 z.2).2 i) (inProbability P atTop) (𝓝 0) := by
    refine PairPerturb.by_score (P := P) (X := fun _ _ => 0)
      (Y := fun n g => (U n g).2 i - (V n g).2 i)
      (fun ε he => ⟨0,by simp [he.le]⟩) (PairPerturb.tight_of_input h (a i)) ?_
    intro u g hu _ _ bound
    exact view_along d (A := fun n => pencilAt _ _ (g n (a i))) bound (((continuous_fst.tendsto _).comp hy).comp hu) (q i)
  have t : Tendsto (fun z : Σ n, Noises v (s n) => U z.1 z.2 - V z.1 z.2)
      (inProbability P atTop) (𝓝 0) :=
    (show Tendsto (fun z : Σ n, Noises v (s n) => y z.1-x)
      (inProbability P atTop) (𝓝 0) from by simpa only [sub_self] using! ((hy.comp (tendsto_index (P := P))).sub_const x)).prodMk_nhds
      (tendsto_pi_nhds.mpr close)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let r := ε/(4*(L+1))
  have rp : 0 < r := by unfold r; positivity
  have e := (eventually_inProbability.mp (Metric.tendsto_nhds.mp t _ rp)).const_mul (2*‖F‖)
  rw [mul_zero] at e
  filter_upwards [e.eventually_lt_const (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero]
  have b := mean_close (P := P n) (X := F ∘ U n) (Y := F ∘ V n)
    (F.continuous.measurable.comp (frozen_meas d q v a _ _))
    (F.continuous.measurable.comp (frozen_meas d q v a _ _))
    (B := ‖F‖) (δ := L*r) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := {g | ¬ dist (U n g-V n g) 0 < r}) fun g hg => by
      have c : dist (U n g - V n g) 0 < r := not_not.mp hg
      rw [← Real.dist_eq]
      exact lip.dist_le_mul_of_le (by rw [dist_eq_norm]; rw [dist_zero_right] at c; exact c.le)
  have eq : 4*(L+1)*r = ε := by unfold r; field_simp
  exact b.trans_lt (by linarith)

include lip in
lemma equi (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0:Score) R, ∀ y' ∈ closedBall (0:Score) R,
      dist y y' ≤ δ → |avg v d a q F n y - avg v d a q F n y'| ≤ ε := by
  by_contra! bad
  choose s hs y hy w _ d₀ far using fun k : ℕ =>
    (bad (1/(k+1)) (by positivity) |>.and_eventually (eventually_ge_atTop k)).exists.imp
      (fun n h => And.intro h.2 h.1)
  obtain ⟨x,_,t,ht,l⟩ := (isCompact_closedBall (0:Score) R).tendsto_subseq hy
  have ts := (tendsto_atTop_mono hs tendsto_id).comp ht.tendsto_atTop
  have e : Tendsto (w ∘ t) atTop (𝓝 x) := by
    exact l.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => d₀ (t n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht.tendsto_atTop))
  have u := (avg_close v d a q F lip ts l).sub (avg_close v d a q F lip ts e)
  simp only [sub_sub_sub_cancel_right,sub_zero] at u
  exact he.not_ge (ge_of_tendsto u.abs (.of_forall fun n => (far (t n)).le) |>.trans_eq abs_zero)

end SparseEdge.Bulk.JointEdge
