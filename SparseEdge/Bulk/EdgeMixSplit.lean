module

public import SparseEdge.Bulk.EdgeMixCompare
public import SparseEdge.Bulk.EdgeResample

@[expose] public section


/-! # The model with only real observations retained in the base vector -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift EdgeCompare EdgeCanonical EdgeIndependent Perron Own Nearby


lemma resampled {Ω U D E : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace D] [TopologicalSpace E]
    [SecondCountableTopology D] [SecondCountableTopology E] [BorelSpace D] [BorelSpace E]
    {P : Measure Ω} {Q : Measure U} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω × U → Ω} (mp : MeasurePreserving W (P.prod Q) P)
    {Y : Ω → D} {Z : Ω → E} (my : Measurable Y) (mz : Measurable Z)
    (V : D → U → E) (hy : ∀ ω u, Y (W (ω,u)) = Y ω)
    (hz : ∀ ω u, Z (W (ω,u)) = V (Y ω) u) (F : D × E →ᵇ ℝ) :
    (∫ ω, F (Y ω,Z ω) ∂P) = ∫ ω, ∫ u, F (Y ω,V (Y ω) u) ∂Q ∂P := by
  let T (ω) := F (Y ω,Z ω)
  have mt : Measurable T := F.continuous.measurable.comp (my.prodMk mz)
  have eq : (∫ ω, T ω ∂P) = ∫ x, T (W x) ∂P.prod Q := by
    rw [← integral_map mp.measurable.aemeasurable mt.aestronglyMeasurable,mp.map_eq]
  refine eq.trans ?_
  rw [integral_prod (fun x => T (W x)) (.of_bound (mt.comp mp.measurable).aestronglyMeasurable
    ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))]
  exact integral_congr_ae (.of_forall fun ω => integral_congr_ae
    (.of_forall fun u => congrArg F (Prod.ext (hy ω u) (hz ω u))))

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {k : ℕ} {d : ℝ≥0} {v : Γ → ℂ}
  [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m) (a : Fin k → Γ) {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
  (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (own : I → Bool)

omit [Fintype I] [DecidableEq Γ] in
lemma avg_eq (d : ℝ) (r : I → Γ) (f : I → TestFn) (b : I → Bool)
    (F : Data (Fin k) I →ᵇ ℝ) (m : ℕ) (y : Base (Fin k)) :
    avg d r f b F m y = ∫ u, F (y,values d r f b m y.1 u) ∂noise Γ m := by
  rfl

omit [Fintype I] [Fintype Γ] [DecidableEq Γ] in
lemma refreshed_base (ha : ∀ j, (v (a j)).im = 0) (n : ℕ)
    (ω : Sample n × Noises v (m n)) (u : Γ → Index (m n) → ℝ) :
    modelBase d v m a g b n (ω.1,refresh v (m n) (ω.2,u)) = modelBase d v m a g b n ω := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [modelBase,realAt,oriented,referenceRecord,Probe.record,modelPencil,refresh,ha,
    dite_eq_left,modelScores]

omit [Fintype I] [Fintype Γ] [DecidableEq Γ] in
lemma refreshed_marks (nr : ∀ i, (v (r i)).im ≠ 0) (n : ℕ)
    (ω : Sample n × Noises v (m n)) (u : Γ → Index (m n) → ℝ) :
    canonicalValues d v m r f own n (ω.1,refresh v (m n) (ω.2,u)) =
      values d r f own (m n) (EdgeIndependent.score d n ω.1) u := by
  funext i
  simp only [canonicalValues,PairPerturb.canonical,refresh,dite_eq_right (nr i),copied,
    values,shift,window,EdgeIndependent.score]

include hd hv distinct size tg

set_option maxHeartbeats 240000 in
include cf in
theorem split_model (ha : ∀ j, (v (a j)).im = 0) (nr : ∀ i, (v (r i)).im ≠ 0)
    (F : Data (Fin k) I →ᵇ ℝ) (n : ℕ) :
    (∫ ω, F (modelBase d v m a g b n ω,canonicalValues d v m r f own n ω) ∂modelLaw d v m n) =
      ∫ ω, avg d r f own F (m n) (modelBase d v m a g b n ω) ∂modelLaw d v m n := by
  simp only [avg_eq]
  refine resampled (refresh_model v d m n) (model_meas hd hv distinct size a tg b n)
    (meas_canonical (d := d) (v := v) (m := m) r cf own n)
    (fun y u => values d r f own (m n) y.1 u) ?_ ?_ F
  · exact refreshed_base a b ha n
  · exact refreshed_marks r own nr n

end SparseEdge.Bulk.EdgeMixed
