module

public import SparseEdge.Bulk.EdgeCoordinates
public import SparseEdge.Limit.PairPerturbModel

@[expose] public section


/-! # Replacing the comparison pencil by the canonical pencil

The score is unchanged in this step. The deterministic-center list has
the limiting translation evaluated at this score. The random-center list
has zero translation. Both lists use exactly the same canonical matrices.
-/
open MeasureTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeCompare
open Limit Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing WindowPencil Perron Own Nearby

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

def canonicalValues (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (r : I → Γ) (f : I → PairParam → ℝ)
    (own : I → Bool) (n : ℕ) (ω : Sample n × Noises v (m n)) (i : I) :=
  pairs (f i) 1 (if own i then 0 else ((common d 1 n ω.1/(2*√((d:ℝ)/(d-1))) : ℝ):ℂ)) 1
    (PairPerturb.canonical v m (r i) n ω)

def modelState (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (r : I → Γ) (f : I → PairParam → ℝ)
    (own : I → Bool) (n : ℕ) (ω : Sample n × Noises v (m n)) :=
  ((common d 1 n ω.1, S d time n ω.1),canonicalValues d v m r f own n ω)

variable [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  (size : Sized d m) (r : I → Γ) {f : I → PairParam → ℝ} (cf : ∀ j, Continuous (f j))
  (sf : ∀ j, HasCompactSupport (f j)) (own : I → Bool)
  (F : (ℝ × ℝ) × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)

include hd hv distinct size cf sf hF

theorem reference_move :
    Tendsto (fun n => ∫ ω, F (observe d v r f own (referenceRecord d v m n ω)) ∂modelLaw d v m n-
      ∫ ω, F (modelState d v m r f own n ω) ∂modelLaw d v m n) atTop (𝓝 0) := by
  have h := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  refine perturb_mean (P := modelLaw d v m)
    (X := fun n ω => (observe d v r f own (referenceRecord d v m n ω)).2)
    (Y := canonicalValues d v m r f own)
    (Z := fun n ω => (common d 1 n ω.1,S d time n ω.1)) ?_ ?_ ?_ ?_ F hF
  · exact fun n => Measurable.of_eval fun i => measurable_pairs (cf i) measurable_const
      ((Measurable.of_discrete (f := fun A : Sample n =>
        recenter d (own i) (common d 1 n A))).comp measurable_fst)
      measurable_const (h.measurable_pencil n (r i)) measurable_const
  · intro n
    refine Measurable.of_eval fun i => ?_
    have mq := (edge_input (Limit.symmetry_cases (v (r i))) tendsto_id).measurable_pencil (m n) ()
    exact measurable_pairs (cf i) measurable_const
      ((Measurable.of_discrete (f := fun A : Sample n =>
        if own i then (0:ℂ) else ((common d 1 n A/(2*√((d:ℝ)/(d-1))) : ℝ):ℂ))).comp measurable_fst)
      measurable_const (mq.comp ((measurable_pi_apply (r i)).comp measurable_snd)) measurable_const
  · exact fun n => (Measurable.of_discrete (f := fun A : Sample n => (common d 1 n A,S d time n A))).comp measurable_fst
  · intro j
    simpa only [observe,pairAt,recenter,canonicalValues,referenceRecord,PairPerturb.referenceRecord,
      Probe.record,modelScores,PairPerturb.ratio,PairPerturb.center,PairPerturb.translated,
      one_div,Matrix.cons_val_zero] using! PairPerturb.model hd hv size (r j) (own j) (cf j) (sf j)

include hz lim real in
/-- Marked comparison with independent canonical Gaussian pencils. The same
graph, the same scores and the same Gaussian realization are used in all
tests of a given direction. The two choices of center can occur together. -/
theorem canonical_compare [Nonempty Γ] (nr : ∀ j, (v (r j)).im ≠ 0) :
    Tendsto (fun n =>
      ∫ A, F ((perron d A,graphScore d n A),graphValues d z r f own n A) ∂graphLaw d n-
      ∫ ω, F (modelState d v m r f own n ω) ∂modelLaw d v m n) atTop (𝓝 0) := by
  have a := graph_move hd hv distinct z hz lim real r cf sf own F hF
  have b := compare_pairs hd hv distinct z hz lim real size r nr cf sf own F hF
  have c := reference_move hd hv distinct size r cf sf own F hF
  simpa only [add_zero,sub_add_sub_cancel] using (a.add b).add c

end SparseEdge.Bulk.EdgeCompare
