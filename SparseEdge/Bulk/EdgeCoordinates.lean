module

public import SparseEdge.Bulk.EdgePairs
public import SparseEdge.Limit.PairPerturbGraph

@[expose] public section


/-! # The actual graph window

Positions are rotated by the direction at size n. The graph radius uses
the Perron root itself. All tests refer to the same realization of the
adjacency matrix, even if they use different centerings.
-/
open MeasureTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeCompare
open Limit Eigen Assembly MicroLaw MicroLaw.Closing WindowPencil Perron Own

variable {I : Type*} [Fintype I]

lemma perturb_mean {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → I → ℝ} {Z : ∀ n, Ω n → ℝ × ℝ}
    (mX : ∀ n, Measurable (X n)) (mY : ∀ n, Measurable (Y n)) (mZ : ∀ n, Measurable (Z n))
    (sub : ∀ i, Tendsto (fun x : Σ n, Ω n => X x.1 x.2 i - Y x.1 x.2 i) (inProbability P atTop) (𝓝 0))
    (F : (ℝ × ℝ) × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (Z n ω, X n ω) ∂P n-∫ ω, F (Z n ω, Y n ω) ∂P n) atTop (𝓝 0) := by
  have t : Tendsto (fun x : Σ n, Ω n => X x.1 x.2-Y x.1 x.2) (inProbability P atTop) (𝓝 0) :=
    tendsto_pi_nhds.2 sub
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  let a := ε/(4*(L+1))
  have a0 : 0 < a := by unfold a; positivity
  have h := (eventually_inProbability.1 (Metric.tendsto_nhds.1 t _ a0)).const_mul (2*‖F‖)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero]
  have d := mean_close (P := P n) (X := fun ω => F (Z n ω,X n ω)) (Y := fun ω => F (Z n ω,Y n ω))
    (F.continuous.measurable.comp ((mZ n).prodMk (mX n))) (F.continuous.measurable.comp ((mZ n).prodMk (mY n)))
    (B := ‖F‖) (δ := L*a) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := {ω | ¬ dist (X n ω-Y n ω) 0 < a}) fun ω hω => by
      have x : dist (X n ω-Y n ω) 0 < a := not_not.mp hω
      rw [← Real.dist_eq]
      refine hF.dist_le_mul_of_le ?_
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
      rw [dist_zero_right] at x
      exact x.le
  have e : 4*(L+1)*a = ε := by unfold a; field_simp
  exact d.trans_lt (by linarith)

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)

/-- In the pencil coordinate w the graph mark is O/√n. Scaling by
1/√c gives O/√(cn) by `WindowPencil.graph_normalized`. -/
def graphValues (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : I → Γ) (f : I → PairParam → ℝ)
    (own : I → Bool) (n : ℕ) (A : Sample n) (i : I) :=
  pairs (f i) (conj (z n (r i))/(√((d:ℝ)/(d-1)):ℂ))
    (if own i then -(ownShift d A : ℂ) else 0) (1/(√((d:ℝ)/(d-1)):ℂ))
    ((graphRecord d z n A).2 (r i))

include hd hv distinct hz lim real

theorem graph_move (r : I → Γ) {f : I → PairParam → ℝ} (cf : ∀ j, Continuous (f j))
    (sf : ∀ j, HasCompactSupport (f j)) (own : I → Bool)
    (F : (ℝ × ℝ) × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, F ((perron d A,graphScore d n A), graphValues d z r f own n A) ∂graphLaw d n-
      ∫ A, F (observe d v r f own (graphRecord d z n A)) ∂graphLaw d n) atTop (𝓝 0) := by
  refine perturb_mean (P := graphLaw d) (X := graphValues d z r f own)
    (Y := fun n A => (observe d v r f own (graphRecord d z n A)).2)
    (Z := fun n A => (perron d A,graphScore d n A))
    (fun _ => .of_discrete) (fun _ => .of_discrete) (fun _ => .of_discrete) (fun j => ?_) F hF
  simpa only [graphValues,observe, pairAt, graphRecord, PairPerturb.graphRecord,
    Probe.record,scores,PairPerturb.ratio,PairPerturb.center,recenter,one_div, Matrix.cons_val_zero] using!
    PairPerturb.graph hd hv distinct z hz lim real (r j) (own j) (cf j) (sf j)

end SparseEdge.Bulk.EdgeCompare
