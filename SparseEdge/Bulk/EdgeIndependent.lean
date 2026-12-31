module

public import SparseEdge.Bulk.EdgeIndependentLimit
public import SparseEdge.Limit.PairPerturbTight

@[expose] public section


/-! # Gaussian scores and independent circular pair sums -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeIndependent
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Closing Eigen Assembly Limit Limit.WindowPencil
open Nearby EdgeCanonical

variable {Γ I : Type*} [Fintype Γ] [Fintype I]
  {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (nonreal : ∀ j, (v j).im ≠ 0)
  (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (center : I → Bool) (F : Score × (I → ℝ) →ᵇ ℝ)
  {L : ℝ≥0} (hF : LipschitzWith L F)

def score (d : ℝ) (n : ℕ) (A : Sample n) : Score := (common d 1 n A, S d time n A)

def target (d : ℝ) (r : I → Γ) (f : I → TestFn) (center : I → Bool)
    (F : Score × (I → ℝ) →ᵇ ℝ) :=
  ∫ y, limitMean d r f center F y ∂gaussPair (1/(d-1)) (1/√d)

private lemma split (d : ℝ) (n m : ℕ) (N : Γ → Noise) (h : N = fun _ => complexNoise)
    (cf : ∀ i, Continuous (f i)) :
    (∫ ω, F (score d n ω.1, fun i => pairs (f i) 1 (shift d (center i) (score d n ω.1).1) 1
        ⟨m,edgeMatrix (N (r i)) m (ω.2 (r i)),edgeSlope m⟩)
      ∂(tiltedLaw d time n).prod (Measure.pi fun j => std (Fin m × Fin m × Fin (N j).c))) =
      ∫ A, mean d r f center F m (score d n A) ∂tiltedLaw d time n := by
  subst N
  have my : Measurable fun ω : Sample n × (Γ → Index m → ℝ) => score d n ω.1 :=
    (Measurable.of_discrete (f := score d n)).comp measurable_fst
  have mx := F.continuous.measurable.comp (my.prodMk
    ((measurable_values d r center m cf).comp (my.prodMk measurable_snd)))
  exact integral_prod _ (.of_bound mx.aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _))

include hd nonreal cf sf hF

/-- Repeated indices use one circular sample. The common translation is
retained only for tests centered on the deterministic unit circle. -/
theorem converge {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ∫ ω, F (score d n ω.1, fun i =>
      pairs (f i) 1 (shift d (center i) (score d n ω.1).1) 1
        (PairPerturb.canonical v m (r i) n ω)) ∂modelLaw d v m n)
      atTop (𝓝 (target d r f center F)) := by
  let φ := fun n => mean d r f center F (m n)
  have law : TendstoInDistribution (score d) atTop id (tiltedLaw d time)
      (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) := trace_law hd (norm_one (α := ℂ))
  have merge := law_merge (φ := φ) (ψ := φ) law (fun _ => .of_discrete)
    (fun n => measurable_mean d r center F (m n) cf) (fun _ => .of_discrete)
    (fun n => mean_bound d r center F f (m n)) (fun n => mean_bound d r center F f (m n))
    (fun _ _ hp => .of_forall fun _ _ _ => by simpa using hp.le)
    (fun R _ he => by
      obtain ⟨δ,hδ,t⟩ := equi d r cf sf center F hF R he
      exact ⟨δ,hδ,hm.eventually t⟩)
  have t : Tendsto (fun n => ∫ y, φ n y ∂gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)))
      atTop (𝓝 (target d r f center F)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (measurable_mean d r center F (m n) cf).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (mean_bound d r center F f (m n)))
      (.of_forall fun y => (fixed d r cf sf center F hF y).comp hm)
  have a := merge.add t
  rw [zero_add] at a
  refine a.congr fun n => ?_
  rw [sub_add_cancel]
  exact (split r center F d n (m n) (fun j => symmetry (v j))
    (funext fun j => by simp [symmetry,nonreal j]) cf).symm

end SparseEdge.Bulk.EdgeIndependent
