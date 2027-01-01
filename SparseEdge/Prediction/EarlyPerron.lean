module

public import SparseEdge.Limit.PathOriginal
public import SparseEdge.Perron.PathCoupling
public import SparseEdge.Prediction.EarlyData

@[expose] public section


/-! # The common random variable and the Perron root

The number P_n = T² Tr JJ* - T of the graph retained at the time T = n^θ, 0 < θ ≤ 1/8, converges in law together with the
score (`common_law`). On the coupling with the original graph it agrees with the sum over the paths of the original graph
(`common_paths`) and with its Perron root (`common_perron`), up to errors which tend to zero in probability. -/
open MeasureTheory ProbabilityTheory Topology Filter
open scoped NNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing SingularValues Early
open Walks hiding power
open Perron (perron)
open Limit.PathPolynomial (original_capped)

/-- An event of the first graph has the same probability for all couplings. -/
lemma first_tendsto {d : ℝ≥0} {S S' : ℕ → unitInterval} {f : (Σ n, Sample n) → ℝ}
    (h : Tendsto (fun x : Σ n, Sample n × Sample n => f ⟨x.1, x.2.1⟩)
      (inProbability (fun n => PathCoupling.joint n (edgeProb d n) (S n)) atTop) (𝓝 0)) :
    Tendsto (fun x : Σ n, Sample n × Sample n => f ⟨x.1, x.2.1⟩)
      (inProbability (fun n => PathCoupling.joint n (edgeProb d n) (S' n)) atTop) (𝓝 0) := by
  intro s hs
  have e (R : ℕ → unitInterval) (n : ℕ) : (PathCoupling.joint n (edgeProb d n) (R n)).real {ω | f ⟨n, ω.1⟩ ∉ s} =
      (bernoulliMatrix n (edgeProb d n)).real {A | f ⟨n, A⟩ ∉ s} := by
    rw [← PathCoupling.fst_map _ (R n), map_measureReal_apply measurable_fst (Set.toFinite _).measurableSet]; rfl
  exact ((h hs : Tendsto _ _ _).congr (e S)).congr fun n => (e S' n).symm

/-- A random variable tends to zero in probability if its square does. -/
lemma null_of_sq {α : Type*} {l : Filter α} {f : α → ℝ} (h : Tendsto (fun x => f x^2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have := h.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 this

/-- **The Perron root is the sum over the paths of the original graph**, up to an error which tends to zero in probability. -/
theorem perron_original {d : ℝ≥0} (hd : 1 < (d:ℝ)) (S : ℕ → unitInterval) :
    Tendsto (fun x : Σ n, Sample n × Sample n => PathCoupling.Z d (edgeProb d x.1) x.2.1-perron d x.2.1)
      (inProbability (fun n => PathCoupling.joint n (edgeProb d n) (S n)) atTop) (𝓝 0) := by
  refine first_tendsto (S := fun n => tilt d (time n) n)
    (f := fun x => PathCoupling.Z d (edgeProb d x.1) x.2-perron d x.2) ?_
  let P n := PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)
  let Y (x : Σ n, Sample n × Sample n) := PathCoupling.Z d (edgeProb d x.1) x.2.1
  let Z (x : Σ n, Sample n × Sample n) := PathCoupling.Z d (tilt d (time x.1) x.1) x.2.2
  have a : Tendsto (fun x : Σ n, Sample n × Sample n => perron d x.2.1-Z x) (inProbability P atTop) (𝓝 0) := by
    intro s hs
    refine (Perron.PathCoupling.perron_paths hd hs : Tendsto _ _ _).congr fun n => ?_
    change (PathCoupling.joint n (edgeProb (d:ℝ).toNNReal n) _).real _ = _
    rw [Real.toNNReal_coe]
  have b : Tendsto (fun x => Y x-Z x) (inProbability P atTop) (𝓝 0) := by
    refine null_of_sq (tendsto_of_mean (P := P) (f := fun x => (Y x-Z x)^2) (fun _ => sq_nonneg _)
      (squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_
        (by simpa using (Replace.time_small time_pos slow).const_mul (PathCoupling.rate d))))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hn
    have := PathCoupling.Z_rate hd hn (time_pos n).le
    rwa [Real.toNNReal_coe] at this
  have c := b.sub a
  rw [sub_zero] at c
  exact c.congr fun x => sub_sub_sub_cancel_right _ _ _

variable {θ : ℝ} (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u : ℂ} (hu : ‖u‖ = 1)
include θ0 θ8 hd hu

/-- **The law of P_n and the score** at the time n^θ. -/
theorem common_law : TendstoInDistribution (fun n A => (commonAt θ d u n A, S d (power θ) n A)) atTop id
    (tiltedLaw d (power θ)) (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) := by
  simp only [common_inverse]
  exact trace_law θ0 θ8 hd (u := fun _ => u) fun _ => hu

/-- **P_n is the sum over the paths of the original graph**, up to an error which tends to zero in probability. -/
theorem common_paths : Tendsto (fun x : Σ n, Sample n × Sample n =>
    commonAt θ d u x.1 x.2.2-PathCoupling.Z d (edgeProb d x.1) x.2.1) (inProbability (coupledAt θ d) atTop) (𝓝 0) := by
  let U (x : Σ n, Sample n × Sample n) :=
    Limit.PathPolynomial.coordU d θ (fun (_ : Unit) _ => u) (fun _ _ => 0) x.1 ((),0) x.2.2
  let Y (x : Σ n, Sample n × Sample n) := PathCoupling.Z d (edgeProb d x.1) x.2.1
  -- the trace is the first primary coordinate of the retained graph
  have a : Tendsto (fun x : Σ n, Sample n × Sample n => commonAt θ d u x.1 x.2.2-
      U x)
      (inProbability (coupledAt θ d) atTop) (𝓝 0) := by
    have t := trace_primary θ0 θ8 hd (u := fun _ => u) fun _ => hu
    simp only [← common_inverse] at t
    intro s hs
    refine (t hs : Tendsto _ _ _).congr fun n => ?_
    change (bernoulliMatrix n (tilt d (power θ n) n)).real _ = _
    rw [← PathCoupling.snd_map (edgeProb d n), map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]
    rfl
  have rate : Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)/power θ n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (half_pos θ0)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [power_eq θ0.le hn, ← Real.rpow_sub (by exact_mod_cast hn)]
    change (n:ℝ)^(-(θ/2)) = _
    congr 1; ring
  have b : Tendsto (fun x => PathPolynomial.capped (U x-Y x)) (inProbability (coupledAt θ d) atTop) (𝓝 0) := by
    have mean : ∀ᶠ n : ℕ in atTop, ∫ ω, PathPolynomial.capped (U ⟨n, ω⟩-Y ⟨n, ω⟩) ∂coupledAt θ d n ≤ (n:ℝ)^(θ/2)/power θ n :=
      (original_capped (Γ := Unit) (O := 0) hd le_rfl θ8 (half_pos θ0) (half_le_self θ0.le)).mono fun n h =>
        h (fun _ => u) (fun _ => 0) (fun _ => by rw [abs_zero]) (fun _ => by rw [hu]; simp) ((),0)
    have pos (x) : 0 ≤ PathPolynomial.capped (U x-Y x) := le_min zero_le_one (sq_nonneg _)
    exact tendsto_of_mean (P := coupledAt θ d) (f := fun x => PathPolynomial.capped (U x-Y x)) pos
      (squeeze_zero' (.of_forall fun n => integral_nonneg fun ω => pos ⟨n, ω⟩) mean rate)
  have c : Tendsto (fun x => U x-Y x) (inProbability (coupledAt θ d) atTop) (𝓝 0) :=
    null_of_sq (b.congr' ((b.eventually_lt_const one_pos).mono fun x hx =>
      min_eq_right ((min_lt_iff.1 hx).resolve_left (lt_irrefl _)).le))
  have e := a.add c
  rw [add_zero] at e
  exact e.congr fun x => sub_add_sub_cancel _ _ _

/-- **P_n is the Perron root of the original graph**, up to an error which tends to zero in probability. -/
theorem common_perron : Tendsto (fun x : Σ n, Sample n × Sample n => commonAt θ d u x.1 x.2.2-perron d x.2.1)
    (inProbability (coupledAt θ d) atTop) (𝓝 0) := by
  have e := (common_paths θ0 θ8 hd hu).add (perron_original hd fun n => tilt d (power θ n) n)
  rw [add_zero] at e
  exact e.congr fun x => sub_add_sub_cancel _ _ _

end SparseEdge.Prediction
