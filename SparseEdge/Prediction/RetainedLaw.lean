module

public import SparseEdge.Prediction.RetainedData
public import SparseEdge.Prediction.Refresh

@[expose] public section


/-! # The random variable P_n of the graph retained at two times

The numbers P_n of the graphs retained at two powers of n are both close to the path sum of the original graph. So the
means of a uniformly continuous function of them have the same limit (`common_transfer`). The limit law of P_n charges
every neighbourhood of zero (`common_charges`). -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly
open Walks hiding power
open SingularValues hiding scale

section law
variable {θ : ℝ} (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) {d : ℝ≥0} (hd : 1 < (d:ℝ))
include θ0 θ8 hd

/-- **The mean of a function of P_n does not depend on the time.** The functions φ_n of P_n and ψ_n of the path sum of the
original graph are bounded and are close at close points of every bounded interval. -/
theorem common_transfer {φ ψ : ℕ → ℝ → ℝ} {B : ℝ} (hφ : ∀ n p, |φ n p| ≤ B) (hψ : ∀ n p, |ψ n p| ≤ B)
    (near : ∀ M : ℝ, 0 ≤ M → ∀ ε > 0, ∃ a > 0, ∀ᶠ n in atTop, ∀ p p' : ℝ, |p| ≤ M → |p'| ≤ M → |p-p'| ≤ a →
      |φ n p-ψ n p'| ≤ ε) :
    Tendsto (fun n => ∫ A, φ n (commonAt θ d 1 n A) ∂tiltedLaw d (power θ) n-
      ∫ A, ψ n (PathCoupling.Z d (edgeProb d n) A) ∂graphLaw d n) atTop (𝓝 0) := by
  have law := (common_law θ0 θ8 hd (norm_one (α := ℂ))).continuous_comp continuous_fst
  -- the law of P_n on the coupling
  have law' : TendstoInDistribution (fun n (x : Sample n × Sample n) => commonAt θ d 1 n x.2) atTop
      (Prod.fst ∘ id) (coupledAt θ d) (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) := by
    refine ⟨fun n => (Measurable.of_discrete).aemeasurable, law.aemeasurable_limit, law.tendsto.congr fun n => Subtype.ext ?_⟩
    change (tiltedLaw d (power θ) n).map _ = (coupledAt θ d n).map ((commonAt θ d 1 n) ∘ Prod.snd)
    rw [← Measure.map_map .of_discrete measurable_snd, PathCoupling.snd_map]
    rfl
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hφ 0 0)
  have t := mean_small (P := coupledAt θ d) (B := 2*B) (f := fun x =>
    φ x.1 (commonAt θ d 1 x.1 x.2.2)-ψ x.1 (PathCoupling.Z d (edgeProb d x.1) x.2.1)) law'
    (fun x => ((abs_sub _ _).trans (add_le_add (hφ _ _) (hψ _ _))).trans_eq (two_mul B).symm) fun K hK => ?_
  · refine t.congr fun n => ?_
    rw [integral_sub .of_finite .of_finite, tiltedLaw, ← PathCoupling.snd_map (edgeProb d n),
      integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable, graphLaw,
      ← PathCoupling.fst_map _ (tilt d (power θ n) n), integral_map measurable_fst.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  · obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨a, a0, H⟩ := near (max M 0+1) (by positivity) (ε/2) (half_pos hε)
    have c := Metric.tendsto_nhds.1 (common_paths θ0 θ8 hd (norm_one (α := ℂ))) (min a 1) (by positivity)
    refine eventually_inf_principal.2 ?_
    filter_upwards [c, tendsto_index.eventually H] with x hx H hK
    rw [dist_zero_right, Real.norm_eq_abs] at hx ⊢
    have m : |commonAt θ d 1 x.1 x.2.2| ≤ max M 0 := (hM _ hK).trans (le_max_left _ _)
    have hx' := hx.le.trans (min_le_right _ _)
    refine (H _ _ (by linarith) ?_ (hx.le.trans (min_le_left _ _))).trans_lt (half_lt_self hε)
    have := abs_sub_abs_le_abs_sub (PathCoupling.Z d (edgeProb d x.1) x.2.1) (commonAt θ d 1 x.1 x.2.2)
    rw [abs_sub_comm] at this
    linarith

/-- **P_n is close to zero with positive probability.** -/
theorem common_charges {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (tiltedLaw d (power θ) n).real {A | |commonAt θ d 1 n A| < a} := by
  have law := (common_law θ0 θ8 hd (norm_one (α := ℂ))).continuous_comp continuous_fst
  let U : Set ℝ := ball 0 a
  have pos : 0 < ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).map (Prod.fst ∘ id)) U := by
    have open1 : (gaussianReal 0 1).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    rw [Measure.map_apply (by fun_prop) isOpen_ball.measurableSet, gaussPair,
      Measure.map_apply (by fun_prop) (isOpen_ball.preimage (by fun_prop)).measurableSet]
    exact IsOpen.measure_pos _ ((isOpen_ball.preimage (by fun_prop)).preimage (by fun_prop)) ⟨0, by simp [ha]⟩
  have fin := (measure_ne_top ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).map (Prod.fst ∘ id)) U)
  have half := ENNReal.half_lt_self pos.ne' fin
  refine ⟨_, ENNReal.toReal_pos (ENNReal.half_pos pos.ne').ne' (half.trans_le le_top).ne, ?_⟩
  have low := ProbabilityMeasure.le_liminf_measure_open_of_tendsto law.tendsto (isOpen_ball : IsOpen U)
  filter_upwards [eventually_lt_of_lt_liminf (half.trans_le low)] with n hn
  refine ENNReal.toReal_mono (measure_ne_top _ _) (hn.le.trans (le_of_eq ?_))
  change ((tiltedLaw d (power θ) n).map _) U = _
  rw [Measure.map_apply .of_discrete isOpen_ball.measurableSet]
  congr 1; ext A; simp

end law

lemma keep_ofReal (d : ℝ) {h : ℝ} (h0 : 0 ≤ h) (n : ℕ) : keep d (ENNReal.ofReal h) n = tilt d h n := by
  simp [keep, ENNReal.toReal_ofReal h0]

end SparseEdge.Prediction
