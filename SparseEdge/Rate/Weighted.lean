module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Lévy convergence with a bounded signed weight

Add a constant to the weight to get a positive measure of mass at least one.
Its mass converges by the Fourier test at zero. Apply Lévy to the normalized
measures and subtract the contribution of the constant. -/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.MicroLaw.Rate

private lemma finite_levy {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (pos : ν ≠ 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 ν) := by
  have mass : Tendsto (fun n => (μ n).mass) atTop (𝓝 ν.mass) := by
    apply NNReal.tendsto_coe.mp
    simpa only [Function.comp_def, charFun_zero, Measure.real, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (h 0)
  have eq (ρ : FiniteMeasure ℝ) (hr : ρ.mass ≠ 0) (t : ℝ) :
      charFun (ρ.normalize : Measure ℝ) t = charFun (ρ : Measure ℝ) t / (ρ.mass : ℂ) := by
    rw [ρ.toMeasure_normalize_eq_of_ne_zero (ρ.mass_ne_zero_iff.mp hr), charFun_apply_real,
      charFun_apply_real, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    simp [div_eq_inv_mul]
  have hn := ν.mass_ne_zero_iff.mpr pos
  refine (FiniteMeasure.tendsto_normalize_iff_tendsto pos).mp ⟨?_, mass⟩
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  rw [eq ν hn]
  refine ((h t).div (NNReal.tendsto_coe.mpr mass).ofReal (by exact_mod_cast hn)).congr' ?_
  filter_upwards [mass.eventually_ne hn] with n hne using (eq _ hne t).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S φ : Ω → ℝ} {L : ℝ}

/-- A score and a bounded signed weight on the same probability space. -/
structure Weighted (P : Measure Ω) (S φ : Ω → ℝ) (L : ℝ) : Prop where
  score : Measurable S
  weight : Measurable φ
  bound : ∀ x, |φ x| ≤ L

namespace Weighted

private def law (h : Weighted P S φ L) : FiniteMeasure ℝ :=
  letI := isFiniteMeasure_withDensity
    (((integrable_const (μ := P) (L+1)).add
      (Integrable.of_bound h.weight.aestronglyMeasurable L
        (.of_forall fun x => by simpa using h.bound x))).lintegral_lt_top.ne)
  ⟨(P.withDensity fun x => ENNReal.ofReal (L+1+φ x)).map S, inferInstance⟩

private lemma eval (h : Weighted P S φ L) {E : Type*} [RCLike E] (f : ℝ → E)
    (hf : Continuous f) {C : ℝ} (b : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂(h.law : Measure ℝ) =
      (L+1) • (∫ x, f (S x) ∂P) + ∫ x, f (S x) * (φ x : E) ∂P := by
  change ∫ x, f x ∂((P.withDensity fun x => ENNReal.ofReal (L+1+φ x)).map S) = _
  have i : Integrable (fun x => f (S x)) P :=
    .of_bound (hf.measurable.comp h.score).aestronglyMeasurable C (.of_forall fun x => b _)
  rw [integral_map h.score.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (h.weight.const_add _).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul,
    ← integral_add (show Integrable (fun x => (L+1) • f (S x)) P from i.smul (L+1))
      (i.mul_bdd (g := fun x => (φ x : E)) (c := L)
      ((RCLike.continuous_ofReal.measurable.comp h.weight).aestronglyMeasurable)
      (.of_forall fun x => by simpa using h.bound x))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (show 0 ≤ L+1+φ x from by linarith [(abs_le.mp (h.bound x)).1]), add_smul,
    RCLike.real_smul_eq_coe_mul (φ x), mul_comm (φ x : E)]

private lemma pos (h : Weighted P S φ L) : h.law ≠ 0 := by
  have i := Integrable.of_bound (μ := P) h.weight.aestronglyMeasurable L
    (.of_forall fun x => by simpa using h.bound x)
  have low := integral_mono (integrable_const (-L)) i (fun x => (abs_le.mp (h.bound x)).1)
  have e := h.eval (fun _ => (1:ℝ)) continuous_const (C := 1) (by simp)
  intro hz
  simp [hz] at e low
  linarith

private lemma fourier (h : Weighted P S φ L) (t : ℝ) :
    charFun (h.law : Measure ℝ) t =
      (L+1) • (∫ x, Complex.exp ((t*S x : ℝ)*Complex.I) ∂P) +
        ∫ x, Complex.exp ((t*S x : ℝ)*Complex.I) * (φ x : ℂ) ∂P := by
  rw [charFun_apply_real]
  simpa only [Complex.ofReal_mul] using! h.eval (fun y => Complex.exp ((t*y : ℝ)*Complex.I))
    (by fun_prop) (C := 1) (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Bounded continuous score tests follow from the ordinary and weighted Fourier tests. -/
theorem tendsto {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Q : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (Q n)]
    {Y ψ : ∀ n, X n → ℝ} (w : ∀ n, Weighted (Q n) (Y n) (ψ n) L) (h : Weighted P S φ L)
    (plain : ∀ t : ℝ, Tendsto (fun n => ∫ x, Complex.exp ((t*Y n x : ℝ)*Complex.I) ∂Q n) atTop
      (𝓝 (∫ x, Complex.exp ((t*S x : ℝ)*Complex.I) ∂P)))
    (mixed : ∀ t : ℝ, Tendsto (fun n => ∫ x, Complex.exp ((t*Y n x : ℝ)*Complex.I) *
      (ψ n x : ℂ) ∂Q n) atTop (𝓝 (∫ x, Complex.exp ((t*S x : ℝ)*Complex.I) * (φ x : ℂ) ∂P)))
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, g (Y n x) * ψ n x ∂Q n) atTop (𝓝 (∫ x, g (S x) * φ x ∂P)) := by
  have a : Tendsto (fun n => (w n).law) atTop (𝓝 h.law) := by
    refine finite_levy h.pos fun t => ?_
    simp only [fourier]
    exact ((plain t).const_smul (L+1)).add (mixed t)
  have b : Tendsto (fun n => (Q n).toProbabilityMeasure.map (Y n)) atTop
      (𝓝 (P.toProbabilityMeasure.map S)) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    simp only [charFun_apply_real, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      integral_map (w _).score.aemeasurable (by fun_prop : Continuous
        (fun x : ℝ => Complex.exp (t*x*Complex.I))).aestronglyMeasurable,
      integral_map h.score.aemeasurable (by fun_prop : Continuous
        (fun x : ℝ => Complex.exp (t*x*Complex.I))).aestronglyMeasurable]
    simpa only [Complex.ofReal_mul] using plain t
  have u := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp a g
  have v := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp b g
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    integral_map (w _).score.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map h.score.aemeasurable g.continuous.aestronglyMeasurable] at v
  simpa only [eval _ g g.continuous g.norm_coe_le_norm, RCLike.ofReal_real_eq_id,
    id_eq, add_sub_cancel_left] using u.sub (v.const_smul (L+1))

end Weighted
end SparseEdge.MicroLaw.Rate
