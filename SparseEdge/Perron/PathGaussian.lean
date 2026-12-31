module

public import SparseEdge.Perron.WalkSum
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


/-! # Identifying the countable Gaussian path law

A characteristic function on prefixes determines the entire product measure.
The Perron coordinate then has only one possible coupling, by the L² tail. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Perron.WalkLimit
open Walks SingularValues MicroLaw.Process

variable {d : ℝ} {φ ψ : ℕ → ℕ} {μ ν : ProbabilityMeasure WalkVector}

def normal (d : ℝ) (i : ℕ) := gaussianReal 0 ((1/d)^(i+1)).toNNReal

instance (d : ℝ) (i : ℕ) : IsProbabilityMeasure (normal d i) := by unfold normal; infer_instance

def Waves (d : ℝ) (μ : ProbabilityMeasure WalkVector) : Prop :=
  ∀ (t : ℕ → ℝ) (L : ℕ),
    (∫ x, Complex.exp (((∑ j ∈ range L, t j*X j x : ℝ) : ℂ)*Complex.I) ∂(μ : Measure WalkVector)) =
      Complex.exp (-(∑ j ∈ range L, t j^2*(1/d)^(j+1))/2 : ℝ)

private lemma gauss_wave (hd : 1 < d) (i : ℕ) (t : ℝ) :
    (∫ x, Complex.exp (((t*x : ℝ) : ℂ)*Complex.I) ∂normal d i) =
      Complex.exp (-(t^2*(1/d)^(i+1))/2 : ℝ) := by
  simp only [normal, Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal,
    Real.coe_toNNReal _ (show 0 ≤ (1/d)^(i+1) by positivity)]
  congr 1
  push_cast
  ring

private lemma restrict_gaussian (hd : 1 < d) (h : Waves d μ) (s : Finset ℕ) :
    ((μ : Measure WalkVector).map Prod.snd).map s.restrict = Measure.pi fun j : s => normal d j := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : s => ℝ)
  let toE := e.symm
  have eq : (((μ : Measure WalkVector).map Prod.snd).map s.restrict).map toE =
      (Measure.pi fun j : s => normal d j).map toE := by
    refine Measure.ext_of_charFun (E := EuclideanSpace ℝ s) (funext fun t => ?_)
    have ip (x : s → ℝ) : inner ℝ (toE x) t = ∑ j, t j*x j := by
      simp [toE, e, PiLp.inner_apply]
    rw [charFun_apply, charFun_apply, integral_map toE.continuous.measurable.aemeasurable (by fun_prop),
      integral_map toE.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [ip]
    rw [integral_map (measurable_restrict _).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have prod (x : s → ℝ) :
        Complex.exp (((∑ i, t i*x i : ℝ) : ℂ)*Complex.I) =
          ∏ i, Complex.exp (((t i*x i : ℝ) : ℂ)*Complex.I) := by
      rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    conv_rhs =>
      simp only [prod]
      rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) =>
        Complex.exp (((t i*x : ℝ) : ℂ)*Complex.I))]
      simp only [gauss_wave hd, ← Complex.exp_sum, ← Complex.ofReal_sum, ← sum_div, sum_neg_distrib]
    let L := s.sup id + 1
    let a := fun j => if hj : j ∈ s then t ⟨j,hj⟩ else 0
    have sub : s ⊆ range L := fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hj))
    have trim (b : ℕ → ℝ → ℝ) (z : ∀ j, b j 0 = 0) :
        (∑ j ∈ range L, b j (a j)) = ∑ j : s, b j (t j) := by
      rw [← sum_subset sub (f := fun j => b j (a j)) (fun j _ hj => by simp [a,hj,z]),
        ← sum_attach, univ_eq_attach]
      exact sum_congr rfl fun j _ => by simp [a,j.2]
    have eq1 (x : WalkVector) : (∑ j ∈ range L, a j*X j x) = ∑ j : s, t j*s.restrict x.2 j :=
      trim (fun j u => u*X j x) (by simp)
    have eq2 : (∑ j ∈ range L, a j^2*(1/d)^(j+1)) = ∑ j : s, t j^2*(1/d)^(j.val+1) :=
      trim (fun j u => u^2*(1/d)^(j+1)) (by simp)
    simpa only [eq1,eq2] using h a L
  have q := congrArg (Measure.map e) eq
  simpa only [Measure.map_map e.continuous.measurable toE.continuous.measurable, Function.comp_def, toE,
    ContinuousLinearEquiv.apply_symm_apply, Measure.map_id'] using q

/-- The entire sequence has the product law, with the first length indexed by zero. -/
theorem product_of_waves (hd : 1 < d) (h : Waves d μ) :
    (μ : Measure WalkVector).map Prod.snd = Measure.infinitePi (normal d) :=
  ((Measure.isProjectiveLimit_infinitePi (normal d)).unique (restrict_gaussian hd h)).symm

/-- The distribution of the partial sum, for use at rounding boundaries. -/
theorem partial_gaussian (hd : 1 < d) (h : Waves d μ) (k : ℕ) :
    (μ : Measure WalkVector).map (S k) = gaussianReal 0 (walkVar d k).toNNReal := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map (continuous_S k).measurable.aemeasurable (by fun_prop)]
  have he := h (fun _ => t) k
  simp only [← mul_sum, S, walkVar, Complex.ofReal_mul] at he ⊢
  rw [he, charFun_gaussianReal, Real.coe_toNNReal _ (by exact sum_nonneg fun i _ => by positivity)]
  congr 1
  push_cast
  ring

theorem partial_diffuse (hd : 1 < d) (h : Waves d μ) {k : ℕ} (hk : 1 ≤ k) :
    NullSingletonClass ((μ : Measure WalkVector).map (S k)) := by
  rw [partial_gaussian hd h]
  have hp : 0 < walkVar d k := sum_pos (fun _ _ => by positivity)
    ⟨0, mem_range.2 hk⟩
  exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hp).ne'

private def rebuild (k : ℕ) (x : ℕ → ℝ) : WalkVector := (∑ j ∈ range k, x j, x)

private lemma reconstructed (h : WalkLimit d φ μ) :
    Tendsto (fun k => (μ.map Prod.snd).map (rebuild k)) atTop (𝓝 μ) := by
  have c (k : ℕ) : Continuous (rebuild k) := by unfold rebuild; fun_prop
  refine tendsto_of_subseq_tendsto fun a ha => ?_
  obtain ⟨b,mb,t⟩ := (h.in_measure.comp ha).exists_seq_tendsto_ae
  have r := tendstoInDistribution_of_ae_tendsto (μ' := (μ : Measure WalkVector)) (Z := id)
    (X := fun i x => rebuild (a (b i)) x.2)
    (fun i => ((c _).comp continuous_snd).measurable.aemeasurable) aemeasurable_id
    (t.mono fun x hx => hx.prodMk_nhds tendsto_const_nhds)
  refine ⟨b, ?_⟩
  have w := r.tendsto
  simp only [Measure.map_id] at w
  exact w.congr fun i => Subtype.ext (Measure.map_map (c _).measurable measurable_snd).symm

theorem unique (h : WalkLimit d φ μ) (h' : WalkLimit d ψ ν)
    (e : (μ : Measure WalkVector).map Prod.snd = (ν : Measure WalkVector).map Prod.snd) : μ = ν := by
  have q : μ.map Prod.snd = ν.map Prod.snd := Subtype.ext e
  have a := reconstructed h
  rw [q] at a
  exact tendsto_nhds_unique a (reconstructed h')

end SparseEdge.Perron.WalkLimit
