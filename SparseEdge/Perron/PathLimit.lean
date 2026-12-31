module

public import SparseEdge.Perron.PathGaussian
public import SparseEdge.Walks.PathCLT
public import SparseEdge.Walks.PathCouplReturn

@[expose] public section


/-! # The entire sequence of centered walk terms and its sum

The error of deleting walks with repeated vertices is small in probability
for each length. On characteristic functions this transfers the path CLT
to any limit of the Perron fluctuation and centered walk terms. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron.WalkLimit
open Walks SingularValues MicroLaw.Process

variable {d : ℝ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure WalkVector}

private def osc (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

set_option maxHeartbeats 600000 in
private lemma wave_transfer (hd : 1 < d) (t : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ A, osc (∑ j ∈ range L, t j*walkTerm d j ⟨n,A⟩) ∂graph d n)
      atTop (𝓝 (Complex.exp (-(∑ j ∈ range L, t j^2*(1/d)^(j+1))/2 : ℝ))) := by
  let p := fun n => edgeProb d.toNNReal n
  let b := fun j => t j/d^(j+1)
  let x := fun w : Σ n, Sample n => ∑ j ∈ range L, t j*walkTerm d j w
  let y := fun w : Σ n, Sample n => PathWave.combination (p w.1) b L w.2
  have d0 : 0 < d := by linarith
  have e (j : ℕ) : b j^2*d^(j+1) = t j^2*(1/d)^(j+1) := by
    rw [one_div, inv_pow]; unfold b; field_simp
  have a := PathWave.char_limit hd (edgeProb_degree d0) b L
  simp only [e] at a
  have close : Tendsto (fun w => x w-y w) (sparse d) (𝓝 0) := by
    have h := tendsto_finsetSum (range L) (fun j _ => (PathCoupling.simple_near_walk d0 j).const_mul (t j))
    simp only [mul_zero, sum_const_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_pos d] with w hw
    unfold x y PathWave.combination
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have eq : b j/√w.1 = t j * PathCoupling.scale d w.1 j := by
      unfold b PathCoupling.scale
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [eq, mul_sub, PathCoupling.coeff, mul_assoc]
  have bnd (w) : |‖osc (x w-y w)-1‖| ≤ 2 := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by rw [osc,Complex.norm_exp_ofReal_mul_I,norm_one]; norm_num)
  have c : Tendsto (fun w => ‖osc (x w-y w)-1‖) (sparse d) (𝓝 0) := by
    have a := ((show Continuous (fun z => ‖osc z-1‖) by unfold osc; fun_prop).tendsto 0).comp close
    rw [show ‖osc 0-1‖ = 0 by simp [osc]] at a
    exact a
  have err : Tendsto (fun n => (∫ A, osc (x ⟨n,A⟩) ∂graph d n) -
      ∫ A, osc (y ⟨n,A⟩) ∂graph d n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (mean_of_probability bnd c)
    rw [← FiniteMean.sub]
    refine FiniteMean.norm_le fun A => ?_
    have eq (a b) : osc a - osc b = (osc (a-b)-1)*osc b := by
      unfold osc
      rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
      congr 2
      ring
    rw [eq, norm_mul, show ‖osc _‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  have res := err.add a
  rw [zero_add] at res
  exact res.congr fun n => sub_add_cancel _ _

/-- Every joint subsequential limit has independent Gaussian increments. -/
theorem waves (h : WalkLimit d φ μ) : Waves d μ := by
  intro t L
  let f : WalkVector →ᵇ ℂ := .ofNormedAddCommGroup
    (fun x => osc (∑ j ∈ range L, t j*X j x)) (by unfold osc; fun_prop)
      1 (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have a := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h.conv f
  have b := (wave_transfer h.degree t L).comp h.mono.tendsto_atTop
  exact tendsto_nhds_unique a (b.congr fun i =>
    (integral_map Measurable.of_discrete.aemeasurable f.continuous.aestronglyMeasurable).symm)

/-- The full sequence converges to every one of its subsequential limits. -/
theorem full (h : WalkLimit d φ μ) : WalkLimit d id μ := by
  refine ⟨h.degree, strictMono_id, ?_⟩
  intro s hs
  by_contra bad
  obtain ⟨a, ma, ha⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨ν,b,_,hb⟩ := subseq h.degree ma
  have eq := unique hb h ((product_of_waves h.degree hb.waves).trans (product_of_waves h.degree h.waves).symm)
  subst ν
  obtain ⟨i,hi⟩ := (hb.conv.eventually hs).exists
  exact ha (b i) hi

/-- The limiting law exists without passage to a subsequence. -/
theorem exists_full (hd : 1 < d) : ∃ μ, WalkLimit d id μ := by
  obtain ⟨μ,_,_,h⟩ := subseq hd strictMono_id
  exact ⟨μ,h.full⟩

/-- Independence and the exact variances in the same probability space as P. -/
theorem increments (h : WalkLimit d φ μ) :
    iIndepFun X (μ : Measure WalkVector) ∧ ∀ i, (μ : Measure WalkVector).map (X i) = normal d i := by
  have m := product_of_waves h.degree h.waves
  have a (i) : (μ : Measure WalkVector).map (X i) = normal d i := by
    rw [show X i = (fun x : ℕ → ℝ => x i) ∘ Prod.snd from rfl, ← Measure.map_map (measurable_pi_apply i)
      measurable_snd, m, Measure.infinitePi_map_eval]
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (continuous_X i).measurable)).2 ?_, a⟩
  simp only [a]
  exact m

end SparseEdge.Perron.WalkLimit
