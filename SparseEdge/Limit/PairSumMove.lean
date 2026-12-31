module

public import SparseEdge.Limit.PairSumUniform
public import SparseEdge.Tools.InProbability

@[expose] public section


open MeasureTheory Set Matrix Metric Filter Topology
open scoped ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {n k : ℕ} {R : ℝ} {f : ℂ × ℂ × ℂ → ℝ} {u b h : ℂ}

private lemma pair_bound {a d : PairParam} (A : WindowPencil)
    (ha : ∀ x, R < ‖x‖ → f (pairMap a x) = 0)
    (hd : ∀ x, R < ‖x‖ → f (pairMap d x) = 0)
    {ε : ℝ} (he : 0 < ε)
    (close : ∀ x : PairParam, ‖x‖ ≤ R → |f (pairMap a x)-f (pairMap d x)| < ε) :
    |pairs f a.1 a.2.1 a.2.2 A - pairs f d.1 d.2.1 d.2.2 A| ≤ (diskSize R A:ℝ)^2*ε := by
  have out (x y z : ℂ) (h : R < ‖x‖ ∨ R < ‖y‖) : R < ‖(x,y,z)‖ :=
    h.elim (fun e => lt_max_of_lt_left e) (fun e => lt_max_of_lt_right (lt_max_of_lt_left e))
  let w := diskList R A (diskSize R A)
  have e := diskList_eq R A
  rw [pairs_inside A w e (fun x y z h => ha _ (out x y z h)),
      pairs_inside A w e (fun x y z h => hd _ (out x y z h)), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (diskSize R A), ∑ _j : Fin (diskSize R A), ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      let x := (w i,w j,A.mark (w i) (w j))
      change |f (pairMap a x)-f (pairMap d x)| ≤ ε
      rcases le_or_gt ‖x‖ R with le|gt
      · exact (close x le).le
      rw [ha x gt,hd x gt,sub_zero,abs_zero]
      exact he.le
    _ = _ := by simp [sq,mul_assoc]

/-- One disk controls all sufficiently small perturbations, uniformly in
the dimension and all marks. Only its root count needs to be tight. -/
theorem pairs_stable (cf : Continuous f) (hf : HasCompactSupport f) (hu : u ≠ 0) (hh : h ≠ 0) (b : ℂ) :
    ∃ R > 0, ∀ C : ℝ, ∀ ε > 0, ∀ᶠ a in 𝓝 (u,b,h), ∀ A : WindowPencil, (diskSize R A:ℝ) ≤ C →
      |pairs f a.1 a.2.1 a.2.2 A - pairs f u b h A| < ε := by
  obtain ⟨R,r,hR⟩ := pair_support hf hu hh b
  refine ⟨R,r,fun C ε he => ?_⟩
  have pos : 0 < ε/(C^2+1) := by positivity
  filter_upwards [hR,pair_uniform cf (u,b,h) R pos] with a ha close A hA
  refine (pair_bound A ha hR.self_of_nhds pos close).trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2) he.le]

theorem pairs_move {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : ∀ n, Ω n → WindowPencil}
    (cf : Continuous f) (hf : HasCompactSupport f) (hu : u ≠ 0) (hh : h ≠ 0)
    (tight : ∀ R > 0, BoundedInLaw P fun n ω => (diskSize R (A n ω):ℝ))
    {a : (Σ n, Ω n) → PairParam} (lim : Tendsto a (inProbability P atTop) (𝓝 (u,b,h))) :
    Tendsto (fun x : Σ n, Ω n => pairs f (a x).1 (a x).2.1 (a x).2.2 (A x.1 x.2) -
      pairs f u b h (A x.1 x.2)) (inProbability P atTop) (𝓝 0) := by
  obtain ⟨R,r,H⟩ := pairs_stable cf hf hu hh b
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr ?_
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨C,hC⟩ := tight R r (δ/3) (by positivity)
  have t := eventually_inProbability.mp (lim.eventually (H C ε he))
  filter_upwards [hC,t.eventually_lt_const (by positivity : 0 < δ/3)] with n c d
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt c d).trans (by linarith)))
  intro ω bad
  by_contra e
  obtain ⟨x,y⟩ := not_or.mp e
  apply bad
  rw [Real.dist_eq,sub_zero]
  exact not_not.mp y _ ((le_abs_self _).trans (not_lt.mp x))
end SparseEdge.Limit.WindowPencil
