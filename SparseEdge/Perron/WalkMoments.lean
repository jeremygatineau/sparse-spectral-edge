module

public import SparseEdge.Walks.Fourth
public import SparseEdge.Perron.Gap
public import SparseEdge.Process.Sparse
public import Mathlib.Probability.Moments.Variance

@[expose] public section


/-! # Walk coordinates in a joint subsequential limit

Apply portmanteau to (f+t)² for every real t. A uniform second moment bound
on f then identifies its mean in the limit. For f = Xᵢ Xⱼ this uses the
fourth moments of two individual coordinates. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Perron
open Walks SingularValues MicroLaw.Process

/-- The first coordinate is the Perron fluctuation. Coordinate i of the second
factor is the centered walk term of length i+1. -/
abbrev WalkVector := ℝ × (ℕ → ℝ)

def walkVector (d : ℝ) (n : ℕ) (A : Sample n) : WalkVector :=
  (perron d A, fun i => walkTerm d i ⟨n,A⟩)

abbrev graph (d : ℝ) (n : ℕ) := bernoulliMatrix n (edgeProb d.toNNReal n)

variable {d : ℝ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure WalkVector}

/-- A subsequential joint limit of the Perron root and all centered walk terms. -/
structure WalkLimit (d : ℝ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure WalkVector) : Prop where
  degree : 1 < d
  mono : StrictMono φ
  conv : Tendsto (fun i => sparseLaw d (φ i) (walkVector d (φ i))) atTop (𝓝 μ)

namespace WalkLimit

lemma lower (h : WalkLimit d φ μ) {f : WalkVector → ℝ} (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    {a : ℕ → ℝ} {b : ℝ} (ta : Tendsto a atTop (𝓝 b))
    (bound : ∀ᶠ n in atTop, ∫ A, f (walkVector d n A) ∂graph d n ≤ a n) :
    Integrable f (μ : Measure WalkVector) ∧ ∫ x, f x ∂(μ : Measure WalkVector) ≤ b := by
  have bp : 0 ≤ b := ge_of_tendsto ta (bound.mono fun n hn => (integral_nonneg fun A => nn _).trans hn)
  have l : ∫⁻ x, .ofReal (f x) ∂(μ : Measure WalkVector) ≤ .ofReal b := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure cf nn fun G hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.conv hG).trans ?_
    refine (liminf_le_liminf ?_).trans_eq (ENNReal.tendsto_ofReal (ta.comp h.mono.tendsto_atTop)).liminf_eq
    filter_upwards [h.mono.tendsto_atTop.eventually bound] with i hi
    change ∫⁻ x, ENNReal.ofReal (f x) ∂((graph d (φ i)).map (walkVector d (φ i))) ≤ _
    rw [lintegral_map (by fun_prop) Measurable.of_discrete,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite) (.of_forall fun A => nn _)]
    exact ENNReal.ofReal_le_ofReal hi
  have it : Integrable f (μ : Measure WalkVector) :=
    ⟨cf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall nn)).2 (l.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal it (.of_forall nn)] at l
  exact ⟨it, (ENNReal.ofReal_le_ofReal_iff bp).1 l⟩

private lemma pass (h : WalkLimit d φ μ) {f : WalkVector → ℝ} (cf : Continuous f) {b B : ℝ}
    (mean : Tendsto (fun n => ∫ A, f (walkVector d n A) ∂graph d n) atTop (𝓝 b))
    (bound : ∀ᶠ n in atTop, ∫ A, f (walkVector d n A)^2 ∂graph d n ≤ B) :
    MemLp f 2 (μ : Measure WalkVector) ∧ ∫ x, f x ∂(μ : Measure WalkVector) = b := by
  have sq := (h.lower (f := fun x => f x^2) (cf.pow 2) (fun _ => sq_nonneg _) tendsto_const_nhds bound).1
  have lp := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).2 sq
  refine ⟨lp, ?_⟩
  have a (t : ℝ) : 2*t*((∫ x, f x ∂(μ : Measure WalkVector))-b) ≤ B := by
    have l := h.lower (f := fun x => f x^2+2*t*f x+t^2) (by fun_prop)
      (fun x => by nlinarith [sq_nonneg (f x+t)]) (((mean.const_mul (2*t)).const_add B).add_const (t^2))
      (bound.mono fun n hn => by mean_simp; gcongr)
    have u := l.2
    rw [integral_add (show Integrable (fun x => f x^2+2*t*f x) _ from sq.add ((lp.integrable one_le_two).const_mul _)) (integrable_const _),
      integral_add sq ((lp.integrable one_le_two).const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at u
    linarith [integral_nonneg (μ := (μ : Measure WalkVector)) fun x => sq_nonneg (f x)]
  by_contra ne
  have z := sub_ne_zero.2 ne
  have t := a ((B+1)/((∫ x, f x ∂(μ : Measure WalkVector))-b))
  rw [mul_assoc, div_mul_cancel₀ _ z] at t
  linarith [a 0]

/-- The limiting coordinate at length i+1. -/
def X (i : ℕ) (x : WalkVector) := x.2 i

@[fun_prop] lemma continuous_X (i) : Continuous (X i) := (continuous_apply i).comp continuous_snd

/-- Every walk coordinate is square integrable and centered. -/
theorem centered (h : WalkLimit d φ μ) (i : ℕ) : MemLp (X i) 2 (μ : Measure WalkVector) ∧
    ∫ x, X i x ∂(μ : Measure WalkVector) = 0 :=
  h.pass (continuous_X i) (walkTerm_centered h.degree i)
    ((walkTerm_moment (by linarith [h.degree] : 0 < d) i).eventually_le_const (lt_add_one _))

private lemma product_limit (hd : 1 < d) (i j : ℕ) :
    Tendsto (fun n => ∫ A, walkTerm d i ⟨n,A⟩*walkTerm d j ⟨n,A⟩ ∂graph d n) atTop
      (𝓝 (if i = j then (1/d)^(i+1) else 0)) := by
  have d0 : 0 < d := by linarith
  by_cases eq : i = j
  · subst j; simpa only [ite_true, sq] using walkTerm_moment d0 i
  rw [ite_eq_right eq]
  let τ := fun l : ℕ => (if i = l then (1:ℝ) else 0) + (if j = l then 1 else 0)
  let k := i+j+1
  have ik : i ∈ range k := mem_range.2 (by unfold k; omega)
  have jk : j ∈ range k := mem_range.2 (by unfold k; omega)
  have c := combination_second_moment d0 (edgeProb_degree d0) τ k
  have e (l) : τ l^2 = τ l := by unfold τ; split_ifs <;> norm_num <;> grind
  simp only [e, τ, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq, ite_eq_left ik, ite_eq_left jk] at c
  have t := ((c.sub (walkTerm_moment d0 i)).sub (walkTerm_moment d0 j)).div_const 2
  rw [add_sub_cancel_left, sub_self, zero_div] at t
  refine t.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  simp only [walkTerm, edgeProb_eq d0 hn, graph, ← FiniteMean.sub, ← integral_div]
  exact integral_congr_ae (.of_forall fun A => by ring)

/-- Diagonal second moments and all mixed moments in the joint limit. -/
theorem products (h : WalkLimit d φ μ) (i j : ℕ) :
    ∫ x, X i x*X j x ∂(μ : Measure WalkVector) = if i = j then (1/d)^(i+1) else 0 := by
  obtain ⟨C, c⟩ := walkTerm_fourth h.degree i
  obtain ⟨D, b⟩ := walkTerm_fourth h.degree j
  refine (h.pass (f := fun x => X i x*X j x) (by fun_prop) (product_limit h.degree i j) (B := C+D) ?_).2
  filter_upwards [c, b] with n hn hm
  have t (A : Sample n) : (walkTerm d i ⟨n,A⟩*walkTerm d j ⟨n,A⟩)^2 ≤
      walkTerm d i ⟨n,A⟩^4+walkTerm d j ⟨n,A⟩^4 := by
    generalize walkTerm d i ⟨n,A⟩ = a, walkTerm d j ⟨n,A⟩ = b
    nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (a*b)]
  exact (FiniteMean.mono t).trans ((FiniteMean.add _ _).trans_le (add_le_add hn hm))

/-- Distinct lengths are uncorrelated. The diagonal gives Var Xᵢ. -/
theorem cov (h : WalkLimit d φ μ) (i j : ℕ) :
    covariance (X i) (X j) (μ : Measure WalkVector) = if i = j then (1/d)^(i+1) else 0 := by
  rw [covariance_eq_sub (h.centered i).1 (h.centered j).1, (h.centered i).2, zero_mul, sub_zero]
  exact h.products i j

end WalkLimit
end SparseEdge.Perron
