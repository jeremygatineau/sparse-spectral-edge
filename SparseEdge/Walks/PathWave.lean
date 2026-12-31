module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SparseEdge.Entrance.Character
public import SparseEdge.Walks.Moment
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A characteristic function estimate with local dependence

Remove all summands meeting a path, then all summands meeting a pair
of paths. Only connected triples enter the error of the Gaussian equation. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace SparseEdge.Walks.PathWave

def wave (y x : ℝ) : ℂ := Complex.exp ((y*x : ℝ)*Complex.I)

private lemma step (y x a : ℝ) : wave y (x-a) = wave y x * wave y (-a) := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma lip {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (x a : ℝ) :
    ‖wave y x - wave y (x-a)‖ ≤ |a| := by
  rw [step, ← mul_one_sub, norm_mul, show ‖wave y x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
    norm_sub_rev, wave, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hy.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hy.2

private lemma expansion {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (x a : ℝ) :
    ‖wave y x - wave y (x-a) - Complex.I*y*a*wave y x‖ ≤ 3*(|a| *|a|) := by
  let z := ((y*(-a) : ℝ) : ℂ)*Complex.I
  have nz : ‖z‖ ≤ |a| := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hy.2
  rw [step, show wave y x - wave y x * wave y (-a) - Complex.I*y*a*wave y x =
    -(wave y x * (Complex.exp z - 1 - z)) by unfold wave z; push_cast; ring,
    norm_neg, norm_mul, show ‖wave y x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith [norm_nonneg z])
  · have e : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    exact (norm_sub_le _ _).trans (by nlinarith [norm_sub_le (Complex.exp z) 1, norm_one (α := ℂ)])

variable {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ}
  {N : ι → Finset ι} {D : ι → ι → Finset ι} {B : ι → ι → ι → ℝ}

def total (s : Finset ι) (X : ι → Ω → ℝ) (w : Ω) := ∑ i ∈ s, X i w

private lemma replace_pair {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (U : Ω → ℝ)
    (A : Ω → ℝ) (t : Finset ι) (b : ι → ℝ)
    (ind : (∫ w, (A w : ℂ)*wave y (U w-total t X w) ∂P) =
      (∫ w, A w ∂P : ℝ)*∫ w, wave y (U w-total t X w) ∂P)
    (tr : ∀ i ∈ t, ∫ w, |A w| *|X i w| ∂P ≤ b i)
    (pr : ∀ i ∈ t, |∫ w, A w ∂P| *(∫ w, |X i w| ∂P) ≤ b i) :
    ‖(∫ w, (A w : ℂ)*wave y (U w) ∂P) - (∫ w, A w ∂P : ℝ)*∫ w, wave y (U w) ∂P‖ ≤
      ∑ i ∈ t, 2*b i := by
  have aux (f : Ω → ℝ) (h : ∀ i ∈ t, ∫ w, |f w| *|X i w| ∂P ≤ b i) :
      ‖(∫ w, (f w : ℂ)*wave y (U w) ∂P) -
        ∫ w, (f w : ℂ)*wave y (U w-total t X w) ∂P‖ ≤ ∑ i ∈ t, b i := by
    rw [← FiniteMean.sub]
    refine (FiniteMean.norm_le (g := fun w => ∑ i ∈ t, |f w| *|X i w|) fun w => ?_).trans ?_
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_sum]
      exact mul_le_mul_of_nonneg_left ((lip hy _ _).trans (abs_sum_le_sum_abs _ _)) (abs_nonneg _)
    · rw [FiniteMean.sum]; exact sum_le_sum h
  have q := aux (fun _ => ∫ w, A w ∂P) fun i hi => by rw [integral_const_mul]; exact pr i hi
  simp only [integral_const_mul] at q
  rw [← mul_sum, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (aux A tr) (by rw [ind, norm_sub_rev]; exact q))

/-- The local Gaussian equation. The two factorizations are only needed
for a single wave, and the bound may depend on all three indices. -/
theorem estimate {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (inc : ∀ i ∈ s, ∀ j ∈ N i, N i ⊆ D i j)
    (one : ∀ i ∈ s, (∫ w, (X i w : ℂ)*wave y (total s X w-total (N i) X w) ∂P) = 0)
    (two : ∀ i ∈ s, ∀ j ∈ N i,
      (∫ w, ((X i w*X j w : ℝ) : ℂ)*wave y (total s X w-total (D i j) X w) ∂P) =
        (∫ w, X i w*X j w ∂P : ℝ)*∫ w, wave y (total s X w-total (D i j) X w) ∂P)
    (tr : ∀ i ∈ s, ∀ j ∈ N i, ∀ k ∈ D i j, ∫ w, |X i w*X j w| *|X k w| ∂P ≤ B i j k)
    (pr : ∀ i ∈ s, ∀ j ∈ N i, ∀ k ∈ D i j, |∫ w, X i w*X j w ∂P| *(∫ w, |X k w| ∂P) ≤ B i j k) :
    ‖(∫ w, (total s X w : ℂ)*wave y (total s X w) ∂P) -
      Complex.I*((∑ i ∈ s, ∑ j ∈ N i, ∫ w, X i w*X j w ∂P)*y : ℝ)*
        ∫ w, wave y (total s X w) ∂P‖ ≤
      ∑ i ∈ s, ∑ j ∈ N i, ∑ k ∈ D i j, 5*B i j k := by
  let U := total s X
  let f := fun w => wave y (U w)
  let q := Complex.I*(y:ℂ)
  have nq : ‖q‖ ≤ 1 := by simpa [q, abs_of_nonneg hy.1] using hy.2
  have each (i) (hi : i ∈ s) :
      ‖(∫ w, (X i w : ℂ)*f w ∂P) -
        ∑ j ∈ N i, q*((∫ w, X i w*X j w ∂P : ℝ)*(∫ w, f w ∂P))‖ ≤
      ∑ j ∈ N i, ∑ k ∈ D i j, 5*B i j k := by
    let a := total (N i) X
    let c := fun w => (X i w : ℂ)*(f w-wave y (U w-a w)-q*(a w:ℂ)*f w)
    have ce : ‖∫ w, c w ∂P‖ ≤ ∑ j ∈ N i, ∑ k ∈ D i j, 3*B i j k := by
      have cc (w) : ‖c w‖ ≤ ∑ j ∈ N i, ∑ k ∈ N i, 3*(|X i w*X j w| *|X k w|) := by
        unfold c
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (expansion hy (U w) (a w)) (abs_nonneg _)).trans ?_
        have b : |a w| ≤ ∑ j ∈ N i, |X j w| := abs_sum_le_sum_abs _ _
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_self_le_mul_self
          (abs_nonneg _) b) (by norm_num : (0:ℝ) ≤ 3)) (abs_nonneg (X i w))).trans_eq ?_
        simp only [abs_mul, ← mul_sum, ← sum_mul]
        ring
      refine (FiniteMean.norm_le cc).trans ?_
      mean_simp
      refine sum_le_sum fun j hj => (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (tr i hi j hj k (inc i hi j hj hk)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (inc i hi j hj) fun k hk _ =>
        mul_nonneg (by norm_num) ((integral_nonneg fun _ => by positivity).trans (tr i hi j hj k hk))
    have e : (∫ w, c w ∂P) = (∫ w, (X i w : ℂ)*f w ∂P) -
        ∑ j ∈ N i, q*(∫ w, ((X i w*X j w : ℝ) : ℂ)*f w ∂P) := by
      have z := one i hi
      change (∫ w, (X i w : ℂ)*wave y (U w-a w) ∂P) = 0 at z
      simp only [c, mul_sub, FiniteMean.sub, z, sub_zero, ← integral_const_mul, ← FiniteMean.sum]
      congr 1
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [a, total, Complex.ofReal_sum, Complex.ofReal_mul, ← mul_sum, ← sum_mul]
      ring
    rw [e] at ce
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (d := ∑ j ∈ N i, ∑ k ∈ D i j, 2*B i j k) ce ?_).trans_eq ?_)
    · rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) nq).trans ?_
      exact replace_pair hy U (fun w => X i w*X j w) _ (B i j) (two i hi j hj)
        (tr i hi j hj) (pr i hi j hj)
    · simp only [← mul_sum]; ring
  have t := sum_le_sum each
  refine le_trans ?_ t
  refine le_trans ?_ (norm_sum_le _ _)
  rw [sum_sub_distrib, ← FiniteMean.sum]
  simp only [← sum_mul, ← mul_sum, ← Complex.ofReal_sum, q, Complex.ofReal_mul, f, U]
  unfold total
  push_cast
  ring_nf; exact le_rfl

end SparseEdge.Walks.PathWave
