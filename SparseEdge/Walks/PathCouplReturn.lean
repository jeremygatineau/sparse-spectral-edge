module

public import SparseEdge.Walks.PathCoupling
public import SparseEdge.Walks.Growth
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Removing paths which revisit a vertex -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues

variable {d : ℝ}

lemma vanish {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : (Σ n, Ω n) → ℝ} (h : Tendsto (fun n => ∫ w, (f ⟨n,w⟩)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto f (inProbability P atTop) (𝓝 0) := by
  have a := tendsto_of_mean (P := P) (f := fun x => f x ^ 2) (fun _ => sq_nonneg _) h
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using a.sqrt

lemma returning_vanish (hd : 0 < d) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d)) (j : ℕ) :
    Tendsto (fun x : Σ n, Sample n => scale d x.1 j * returning (p x.1) (j+1) x.2)
      (inProbability (fun n => bernoulliMatrix n (p n)) atTop) (𝓝 0) := by
  let C := 2*(d+1)
  let K := C^(2*(j+1))*(2*(j+1:ℕ)+3)^(2*(j+1)+2)
  apply vanish
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_
    (tendsto_const_nhds (x := K/(d^(j+1))^2) |>.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hp.eventually_le_const (lt_add_one d)] with n hn h
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 2*(p n:ℝ) ≤ C/n := by rw [le_div_iff₀ n0]; unfold C; linarith
  have b := returning_second_moment (show 1 ≤ C by unfold C; linarith) (p n) h2 hn (j+1)
  simp only [mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg (scale d n j))).trans_eq ?_
  unfold K scale
  rw [div_pow, Real.sq_sqrt n0.le]
  field_simp

lemma simple_near_walk (hd : 0 < d) (j : ℕ) :
    Tendsto (fun x : Σ n, Sample n => walkTerm d j x - coeff d (edgeProb d.toNNReal x.1) j x.2)
      (sparse d) (𝓝 0) := by
  refine (returning_vanish hd (edgeProb_degree hd) j).congr' ?_
  filter_upwards [tendsto_index.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop d)] with x hx
  simp only [walkTerm, walkMean, total_split, coeff, scale, edgeProb_eq hd hx]
  ring

end SparseEdge.Walks.PathCoupling
