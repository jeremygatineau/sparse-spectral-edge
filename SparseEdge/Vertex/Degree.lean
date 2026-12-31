module

public import SparseEdge.Exploration.FreshBits
public import SparseEdge.Tools.Subpower
public import SparseEdge.Vertex.Spectral
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Degrees of the lists of a vertex

A list of a vertex is a sequence of independent bits. Its degree is the number of ones. Two facts turn a bound for
the diagonal of a resolvent into a bound for the quadratic forms at the vertex:

* the degree has an exponential tail (`listDeg_tail`), so it is at most ⌈log n⌉² for all purposes (`degree_cap`);
* a positive kernel with diagonal at most c, at a vector v, is at most c(∑|vᵢ|)² (`form_cap`).

The kernels are the diagonal blocks of the imaginary part of a resolvent (`imagBlock_form`). -/
noncomputable section
open Matrix MeasureTheory Finset Filter
namespace SparseEdge.MicroLaw.Balance.Site.Data
open ProbabilityTheory Drift SingularValues Green Green.Micro
variable {n : ℕ}

/-- The number of ones in a list. -/
def listDeg (y : Fin n → Bool) : ℝ := ∑ j, if y j then (1:ℝ) else 0

/-- The degree of a list is nonnegative. -/
lemma listDeg_nonneg (y : Fin n → Bool) : 0 ≤ listDeg y := sum_nonneg fun _ _ => by split <;> norm_num

/-- The degree of a list has an exponential tail. -/
lemma listDeg_tail {p : unitInterval} {d : ℝ} (hp : n*p.val ≤ d) (l : ℝ) :
    ∫ y, (if l < listDeg y then (1:ℝ) else 0) ∂bitLaw (Fin n) p ≤ Real.exp (2*d-l) := by
  have e : (fun y : Fin n → Bool => if l < listDeg y then (1:ℝ) else 0) = {y | l < listDeg y}.indicator 1 := by
    funext y; simp [Set.indicator_apply]
  rw [e, integral_indicator_one (Set.toFinite _).measurableSet]
  refine le_trans (measureReal_mono ?_)
    (((freshBits_pi (ι := Fin n) p).count_tail univ (l-2*d)).trans_eq (by congr 1; ring))
  intro y (hy : l < listDeg y)
  simp only [Set.mem_ofPred_eq, card_univ, Fintype.card_fin]
  change _ ≤ listDeg y
  have x : Real.exp 1-1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  linarith [mul_le_mul_of_nonneg_right x (mul_nonneg (Nat.cast_nonneg n) p.2.1)]

/-- A subpolynomial function is eventually below any positive power. -/
lemma _root_.SparseEdge.Green.Micro.Subpower.eventually_le {f : ℕ → ℝ} (h : Subpower f) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, f n ≤ (n:ℝ)^b := by
  filter_upwards [(h b hb).eventually_le_const one_pos, eventually_gt_atTop 0] with n a hn
  exact (div_le_one (by positivity)).mp a

/-- At size n the degree is at most ⌈log n⌉², up to a probability below every power of 1/n. -/
lemma degree_cap (d : ℝ) (A : ℕ) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^A*(2*Real.exp (2*d-(steps n:ℝ)^2)) ≤ 1 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*|d|+1+A),
    eventually_gt_atTop 0] with n (h : _ ≤ Real.log n) hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have L1 : 1 ≤ Real.log n := by linarith [abs_nonneg d, (Nat.cast_nonneg A : (0:ℝ) ≤ A)]
  have s : Real.log n*Real.log n ≤ (steps n:ℝ)^2 := by rw [← sq]; exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2
  have e : (n:ℝ)^A = Real.exp (A*Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log np]
  calc _ ≤ (n:ℝ)^A*(Real.exp 1*Real.exp (2*d-(steps n:ℝ)^2)) := by gcongr
    _ = Real.exp (A*Real.log n+(1+(2*d-(steps n:ℝ)^2))) := by rw [e, Real.exp_add, Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [le_abs_self d, abs_nonneg d])

/-- A positive kernel with diagonal at most c, at a list v, is at most c times the squared absolute sum of v. -/
lemma form_cap (K : Matrix (Fin n) (Fin n) ℝ) (pos : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, y i*y j*K i j)
    {c : ℝ} (hc : ∀ i, K i i ≤ c) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i*v j*K i j ≤ (∑ i, |v i|)^2*c := by
  have two (i j : Fin n) (t : ℝ) : 0 ≤ K i i+t*(K i j+K j i)+t^2*K j j := by
    have q := pos (Pi.single i 1+Pi.single j t)
    simp [Pi.single_apply, add_mul, mul_add, sum_add_distrib] at q
    linarith
  have pair (i j : Fin n) : v i*v j*(K i j+K j i) ≤ |v i| * |v j| *(2*c) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    exact abs_le.2 ⟨by linarith [two i j 1, hc i, hc j], by linarith [two i j (-1), hc i, hc j]⟩
  have s : ∑ i, ∑ j, v i*v j*(K i j+K j i) = 2*∑ i, ∑ j, v i*v j*K i j := by
    have t : ∑ i, ∑ j, v i*v j*K j i = ∑ i, ∑ j, v j*v i*K i j := sum_comm
    simp only [mul_add, sum_add_distrib, t, two_mul, mul_comm (v _) (v _)]
  have t : ∑ i, ∑ j, |v i| * |v j| *(2*c) = 2*((∑ i, |v i|)^2*c) := by
    simp only [← sum_mul, sq, sum_mul_sum]; ring
  linarith [sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => pair i j]

/-- A block of the imaginary part of a resolvent is a positive kernel. -/
lemma imagBlock_form {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) {η : ℝ}
    (he : 0 < η) (u : Fin n → ι) (y : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, y i*y j*imagBlock H η u i j := by
  obtain ⟨w, w0, f⟩ := form_spectral h (spread u y)
  rw [← spread_form, (f _ he).1]
  exact sum_nonneg fun j _ => mul_nonneg (w0 j) (by positivity)

end SparseEdge.MicroLaw.Balance.Site.Data
