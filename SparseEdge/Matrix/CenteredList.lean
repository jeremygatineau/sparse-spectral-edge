module

public import SparseEdge.Matrix.Lists
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Linear and quadratic forms in one centred list

Deleting a vertex of the sparse matrix leaves two lists of independent Bernoulli entries: the row and the
column of that vertex. This file computes the moments of the forms in one such list `x` that enter the
Schur complement.

* `lin d p a x = ∑ i, xᵢ aᵢ` has mean zero and second moment `bitVar * ∑ aᵢ²`; `withLoop` is the complex
  version with an extra coefficient for the loop at the vertex.
* `quadratic d p W η x = η + ∑ i j, xᵢ xⱼ Wᵢⱼ` splits into its mean, a linear form in the diagonal of `W`
  and the off-diagonal part `cross`, which are orthogonal (`quadratic_expand`, `quadratic_second`).

If `W` is a block of the imaginary part of a resolvent (`imagBlock`), the Ward identity bounds the sum of all squared
entries by the trace (`imagBlock_frobenius`). So the off-diagonal part `cross` is small (`cross_bound`).

The parameter `p` is a probability and `d` the degree used for the scaling `(b-p)/√d`. They need not
satisfy `p = d/(n+1)` until the coefficients are compared with the trace of the whole matrix. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace SparseEdge.Green.Micro
open SingularValues Resolvent

variable {n : ℕ} (d : ℝ≥0) (p : unitInterval)

/-! ### One entry and one list -/

/-- A centred entry `(b-p)/√d`. -/
def centerBit (b : Bool) : ℝ := ((if b then 1 else 0) - p.val) / Real.sqrt d

/-- The variance of a centred entry. -/
def bitVar : ℝ := p.val * (1 - p.val) / (d : ℝ)

/-- The slope in `centerBit² = bitVar + bitSlope * centerBit`. -/
def bitSlope : ℝ := (1 - 2*p.val) / Real.sqrt d

/-- The variance is nonnegative. -/
lemma bitVar_nonneg : 0 ≤ bitVar d p :=
  div_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) d.property

lemma centerBit_sq (b : Bool) : centerBit d p b ^ 2 = bitVar d p + bitSlope d p * centerBit d p b := by
  unfold centerBit bitVar bitSlope
  rw [div_pow, div_mul_div_comm, ← sq, Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity), ← add_div]
  cases b <;> simp <;> ring

/-- An entry is centred. -/
lemma centerBit_mean : ∫ b, centerBit d p b ∂bernoulliMeasure true false p = 0 := by
  simp [integral_bernoulliMeasure, centerBit]
  ring

/-- The second moment of an entry. -/
lemma centerBit_second : ∫ b, centerBit d p b ^ 2 ∂bernoulliMeasure true false p = bitVar d p := by
  mean_simp [centerBit_sq, centerBit_mean]
  simp

/-- The centred coordinates of a list. -/
def coord (i : Fin n) (x : Fin n → Bool) := centerBit d p (x i)

/-- A centred coordinate is orthogonal to every function of the other coordinates. -/
private lemma coord_free (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (h : ∀ x b, f (Function.update x i b) = f x) : ∫ x, coord d p i x * f x ∂bitLaw (Fin n) p = 0 :=
  FiniteMean.centered_mul (centerBit_mean d p) h

/-- A coordinate is centred. -/
lemma coord_mean (i : Fin n) : ∫ x, coord d p i x ∂bitLaw (Fin n) p = 0 := by
  simpa using coord_free d p i (fun _ => 1) fun _ _ => rfl

lemma coord_pair (i j : Fin n) :
    ∫ x, coord d p i x * coord d p j x ∂bitLaw (Fin n) p = if i = j then bitVar d p else 0 := by
  by_cases h : i = j
  · subst h
    simp only [← sq, coord, centerBit_sq]
    mean_simp
    simp [← coord.eq_1, coord_mean]
  · exact (coord_free d p i _ fun x b => by simp [coord, Ne.symm h]).trans (ite_eq_right h).symm

/-- The linear form of a list. -/
def lin (a : Fin n → ℝ) (x : Fin n → Bool) := ∑ i, coord d p i x * a i

/-- The linear form is centred. -/
lemma lin_mean (a : Fin n → ℝ) : ∫ x, lin d p a x ∂bitLaw (Fin n) p = 0 := by
  mean_simp [lin, coord_mean, zero_mul, sum_const_zero]

/-- The second moment of the linear form. -/
lemma lin_second (a : Fin n → ℝ) :
    ∫ x, lin d p a x ^ 2 ∂bitLaw (Fin n) p = bitVar d p * ∑ i, a i ^ 2 := by
  have eq (i j) (x : Fin n → Bool) := mul_mul_mul_comm (coord d p i x) (a i) (coord d p j x) (a j)
  mean_simp [lin, sq, sum_mul, mul_sum, eq, coord_pair]
  simp

/-! ### The loop together with a list -/

/-- The law of the loop and the list read with it. -/
def fresh (n : ℕ) (p : unitInterval) := (bernoulliMeasure true false p).prod (bitLaw (Fin n) p)

instance : IsProbabilityMeasure (fresh n p) := by unfold fresh; infer_instance

/-- Complex linear form with a separate coefficient for the loop. -/
def withLoop (c : ℂ) (a : Fin n → ℂ) (x : Bool × (Fin n → Bool)) :=
  (centerBit d p x.1 : ℂ) * c + ∑ i, (coord d p i x.2 : ℂ) * a i

/-- The linear form with the loop is centred. -/
lemma withLoop_mean (c : ℂ) (a : Fin n → ℂ) : ∫ x, withLoop d p c a x ∂fresh n p = 0 := by
  rw [fresh, integral_prod _ Integrable.of_finite]
  simp only [withLoop, FiniteMean.add, FiniteMean.sum, integral_mul_const, integral_complex_ofReal,
    coord_mean, centerBit_mean, integral_const, probReal_univ, one_smul]
  simp

/-- The second moment of the linear form with the loop. -/
theorem withLoop_second (c : ℂ) (a : Fin n → ℂ) :
    ∫ x, ‖withLoop d p c a x‖ ^ 2 ∂fresh n p = bitVar d p * (‖c‖^2 + ∑ i, ‖a i‖ ^ 2) := by
  have norm (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have real (c : ℝ) (a : Fin n → ℝ) : ∫ x, (centerBit d p x.1 * c + lin d p a x.2) ^ 2 ∂fresh n p =
      bitVar d p * (c^2 + ∑ i, a i ^ 2) := by
    rw [fresh, integral_prod _ Integrable.of_finite]
    simp only [add_sq, mul_pow]
    mean_simp [lin_mean, lin_second, centerBit_second]
    ring
  have eq (x : Bool × (Fin n → Bool)) : ‖withLoop d p c a x‖ ^ 2 =
      (centerBit d p x.1 * c.re + lin d p (fun i => (a i).re) x.2) ^ 2 +
      (centerBit d p x.1 * c.im + lin d p (fun i => (a i).im) x.2) ^ 2 := by
    simp [norm, withLoop, lin, Complex.re_sum, Complex.im_sum]
  mean_simp [eq, real]
  simp only [norm, sum_add_distrib]
  ring

/-! ### Quadratic forms -/

private lemma coord_four (i j k l : Fin n) (hij : i ≠ j) :
    ∫ x, coord d p i x * coord d p j x * (coord d p k x * coord d p l x) ∂bitLaw (Fin n) p =
      (if k = i ∧ l = j then bitVar d p ^ 2 else 0) + (if k = j ∧ l = i then bitVar d p ^ 2 else 0) := by
  have sq (i : Fin n) (x) : coord d p i x * coord d p i x = bitVar d p + bitSlope d p * coord d p i x :=
    (pow_two _).symm.trans (centerBit_sq d p (x i))
  have same : ∫ x, coord d p i x * coord d p i x * (coord d p j x * coord d p j x) ∂bitLaw (Fin n) p =
      bitVar d p ^ 2 := by
    simp only [sq, add_mul, mul_add, mul_mul_mul_comm (bitSlope d p), mul_left_comm (bitVar d p), mul_assoc]
    mean_simp
    simp [coord_mean, coord_pair, hij, pow_two]
  have free (i j k l : Fin n) (hj : i ≠ j) (hk : i ≠ k) (hl : i ≠ l) :
      ∫ x, coord d p i x * (coord d p j x * (coord d p k x * coord d p l x)) ∂bitLaw (Fin n) p = 0 :=
    coord_free d p i _ fun x b => by simp [coord, hj.symm, hk.symm, hl.symm]
  by_cases hi : i = k ∨ i = l
  · by_cases hj : j = k ∨ j = l
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        try exact absurd rfl hij
      all_goals simp only [hij, hij.symm, and_self, ite_true, ite_false, add_zero, zero_add, ← same]
      all_goals exact integral_congr_ae (ae_of_all _ fun x => by ring)
    · push Not at hj
      simp_rw [mul_comm (coord d p i _), mul_assoc]
      simp [free, hij.symm, hj, hj.1.symm, hj.2.symm]
  · push Not at hi
    simp_rw [mul_assoc]
    simp [free, hij, hi, hi.1.symm, hi.2.symm]

variable (W : Matrix (Fin n) (Fin n) ℝ)

/-- The matrix `W` with its diagonal set to zero. -/
def hollow (i j : Fin n) := if i = j then 0 else W i j

/-- The off-diagonal part of the quadratic form. -/
def cross (x : Fin n → Bool) := ∑ i, ∑ j, coord d p i x * coord d p j x * hollow W i j

/-- The off-diagonal part is centred. -/
lemma cross_mean : ∫ x, cross d p W x ∂bitLaw (Fin n) p = 0 := by
  mean_simp [cross, coord_pair]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by by_cases h : i = j <;> simp [h, hollow]

/-- The off-diagonal part is orthogonal to every linear form. -/
lemma lin_cross (a : Fin n → ℝ) : ∫ x, lin d p a x * cross d p W x ∂bitLaw (Fin n) p = 0 := by
  simp only [lin, cross, sum_mul, mul_sum]
  mean_simp
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  by_cases h : i = j
  · simp [h, hollow]
  have free (i j : Fin n) (h : i ≠ j) (hk : i ≠ k) (c : ℝ) :
      ∫ x, coord d p i x * (coord d p j x * coord d p k x * c) ∂bitLaw (Fin n) p = 0 :=
    coord_free d p i _ fun x b => by simp [coord, h.symm, hk.symm]
  by_cases hk : i = k
  · exact Eq.trans (by congr 1; ext x; ring)
      (free j i (Ne.symm h) (fun e => h (hk.trans e.symm)) (a k * hollow W i j))
  · exact Eq.trans (by congr 1; ext x; ring) (free i j h hk (a k * hollow W i j))

/-- Only the two pairings `(i,j)` and `(j,i)` contribute to the second moment. -/
private lemma cross_second : ∫ x, cross d p W x ^ 2 ∂bitLaw (Fin n) p =
    bitVar d p ^ 2 * ∑ i, ∑ j, hollow W i j * (hollow W i j + hollow W j i) := by
  have pair (i j : Fin n) (hij : i ≠ j) : ∫ x, coord d p i x * coord d p j x * cross d p W x ∂bitLaw (Fin n) p =
      bitVar d p ^ 2 * (hollow W i j + hollow W j i) := by
    have eq (k l) (x : Fin n → Bool) :=
      (mul_assoc (coord d p i x * coord d p j x) (coord d p k x * coord d p l x) (hollow W k l)).symm
    mean_simp [cross, mul_sum, eq, coord_four d p i j _ _ hij]
    simp [add_mul, sum_add_distrib, ite_and, mul_add]
  have eq (x) : cross d p W x ^ 2 =
      ∑ i, ∑ j, (coord d p i x * coord d p j x * cross d p W x) * hollow W i j := by
    simp only [mul_right_comm (_ * _) (cross d p W x), ← sum_mul, sq]; rfl
  mean_simp [eq]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h, hollow]
  · rw [pair i j h]; ring

/-- The second moment of the off-diagonal part is bounded by the Frobenius norm. -/
theorem cross_bound : ∫ x, cross d p W x ^ 2 ∂bitLaw (Fin n) p ≤
    2 * bitVar d p ^ 2 * ∑ i, ∑ j, W i j ^ 2 := by
  rw [cross_second, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have term (i j : Fin n) : hollow W i j * (hollow W i j + hollow W j i) ≤ (3*W i j^2+W j i^2)/2 := by
    by_cases h : i = j
    · simp only [h, hollow, ite_true, zero_mul]; positivity
    · simp only [hollow, ite_eq_right h, ite_eq_right (Ne.symm h)]
      linarith only [sq_nonneg (W i j - W j i)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans (le_of_eq ?_)
  simp only [← sum_div, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun i j => W j i ^ 2)]
  ring

variable (η : ℝ)

/-- The quadratic form of a list, with the width `η` added. -/
def quadratic (x : Fin n → Bool) := η + ∑ i, ∑ j, coord d p i x * coord d p j x * W i j

/-- The mean of the quadratic form. -/
def quadMean := η + bitVar d p * ∑ i, W i i

/-- The quadratic form is its mean plus a linear form in the diagonal plus the off-diagonal part. -/
lemma quadratic_expand (x : Fin n → Bool) :
    quadratic d p W η x = quadMean d p W η +
      bitSlope d p * lin d p W.diag x + cross d p W x := by
  have term (i j : Fin n) : coord d p i x * coord d p j x * W i j =
      (if i = j then coord d p i x ^ 2 * W i i else 0) + coord d p i x * coord d p j x * hollow W i j := by
    by_cases h : i = j <;> simp [h, hollow, sq]
  simp only [quadratic, term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  simp only [sum_add_distrib, coord, centerBit_sq, add_mul, mul_assoc, quadMean, lin, Matrix.diag_apply,
    cross, mul_sum]
  ring

/-- The mean of the quadratic form. -/
theorem quadratic_mean : ∫ x, quadratic d p W η x ∂bitLaw (Fin n) p = quadMean d p W η := by
  mean_simp [quadratic_expand, lin_mean, cross_mean]
  ring

/-- The three parts of the quadratic form are orthogonal. -/
theorem quadratic_second :
    ∫ x, quadratic d p W η x ^ 2 ∂bitLaw (Fin n) p = quadMean d p W η ^ 2 +
      bitVar d p * bitSlope d p ^ 2 * (∑ i, W i i ^ 2) +
      ∫ x, cross d p W x ^ 2 ∂bitLaw (Fin n) p := by
  have eq (a b c e : ℝ) : (a + b*c + e)^2 =
      a^2 + b^2*c^2 + e^2 + (2*a*b)*c + (2*a)*e + (2*b)*(c*e) := by ring
  mean_simp [quadratic_expand, eq, lin_mean, cross_mean, lin_cross, lin_second, Matrix.diag_apply]
  ring

/-- The third-order term of an entry in terms of the edge probability. -/
lemma bitVar_slope :
    bitVar d p * bitSlope d p ^ 2 = p.val*(1-p.val)*(1-2*p.val)^2/(d:ℝ)^2 := by
  rw [bitSlope, div_pow, Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity), bitVar, div_mul_div_comm, sq (d:ℝ)]

/-! ### Blocks of a resolvent -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {η}

/-- The imaginary part of one block of the resolvent of `H` at width `η`. -/
def imagBlock (H : Matrix ι ι ℂ) (η : ℝ) (u : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (G H η (u i) (u j)).im

/-- The diagonal of a resolvent block is nonnegative. -/
lemma imagBlock_trace (h : H.IsHermitian) (he : 0 < η) (u : Fin n → ι) :
    0 ≤ ∑ i, imagBlock H η u i i :=
  sum_nonneg fun i _ => (diagonal_pos h he (u i)).le

/-- The Ward identity bounds the Frobenius norm of a block by its trace. -/
lemma imagBlock_frobenius (h : H.IsHermitian) (he : 0 < η)
    {u : Fin n → ι} (hu : Function.Injective u) :
    let W := imagBlock H η u
    η * (∑ i, ∑ j, W i j ^ 2) ≤ ∑ i, W i i := by
  intro W
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  change _ ≤ (G H η (u i) (u i)).im
  rw [← (ward h he _).2]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_injOn u hu.injOn (subset_univ _)
    (fun j _ => sq_le_sq.mpr ((Complex.abs_im_le_norm _).trans (le_abs_self _)))
    fun _ _ _ => sq_nonneg _) he.le

end SparseEdge.Green.Micro
