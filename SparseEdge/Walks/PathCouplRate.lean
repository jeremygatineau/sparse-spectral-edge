module

public import SparseEdge.Walks.PathCouplMoment
public import SparseEdge.Walks.Growth
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A uniform bound on the mean square change under thinning -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues MicroLaw.Drift
variable {n : ℕ} {p q : unitInterval} {d s : ℝ}

private lemma powers {a b P t : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (ap : a ≤ P) (ab : a-b ≤ P*t)
    (j : ℕ) : a^(j+1)-b^(j+1) ≤ P^(j+1)*((j+1:ℕ)*t) := by
  have a0 := b0.trans ba
  have p0 := a0.trans ap
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le a b (j+1))
  rw [abs_of_nonneg (sub_nonneg.mpr ba), abs_of_nonneg a0, abs_of_nonneg b0,
    max_eq_left ba, Nat.add_sub_cancel] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _))
    (pow_le_pow_left₀ a0 ap j) (by positivity) (by exact mul_nonneg ((sub_nonneg.mpr ba).trans ab) (Nat.cast_nonneg _))).trans_eq ?_)
  ring

private lemma factor_bound (hd : 0 < d) (j : ℕ) :
    scale d n j ^ 2 * (n.descFactorial (j+2)*(d/n)^(j+1)) ≤ (1/d)^(j+1) := by
  by_cases hn : n = 0
  · simp [hn, scale]; positivity
  calc
    _ ≤ scale d n j ^ 2 * ((n:ℝ)^(j+2)*(d/n)^(j+1)) := by
      gcongr
      exact_mod_cast Nat.descFactorial_le_pow n (j+2)
    _ = _ := by
      rw [scale, div_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, pow_succ _ (j+1)]
      field_simp
      ring

private lemma change_bound (hd : 0 < d) (hp : (p:ℝ) = d/n) (h : q ≤ p)
    {t : ℝ} (ht : 0 ≤ t) (gap : (p:ℝ)-q ≤ p*t) (j : ℕ) :
    scale d n j ^ 2 * (n.descFactorial (j+2)*((p:ℝ)*(1-p))^(j+1)) -
    2*(scale d n j ^ 2 * (n.descFactorial (j+2)*((q:ℝ)*(1-p))^(j+1))) +
    scale d n j ^ 2 * (n.descFactorial (j+2)*((q:ℝ)*(1-q))^(j+1)) ≤
    2*((1/d)^(j+1)*(j+1:ℕ))*t := by
  have qp : (q:ℝ) ≤ p := h
  have p0 := p.2.1
  have q0 := q.2.1
  have p1 := p.2.2
  have q1 := q.2.2
  have b0 : 0 ≤ (q:ℝ)*(1-p) := mul_nonneg q0 (by linarith)
  have b := powers b0 (mul_le_mul_of_nonneg_right qp (by linarith))
    (mul_le_of_le_one_right p0 (by linarith)) (t := t) (by nlinarith) j
  have c := powers b0 (mul_le_mul_of_nonneg_left (sub_le_sub_left qp 1) q0)
    ((mul_le_of_le_one_right q0 (by linarith)).trans qp) (t := t) (by nlinarith) j
  have f := factor_bound (n := n) hd j
  rw [← hp] at f
  have g := mul_le_mul_of_nonneg_left (add_le_add b c)
    (show 0 ≤ scale d n j ^ 2 * n.descFactorial (j+2) by positivity)
  linarith only [g, mul_le_mul_of_nonneg_right f (show 0 ≤ (j+1:ℕ)*t by positivity)]

private lemma partial_cross (h : q ≤ p) (k : ℕ) :
    ∫ A, partialSum d p k A.1 * partialSum d q k A.2 ∂joint n p q =
      ∑ j ∈ range k, scale d n j ^ 2 * (n.descFactorial (j+2)*((q:ℝ)*(1-p))^(j+1)) := by
  have rearrange (i j : ℕ) (a b : ℝ) : scale d n i * a * (scale d n j * b) =
      scale d n i * scale d n j * (a * b) := mul_mul_mul_comm _ _ _ _
  simp only [partialSum, coeff, sum_mul_sum, rearrange]
  mean_simp
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi fun j _ h => by rw [simple_cross_ne p q h.symm, mul_zero],
    simple_cross h, sq]

def rate (d : ℝ) := ∑' j : ℕ, 2*((1/d)^(j+1)*(j+1:ℕ))

private lemma rate_sum (hd : 1 < d) :
    Summable (fun j : ℕ => 2*((1/d)^(j+1)*(j+1:ℕ))) := by
  have d0 : 0 < d := by linarith
  have r : ‖1/d‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one d0).2 hd
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 r
  have b := summable_geometric_of_norm_lt_one r
  refine (((a.add b).mul_left (2*(1/d)))).congr fun j => ?_
  simp only [pow_one, Nat.cast_add, Nat.cast_one]
  ring

/-- The same constant works for every cutoff, including all path lengths. -/
theorem partial_rate (hd : 1 < d) (hn : d ≤ n) (hs : 0 ≤ s) (k : ℕ) :
    ∫ A, (partialSum d (edgeProb d.toNNReal n) k A.1 - partialSum d (tilt d s n) k A.2)^2
      ∂joint n (edgeProb d.toNNReal n) (tilt d s n) ≤ rate d * (s/√n) := by
  have d0 : 0 < d := by linarith
  let p := edgeProb d.toNNReal n
  let q := tilt d s n
  have hp : (p:ℝ) = d/n := edgeProb_eq d0 hn
  have h : q ≤ p := show (q:ℝ) ≤ p from (tilt_le d0 hn hs).trans_eq hp.symm
  have gap : (p:ℝ)-q ≤ p*(s/√n) := by
    have a := (tilt_expansion d0 hn hs).1
    have n0 := d0.trans_le hn
    change 0 ≤ (n:ℝ)*q/d-(1-s/√n) at a
    rw [hp]
    field_simp at a ⊢
    linarith
  have fst := integral_map (μ := joint n p q) measurable_fst.aemeasurable
    (f := fun A => partialSum d p k A ^ 2) (measurable_of_finite _).aestronglyMeasurable
  have snd := integral_map (μ := joint n p q) measurable_snd.aemeasurable
    (f := fun A => partialSum d q k A ^ 2) (measurable_of_finite _).aestronglyMeasurable
  rw [fst_map] at fst
  rw [snd_map] at snd
  change ∫ A, (partialSum d p k A.1 - partialSum d q k A.2)^2 ∂joint n p q ≤ _
  simp only [sub_sq, mul_assoc (2:ℝ)]
  mean_simp
  rw [← fst, ← snd, partial_cross h]
  simp only [partialSum, coeff, simple_second_moment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (sum_le_sum fun j _ => change_bound d0 hp h (by positivity) gap j).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((rate_sum hd).sum_le_tsum _ fun j _ => by positivity) (by positivity)

theorem Z_rate (hd : 1 < d) (hn : d ≤ n) (hs : 0 ≤ s) :
    ∫ A, (Z d (edgeProb d.toNNReal n) A.1 - Z d (tilt d s n) A.2)^2
      ∂joint n (edgeProb d.toNNReal n) (tilt d s n) ≤ rate d * (s/√n) :=
  partial_rate hd hn hs n

end SparseEdge.Walks.PathCoupling
