module

public import SparseEdge.Matrix.Lists
public import SparseEdge.Nearby.FirstWeight
public import SparseEdge.Rows.Law

@[expose] public section


/-! # Mecke's formula for the matrix

For independent bits, each equal to one with probability p, the mean of ∑ F_ij over the ones of the matrix is p times the
mean of ∑ F_ij over all places, evaluated at the matrix in which the bit (i,j) is set (`mecke_sum`). For F = 1 and
F = number of ones this gives the first two moments of the number of ones, hence a bound for the mean number of ones on
an event of small probability (`ones_event`). -/
open MeasureTheory ProbabilityTheory Finset Function
noncomputable section
namespace SparseEdge.Nearby.First
open Green SingularValues MicroLaw.Replace MicroLaw.Replace.Decor FiniteMean

variable {n : ℕ} {p : unitInterval}

private lemma mecke_one (i j : Fin n) (f : Sample n → ℝ) :
    ∫ A, (if A i j then f A else 0) ∂bernoulliMatrix n p = p*∫ A, f (setBit A i j) ∂bernoulliMatrix n p := by
  have U := Decor.uncurry_law (bernoulliMeasure true false p) (Equiv.refl (Fin n × Fin n))
  have back (x : Sample n) : (fun a b => (fun k : Fin n × Fin n => x k.1 k.2) (a, b)) = x := rfl
  have a := integral_pull U (f := fun y : Fin n × Fin n → Bool => if y (i, j) then f (fun a b => y (a, b)) else 0)
    (measurable_of_finite _).aestronglyMeasurable
  have b := integral_pull U (f := fun y : Fin n × Fin n → Bool => f (fun a b => update y (i, j) true (a, b)))
    (measurable_of_finite _).aestronglyMeasurable
  have m := mecke (p := p) (i, j) fun y : Fin n × Fin n → Bool => f (fun a b => y (a, b))
  refine a.trans (m.trans ?_)
  rw [← b]
  congr 1
  refine integral_congr_ae (.of_forall fun A => congrArg f ?_)
  funext k l
  simp only [setBit, update_apply, Prod.mk.injEq, Equiv.refl_apply]
  by_cases hk : k = i
  · subst hk; by_cases hl : l = j <;> simp [hl]
  · simp [hk]

/-- **Mecke's formula** for real functions. -/
theorem mecke_sum (F : Fin n → Fin n → Sample n → ℝ) :
    ∫ A, ∑ i, ∑ j, (if A i j then F i j A else 0) ∂bernoulliMatrix n p =
      p*∫ A, ∑ i, ∑ j, F i j (setBit A i j) ∂bernoulliMatrix n p := by
  simp only [FiniteMean.sum, mecke_one, mul_sum]

/-- **Mecke's formula** for complex functions. -/
theorem mecke_complex (F : Fin n → Fin n → Sample n → ℂ) :
    ∫ A, ∑ i, ∑ j, (if A i j then F i j A else 0) ∂bernoulliMatrix n p =
      (p:ℝ)*∫ A, ∑ i, ∑ j, F i j (setBit A i j) ∂bernoulliMatrix n p := by
  have re (f : Sample n → ℂ) : (∫ A, f A ∂bernoulliMatrix n p).re = ∫ A, (f A).re ∂bernoulliMatrix n p :=
    (Complex.reCLM.integral_comp_comm .of_finite).symm
  have im (f : Sample n → ℂ) : (∫ A, f A ∂bernoulliMatrix n p).im = ∫ A, (f A).im ∂bernoulliMatrix n p :=
    (Complex.imCLM.integral_comp_comm .of_finite).symm
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, re, re]
    simpa [Complex.re_sum, apply_ite] using mecke_sum fun i j A => (F i j A).re
  · rw [Complex.im_ofReal_mul, im, im]
    simpa [Complex.im_sum, apply_ite] using mecke_sum fun i j A => (F i j A).im

/-! ### The number of ones -/

/-- The number of ones. -/
def ones (A : Sample n) : ℝ := ∑ i, ∑ j, if A i j then 1 else 0

lemma ones_nonneg (A : Sample n) : 0 ≤ ones A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma ones_mean : ∫ A, ones A ∂bernoulliMatrix n p = p*n^2 := by
  have := mecke_sum (p := p) fun (_ _ : Fin n) _ => 1
  unfold ones; rw [this, FiniteMean.const]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma ones_set (A : Sample n) (i j : Fin n) : ones (setBit A i j) ≤ ones A+1 := by
  have e (k l) : (if setBit A i j k l then (1:ℝ) else 0) ≤
      (if A k l then 1 else 0)+if k = i then if l = j then 1 else 0 else 0 := by
    by_cases hk : k = i
    · subst hk; by_cases hl : l = j <;> by_cases b : A k l <;> by_cases b' : A k j <;> simp [setBit, hl, b, b']
    · simp [setBit, hk]
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => e k l).trans ?_
  simp [sum_add_distrib, ones]

lemma ones_square : ∫ A, ones A^2 ∂bernoulliMatrix n p ≤ (p*n^2)^2+p*n^2 := by
  have m := mecke_sum (p := p) fun (_ _ : Fin n) A => ones A
  have e (A : Sample n) : ones A^2 = ∑ i, ∑ j, if A i j then ones A else 0 := by
    rw [sq]; nth_rw 1 [ones]; simp only [sum_mul, ite_mul, one_mul, zero_mul]
  simp only [e, m]
  have b : ∫ A, ∑ i, ∑ j, ones (setBit A i j) ∂bernoulliMatrix n p ≤ n^2*(p*n^2+1) := by
    refine (FiniteMean.mono fun A => (sum_le_sum fun i _ => sum_le_sum fun j _ => ones_set A i j)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_const_mul, integral_const_mul, FiniteMean.add, ones_mean]
    simp; nlinarith
  calc _ ≤ (p:ℝ)*(n^2*(p*n^2+1)) := mul_le_mul_of_nonneg_left b p.2.1
    _ = _ := by ring

/-- **The mean number of ones on an event.** -/
theorem ones_event {B : ℝ} (hB : 0 < B) (h : p*(n:ℝ)^2 ≤ B) (E : Set (Sample n)) :
    ∫ A, E.indicator ones A ∂bernoulliMatrix n p ≤ 2*B*(bernoulliMatrix n p).real E+2 := by
  set μ := (p:ℝ)*n^2 with hμ
  have μ0 : 0 ≤ μ := mul_nonneg p.2.1 (sq_nonneg _)
  have pt (A : Sample n) : E.indicator ones A ≤ 2*B*E.indicator (fun _ => 1) A+2/B*(ones A^2-2*μ*ones A+μ^2) := by
    have o := ones_nonneg A
    have q : ones A^2-2*μ*ones A+μ^2 = (ones A-μ)^2 := by ring
    rw [q]
    by_cases a : A ∈ E
    · rw [Set.indicator_of_mem a, Set.indicator_of_mem a]
      by_cases l : ones A ≤ 2*B
      · have : 0 ≤ 2/B*(ones A-μ)^2 := by positivity
        linarith
      · have : ones A ≤ 2/B*(ones A-μ)^2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hB]
          nlinarith [not_le.1 l]
        linarith
    · rw [Set.indicator_of_notMem a, Set.indicator_of_notMem a]; positivity
  refine (FiniteMean.mono pt).trans ?_
  have s := ones_square (n := n) (p := p)
  rw [FiniteMean.add, integral_const_mul, integral_const_mul, FiniteMean.add, FiniteMean.sub, integral_const_mul,
    ones_mean, FiniteMean.const, ← hμ, integral_indicator_const _ E.toFinite.measurableSet]
  rw [← hμ] at s
  have : 2/B*(∫ A, ones A^2 ∂bernoulliMatrix n p-2*μ*μ+μ^2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith
  simp only [smul_eq_mul, mul_one]
  linarith

end SparseEdge.Nearby.First
