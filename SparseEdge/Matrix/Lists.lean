module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Matrix.Model
public import SparseEdge.Tools.Size
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Weighted lists of independent bits

The row and the column of a vertex are lists of independent bits `x`, each equal to one with probability
`p`. All moments of such a list follow from Mecke's formula

  `E 1{xᵢ=1} f(x) = p E f(x with xᵢ set to 1)`   (`mecke`),

applied to `f = V^j` for the weighted sum `V = η + ∑ wᵢ xᵢ`, since setting a bit adds at most `wᵢ` to `V`.

* `weighted_moments`: the first three moments of `V`.
* `weighted_fourth`: `(1-ε) E V⁴ ≤ (1+ε)³ p ∑ wᵢ⁴ + C(ε) (E V)⁴`. The constant in front of the first term is
  close to one. This is needed for degrees `d` close to one.
* `weighted_indep`: a factor `V` can be replaced by its mean next to a function of the bits with weight
  zero.
* `form_bound`: the second moment of a quadratic form without diagonal is at most `(3+Np)² p² ∑ ‖cᵢⱼ‖²` for
  a list of `N` bits.
* `vertex_split`: the lists at a vertex of a random matrix are independent of the rest of the matrix. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
namespace SparseEdge.Green
open SingularValues

/-- Mean, variance and third central moment in raw-moment form. -/
structure Triple {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (b v t : ℝ) : Prop where
  first : ∫ x, X x ∂P = b
  second : ∫ x, X x ^ 2 ∂P = b^2 + v
  third : ∫ x, X x ^ 3 ∂P = b^3 + 3*b*v + t

variable {ι : Type*} [Fintype ι] {p : unitInterval}

/-- The law of a list of independent bits, each equal to one with probability `p`. -/
abbrev bitLaw (ι : Type*) [Fintype ι] (p : unitInterval) : Measure (ι → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false p

/-- The width `η` plus the weights of the selected entries of the list. -/
def weighted (η : ℝ) (w : ι → ℝ) (x : ι → Bool) : ℝ := η + ∑ j, if x j then w j else 0

variable [DecidableEq ι] {η : ℝ} {w : ι → ℝ}

/-- Mecke's formula: conditioning on the bit `i` is the same as setting it, at the price `p`. -/
theorem mecke (i : ι) (f : (ι → Bool) → ℝ) :
    ∫ x, (if x i then f x else 0) ∂bitLaw ι p = p*∫ x, f (update x i true) ∂bitLaw ι p := by
  have e (x : ι → Bool) : (if x i then f x else 0) = (if x i then 1 else 0)*f (update x i true) := by
    by_cases h : x i = true
    · rw [← h, update_eq_self]; simp [h]
    · simp [h]
  have m : ∫ b, (if b then (1:ℝ) else 0) ∂bernoulliMeasure true false p = p := by simp [integral_bernoulliMeasure]
  simp_rw [e]
  rw [← m]
  exact FiniteMean.coordinate_mul (P := fun _ => bernoulliMeasure true false p) (i := i)
    (g := fun b : Bool => if b then (1:ℝ) else 0) (f := fun x => f (update x i true)) fun x b => by simp

/-- Setting a bit adds its weight, unless it was set before. -/
lemma weighted_update (x : ι → Bool) (i : ι) :
    weighted η w (update x i true) = weighted η w x+(w i-if x i then w i else 0) := by
  have e (j) : (if update x i true j then w j else 0) =
      (if x j then w j else 0)+if j = i then w i-(if x i then w i else 0) else 0 := by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [weighted, e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_assoc]

/-- Mecke's formula for a weighted list. -/
theorem weighted_mul (f : (ι → Bool) → ℝ) : ∫ x, weighted η w x*f x ∂bitLaw ι p =
    η*∫ x, f x ∂bitLaw ι p+p*∑ i, w i*∫ x, f (update x i true) ∂bitLaw ι p := by
  have e (x : ι → Bool) : weighted η w x*f x = η*f x+∑ i, w i*(if x i then f x else 0) := by
    simp only [weighted, add_mul, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  mean_simp [e, mecke, mul_sum, mul_left_comm]

/-- The first three moments of a weighted list. -/
theorem weighted_moments (p : unitInterval) (η : ℝ) (w : ι → ℝ) : Triple (bitLaw ι p) (weighted η w)
    (η+p.val*∑ j, w j) (p.val*(1-p.val)*∑ j, w j^2) (p.val*(1-p.val)*(1-2*p.val)*∑ j, w j^3) := by
  set B := η+p.val*∑ j, w j with hB
  have m1 : ∫ x, weighted η w x ∂bitLaw ι p = B := by simpa using weighted_mul (p := p) (η := η) (w := w) fun _ => 1
  have b (i : ι) (f : (ι → Bool) → ℝ) : ∫ x, f x*(if x i then w i else 0) ∂bitLaw ι p =
      p*w i*∫ x, f (update x i true) ∂bitLaw ι p := by
    simp only [mul_ite, mul_zero, mecke, integral_mul_const, mul_assoc, mul_comm (w i)]
  have b1 (i : ι) : ∫ x, (if x i then w i else 0) ∂bitLaw ι p = p*w i := by simpa using b i fun _ => 1
  have u1 (i : ι) : ∫ x, weighted η w (update x i true) ∂bitLaw ι p = B+(1-p)*w i := by
    mean_simp [weighted_update, m1, b1]
    ring
  have m2 : ∫ x, weighted η w x^2 ∂bitLaw ι p = B^2+p*(1-p)*∑ j, w j^2 := by
    have h := weighted_mul (p := p) (η := η) (w := w) (weighted η w)
    simp only [← sq, u1, m1, show ∀ i, w i*(B+(1-p)*w i) = B*w i+(1-p)*w i^2 by intro; ring,
      sum_add_distrib, ← mul_sum] at h
    linear_combination h-B*hB
  have u2 (i : ι) : ∫ x, weighted η w (update x i true)^2 ∂bitLaw ι p =
      B^2+p*(1-p)*(∑ j, w j^2)+2*(1-p)*B*w i+(1-p)*(1-2*p)*w i^2 := by
    have e (x : ι → Bool) : weighted η w (update x i true)^2 = weighted η w x^2+2*w i*weighted η w x-
        2*(weighted η w x*if x i then w i else 0)+w i^2-w i*if x i then w i else 0 := by
      rw [weighted_update]; split <;> ring
    mean_simp [e, m1, m2, b, b1, u1]
    ring
  refine ⟨m1, m2, ?_⟩
  have h := weighted_mul (p := p) (η := η) (w := w) (weighted η w · ^ 2)
  simp only [← pow_succ', u2, m2, show ∀ i, w i*(B^2+p*(1-p)*(∑ j, w j^2)+2*(1-p)*B*w i+(1-p)*(1-2*p)*w i^2) =
    (B^2+p*(1-p)*∑ j, w j^2)*w i+2*(1-p)*B*w i^2+(1-p)*(1-2*p)*w i^3 by intro; ring, sum_add_distrib, ← mul_sum] at h
  linear_combination h-(B^2+p*(1-p)*∑ j, w j^2)*hB

/-- The fourth moment of a weighted list. The first coefficient can be taken arbitrarily close to one. -/
theorem weighted_fourth {ε : ℝ} (ep : 0 < ε) (he : 0 ≤ η) (hw : ∀ i, 0 ≤ w i) :
    (1-ε)*∫ x, weighted η w x^4 ∂bitLaw ι p ≤ (1+ε)^3*(p*∑ i, w i^4)+
      (1+1/ε)^12/ε^3*(η+p*∑ i, w i)^4 := by
  have p0 := p.2.1
  have s0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  set B := η+p*∑ i, w i with hB
  have b0 : 0 ≤ B := by positivity
  set K := (1+1/ε)^3
  have pos (x) : 0 ≤ weighted η w x := add_nonneg he (sum_nonneg fun i _ => by split <;> simp [hw])
  have step (i : ι) (x : ι → Bool) : w i*weighted η w (update x i true)^3 ≤ (1+ε)^3*w i^4+K*w i*weighted η w x^3 := by
    have a := pos x
    have h := hw i
    have le : weighted η w (update x i true) ≤ weighted η w x+w i := by
      rw [weighted_update]; split <;> linarith
    grw [pow_le_pow_left₀ (pos _) le 3]
    rcases le_total (weighted η w x) (ε*w i) with c | c
    · grw [show weighted η w x+w i ≤ (1+ε)*w i by linarith]
      linarith only [show 0 ≤ K*w i*weighted η w x^3 by positivity]
    · have : w i ≤ weighted η w x/ε := (le_div_iff₀' ep).2 c
      grw [show weighted η w x+w i ≤ (1+1/ε)*weighted η w x by
        linarith [show 1/ε*weighted η w x = weighted η w x/ε by ring]]
      linarith only [show 0 ≤ (1+ε)^3*w i^4 by positivity]
  have m : ∫ x, weighted η w x^4 ∂bitLaw ι p ≤ (1+ε)^3*(p*∑ i, w i^4)+K*B*∫ x, weighted η w x^3 ∂bitLaw ι p := by
    have k1 : 1 ≤ K := one_le_pow₀ (by simp [ep.le])
    have three : 0 ≤ ∫ x, weighted η w x^3 ∂bitLaw ι p := integral_nonneg fun x => pow_nonneg (pos x) 3
    have h := sum_le_sum fun i (_ : i ∈ univ) => FiniteMean.mono (P := bitLaw ι p) (step i)
    mean_simp [sum_add_distrib, ← mul_sum, ← sum_mul] at h
    simp only [pow_succ' (weighted η w _) 3, weighted_mul]
    grw [h]
    linear_combination (η*∫ x, weighted η w x^3 ∂bitLaw ι p)*k1
  have young (x) : K*B*weighted η w x^3 ≤ ε*weighted η w x^4+(1+1/ε)^12/ε^3*B^4 := by
    have a := pos x
    rcases le_total (K*B) (ε*weighted η w x) with c | c
    · grw [c]
      linarith only [show 0 ≤ (1+1/ε)^12/ε^3*B^4 by positivity]
    · grw [show weighted η w x ≤ K*B/ε from (le_div_iff₀' ep).2 c]
      rw [show K*B*(K*B/ε)^3 = (1+1/ε)^12/ε^3*B^4 by simp only [K]; ring]
      linarith only [show 0 ≤ ε*weighted η w x^4 by positivity]
  have := FiniteMean.mono (P := bitLaw ι p) young
  mean_simp at this
  linarith

/-- The factor `weighted η w` can be replaced by its mean next to a function of the bits with weight zero. -/
theorem weighted_indep {f : (ι → Bool) → ℝ} (h : ∀ i, w i ≠ 0 → ∀ x, f (update x i true) = f x) :
    ∫ x, weighted η w x*f x ∂bitLaw ι p = (η+p*∑ i, w i)*∫ x, f x ∂bitLaw ι p := by
  have e (i) : w i*∫ x, f (update x i true) ∂bitLaw ι p = w i*∫ x, f x ∂bitLaw ι p := by
    by_cases hw : w i = 0
    · simp [hw]
    · simp only [h i hw]
  rw [weighted_mul]
  simp only [e, ← sum_mul]
  ring

omit [DecidableEq ι] in
/-- Cauchy--Schwarz restricted to the active pairs of bits. -/
lemma active_pairs (c : ι → ι → ℂ) (x : ι → Bool) : ‖∑ i, ∑ j, if x i then if x j then c i j else 0 else 0‖^2 ≤
      ∑ i, ∑ j, ‖c i j‖^2*if x i then if x j then (weighted 0 (fun _ => 1) x)^2 else 0 else 0 := by
    classical
    have e : ∑ q : ι × ι, (if x q.1 then if x q.2 then (1:ℝ) else 0 else 0)^2 = (weighted 0 (fun _ => 1) x)^2 := by
      simp only [weighted, zero_add, Fintype.sum_prod_type, sq (∑ _, _), sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> split <;> simp
    have := sum_mul_sq_le_sq_mul_sq univ (fun q : ι × ι => if x q.1 then if x q.2 then (1:ℝ) else 0 else 0)
      fun q => if x q.1 then if x q.2 then ‖c q.1 q.2‖ else 0 else 0
    rw [e, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) (Size.norm_sum fun i => Size.norm_sum fun j => ?_) 2).trans
      (this.trans (sum_le_sum fun i _ => ?_))
    · split_ifs <;> simp
    · rw [mul_sum]
      exact sum_le_sum fun j _ => by split_ifs <;> simp_all [mul_comm]

omit [DecidableEq ι] in
/-- Second moment of an off-diagonal quadratic form in a list of bits. -/
theorem form_bound {c : ι → ι → ℂ} (h : ∀ i, c i i = 0) :
    ∫ x, ‖∑ i, ∑ j, if x i then if x j then c i j else 0 else 0‖^2 ∂bitLaw ι p ≤
      ((3+Fintype.card ι*p)*p)^2*∑ i, ∑ j, ‖c i j‖^2 := by
  classical
  have p0 := p.2.1
  let S := weighted (ι := ι) 0 fun _ => 1
  have cs := active_pairs c
  have two (i j : ι) (hij : i ≠ j) : ∫ x, (if x i then if x j then S x^2 else 0 else 0) ∂bitLaw ι p ≤
      ((3+Fintype.card ι*p)*p)^2 := by
    have up (x) (i : ι) : S (update x i true) ≤ S x+1 := by
      simp only [S, weighted_update]; split <;> simp
    have pos (x) : 0 ≤ S x := add_nonneg le_rfl (sum_nonneg fun i _ => by split <;> simp)
    have two (x) : S (update (update x j true) i true) ≤ weighted 2 (fun _ => 1) x :=
      ((up _ i).trans (add_le_add_left (up x j) 1)).trans_eq (by simp only [S, weighted]; ring)
    have e : ∫ x, (if x i then if x j then S x^2 else 0 else 0) ∂bitLaw ι p =
        p*(p*∫ x, S (update (update x j true) i true)^2 ∂bitLaw ι p) := by
      rw [mecke, ← mecke j fun x => S (update x i true)^2]
      simp [hij.symm]
    have m := (weighted_moments (ι := ι) p 2 fun _ => 1).second
    simp only [sum_const, one_pow, nsmul_eq_mul, mul_one, card_univ] at m
    rw [e, mul_pow, sq p.val, ← mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_right ((FiniteMean.mono fun x => pow_le_pow_left₀ (pos _) (two x) 2).trans ?_)
      (mul_nonneg p0 p0)
    rw [m]
    nlinarith only [p0, mul_nonneg p0 (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _),
      mul_nonneg (mul_nonneg p0 p0) (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]
  integrate cs
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [h]
  · grw [two i j hij, mul_comm]

/-! ### Lists indexed by `Fin n` -/

variable {n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : NNReal} (M : BernoulliModel P d)

/-- The edges out of the vertex `k`. -/
def outgoing (k : Fin (n+1)) (ω : Ω) (i : Fin n) := M.A _ ω k (k.succAbove i)

/-- The edges into the vertex `k`. -/
def incoming (k : Fin (n+1)) (ω : Ω) (i : Fin n) := M.A _ ω (k.succAbove i) k

/-- **The edges at a vertex.** The entries between the other vertices, the edges into `k`, the loop and the edges
out of `k` are independent. -/
theorem vertex_split {n : ℕ} (k : Fin (n+1)) (p : unitInterval) : MeasurePreserving
    (fun A : Sample (n+1) => (cutBits k A, (fun i => A (k.succAbove i) k), (A k k, fun i => A k (k.succAbove i))))
    (bernoulliMatrix (n+1) p)
    ((bernoulliMatrix n p).prod
      ((bitLaw (Fin n) p).prod ((bernoulliMeasure true false p).prod (bitLaw (Fin n) p)))) := by
  have row := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => bernoulliMeasure true false p) k
  have rows := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => bitLaw (Fin (n+1)) p) k
  have rest := (measurePreserving_arrowProdEquivProdArrow Bool (Fin n → Bool) (Fin n)
    (fun _ => bernoulliMeasure true false p) (fun _ => bitLaw (Fin n) p)).comp
    (measurePreserving_pi (fun _ : Fin n => bitLaw (Fin (n+1)) p) (fun _ => _) fun _ => row)
  exact (((measurePreserving_prodAssoc _ _ _).comp (Measure.measurePreserving_swap.prod (.id _))).comp
    (Measure.measurePreserving_swap.comp ((row.prod rest).comp rows)))

end SparseEdge.Green
