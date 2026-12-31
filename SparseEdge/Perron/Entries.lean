module

public import Mathlib.Probability.Independence.InfinitePi
public import SparseEdge.Walks.Paths
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Matrices with independent small centered entries

`Entries P X q` says that the entries of the random n×n matrix X are independent and centered, at most q in modulus and
with second moments at most q/n. The adjacency matrix of the sparse graph, centered and divided by d, is the case
q = 1/d (`sparse_entries`). The bounds for the determinant (`Perron/Families`) and for the traces (`Perron/Traces`)
hold for all such matrices.

The mean of a monomial in the entries is a product (`Entries.monomial`). So products over different sets of entries are
orthogonal, and a sum of such products has a second moment without mixed terms (`Entries.orthogonal`). -/
open Finset Matrix MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin n) ℝ} {q : ℝ}

/-- Independent centered entries, at most q in modulus, with second moments at most q/n. -/
structure Entries (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin n) ℝ) (q : ℝ) : Prop where
  measurable : ∀ i j, Measurable fun w => X w i j
  independent : iIndepFun (fun (e : Fin n × Fin n) w => X w e.1 e.2) P
  centered : ∀ i j, ∫ w, X w i j ∂P = 0
  bound : ∀ w i j, |X w i j| ≤ q
  variance : ∀ i j, ∫ w, X w i j^2 ∂P ≤ q/n

namespace Entries

/-- The mean of a product of functions of the entries. -/
lemma product (h : Entries P X q) {f : Fin n × Fin n → ℝ → ℝ} (hf : ∀ e, Measurable (f e)) :
    ∫ w, ∏ e : Fin n × Fin n, f e (X w e.1 e.2) ∂P = ∏ e : Fin n × Fin n, ∫ w, f e (X w e.1 e.2) ∂P :=
  h.independent.integral_fun_prod_comp (fun e => (h.measurable e.1 e.2).aemeasurable)
    fun e => (hf e).aestronglyMeasurable

/-- The mean of a monomial in the entries. -/
lemma monomial (h : Entries P X q) (m : Fin n × Fin n → ℕ) :
    ∫ w, ∏ e : Fin n × Fin n, X w e.1 e.2^m e ∂P = ∏ e : Fin n × Fin n, ∫ w, X w e.1 e.2^m e ∂P :=
  h.product (f := fun e x => x^m e) fun e => by fun_prop

variable [IsProbabilityMeasure P]

/-- Finite products of entries are integrable. -/
lemma integrable (h : Entries P X q) (s : Finset (Fin n × Fin n)) (m : Fin n × Fin n → ℕ) :
    Integrable (fun w => ∏ e ∈ s, X w e.1 e.2^m e) P := by
  refine .of_bound (C := ∏ e ∈ s, q^m e) ?_ (.of_forall fun w => ?_)
  · exact (Finset.measurable_fun_prod _ fun e _ => (h.measurable e.1 e.2).pow_const _).aestronglyMeasurable
  · rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.bound w e.1 e.2) _

/-- **A sum of products over different sets of entries.** -/
theorem orthogonal_eq (h : Entries P X q) {α : Type*} (s : Finset α) (c : α → ℝ) (E : α → Finset (Fin n × Fin n))
    (inj : Set.InjOn E s) : ∫ w, (∑ a ∈ s, c a*∏ e ∈ E a, X w e.1 e.2)^2 ∂P =
      ∑ a ∈ s, c a^2*∏ e ∈ E a, ∫ w, X w e.1 e.2^2 ∂P := by
  classical
  let m (a b : α) (e : Fin n × Fin n) : ℕ := (if e ∈ E a then 1 else 0)+if e ∈ E b then 1 else 0
  have merge (a b : α) (w : Ω) : (∏ e ∈ E a, X w e.1 e.2)*∏ e ∈ E b, X w e.1 e.2 =
      ∏ e : Fin n × Fin n, X w e.1 e.2^m a b e := by
    simp only [m, pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_mem, univ_inter]
  have e (w : Ω) : (∑ a ∈ s, c a*∏ e ∈ E a, X w e.1 e.2)^2 =
      ∑ a ∈ s, ∑ b ∈ s, c a*c b*∏ e : Fin n × Fin n, X w e.1 e.2^m a b e := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← merge]; ring
  have i (a b : α) : Integrable (fun w => c a*c b*∏ e : Fin n × Fin n, X w e.1 e.2^m a b e) P :=
    (h.integrable univ _).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i a b]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ fun b _ => i a b]
  simp only [integral_const_mul, h.monomial]
  rw [sum_eq_single_of_mem a ha fun b hb ne => ?_]
  · rw [← sq]
    rw [← prod_subset (subset_univ (E a)) fun e _ he => by simp [m, he]]
    congr 1
    exact prod_congr rfl fun e he => by simp [m, he]
  · have : E a ≠ E b := fun h => ne (inj hb ha h.symm)
    obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ E a ↔ e ∈ E b) := by by_contra! q; exact this (Finset.ext q)
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) ?_)
    have : m a b e = 1 := by
      by_cases ha : e ∈ E a <;> by_cases hb : e ∈ E b <;> simp_all [m]
    rw [this]
    simpa using h.centered e.1 e.2

theorem orthogonal (h : Entries P X q) {α : Type*} (s : Finset α) (c : α → ℝ) (E : α → Finset (Fin n × Fin n))
    (inj : Set.InjOn E s) : ∫ w, (∑ a ∈ s, c a*∏ e ∈ E a, X w e.1 e.2)^2 ∂P ≤ ∑ a ∈ s, c a^2*(q/n)^#(E a) := by
  rw [h.orthogonal_eq s c E inj]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← prod_const]
  exact prod_le_prod₀ (fun e _ => integral_nonneg fun w => sq_nonneg _) fun e _ => h.variance e.1 e.2

end Entries

/-! ### The sparse matrix -/

/-- The adjacency matrix, centered and divided by d. -/
def scaledMatrix (d p : ℝ) (A : Sample n) : Matrix (Fin n) (Fin n) ℝ := d⁻¹•centered p A

lemma scaledMatrix_apply (d p : ℝ) (A : Sample n) (i j) : scaledMatrix d p A i j = d⁻¹*((if A i j then 1 else 0)-p) := rfl

lemma bernoulli_independent (p : unitInterval) {f : Bool → ℝ} :
    iIndepFun (fun (e : Fin n × Fin n) (A : Sample n) => f (A e.1 e.2)) (bernoulliMatrix n p) := by
  have := iIndepFun_uncurry_infinitePi' (ι := Fin n) (κ := Fin n) (X := fun _ _ => f)
    (fun _ _ => bernoulliMeasure true false p) (fun _ _ => measurable_of_finite f)
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

/-- The mean of a function of one entry. -/
lemma entry_mean (p : unitInterval) (f : Bool → ℝ) (i j : Fin n) :
    ∫ A, f (A i j) ∂bernoulliMatrix n p = p*f true+(1-p)*f false := by
  have a := integral_comp_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
    (i := i) (f := fun x : Fin n → Bool => f (x j)) (measurable_of_finite _).aestronglyMeasurable
  have b := integral_comp_eval (μ := fun _ : Fin n => bernoulliMeasure true false p) (i := j) (f := f)
    (measurable_of_finite _).aestronglyMeasurable
  rw [bernoulliMatrix, a, b, integral_bernoulliMeasure]
  simp

/-- **The sparse matrix has small independent centered entries**, with q = 1/d. -/
theorem sparse_entries {d : ℝ} (hd : 0 < d) (p : unitInterval) (hn : 0 < n) (hp : (p:ℝ) = d/n) :
    Entries (bernoulliMatrix n p) (scaledMatrix (n := n) d p) (1/d) where
  measurable i j := .of_discrete
  independent := bernoulli_independent p (f := fun x => d⁻¹*((if x then 1 else 0)-p))
  centered i j := by
    simp only [scaledMatrix_apply]
    rw [entry_mean p (fun x => d⁻¹*((if x then 1 else 0)-p))]; simp; ring
  bound A i j := by
    rw [scaledMatrix_apply, abs_mul, abs_of_pos (inv_pos.2 hd), one_div]
    refine mul_le_of_le_one_right (inv_pos.2 hd).le ?_
    have := p.2.1; have := p.2.2
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  variance i j := by
    simp only [scaledMatrix_apply]
    rw [entry_mean p (fun x => (d⁻¹*((if x then 1 else 0)-p))^2)]
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have := p.2.1; have := p.2.2
    have e : (p:ℝ)*(d⁻¹*((if true = true then 1 else 0)-p))^2+(1-p)*(d⁻¹*((if false = true then 1 else 0)-p))^2 =
        p*(1-p)/d^2 := by simp; field_simp; ring
    rw [e]
    calc _ ≤ (p:ℝ)*1/d^2 := by gcongr; linarith
      _ = _ := by rw [hp]; field_simp

/-- The entries of the sparse matrix have mean modulus at most 2/n. -/
lemma sparse_absolute {d : ℝ} (hd : 1 ≤ d) (p : unitInterval) (hn : 0 < n) (hp : (p:ℝ) = d/n) (i j : Fin n) :
    ∫ A, |scaledMatrix d p A i j| ∂bernoulliMatrix n p ≤ 2/n := by
  simp only [scaledMatrix_apply]
  rw [entry_mean p (fun x => |d⁻¹*((if x then 1 else 0)-p)|)]
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p0 := p.2.1; have p1 := sub_nonneg.2 p.2.2
  have d0 : 0 < d := by linarith
  simp only [ite_true, Bool.false_eq_true, ite_false, zero_sub, abs_mul, abs_neg, abs_of_nonneg p0, abs_of_nonneg p1,
    abs_of_pos (inv_pos.2 d0)]
  calc (p:ℝ)*(d⁻¹*(1-p))+(1-p)*(d⁻¹*p) = 2*p*(1-p)/d := by ring
    _ ≤ 2*p*1/d := by gcongr; linarith
    _ = 2/n := by rw [hp]; field_simp

end SparseEdge.Perron
