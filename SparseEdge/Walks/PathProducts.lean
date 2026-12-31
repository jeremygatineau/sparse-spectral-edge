module

public import SparseEdge.Walks.PathCount
public import SparseEdge.Walks.PathWave
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Independent edge blocks and absolute products of path weights -/

open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Walks.PathWave
open SingularValues

variable {n L : ℕ} {p : unitInterval}

def reads {α : Type*} (s : Finset (Fin n × Fin n)) (f : Sample n → α) : Prop :=
  ∀ A B, (∀ e ∈ s, A e.1 e.2 = B e.1 e.2) → f A = f B

private lemma factor {α : Type*} {s : Finset (Fin n × Fin n)} {f : Sample n → α} (h : reads s f) :
    ∃ g : (s → Bool) → α, f = fun A => g fun i => A i.val.1 i.val.2 := by
  refine ⟨fun x => f fun i j => if e : (i,j) ∈ s then x ⟨(i,j),e⟩ else false, funext fun A => h _ _ ?_⟩
  intro e he
  simp [he]

private lemma separate {s : Finset (Fin n × Fin n)} {f : Sample n → ℝ} {g : Sample n → ℂ}
    (hf : reads s f) (hg : reads sᶜ g) :
    (∫ A, (f A : ℂ)*g A ∂bernoulliMatrix n p) =
      (∫ A, f A ∂bernoulliMatrix n p : ℝ)*∫ A, g A ∂bernoulliMatrix n p := by
  have h : iIndepFun (fun (e : Fin n × Fin n) (A : Sample n) => A e.1 e.2) (bernoulliMatrix n p) := by
    simpa only [bernoulliMatrix, Measure.infinitePi_eq_pi] using iIndepFun_uncurry_infinitePi'
      (fun (_ : Fin n) (_ : Fin n) => bernoulliMeasure true false p) (X := fun _ _ b => b)
      fun _ _ => measurable_id
  have m := h.indepFun_finset s sᶜ disjoint_compl_right fun _ => measurable_of_finite _
  obtain ⟨F,rfl⟩ := factor hf
  obtain ⟨G,rfl⟩ := factor hg
  rw [← integral_complex_ofReal]
  exact (m.comp (measurable_of_finite (fun x => (F x : ℂ))) (measurable_of_finite G)).integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable

def term (p : ℝ) (c : ℕ → ℝ) (v : Word n) (A : Sample n) := c v.1 * weight (centered p A) v.2

lemma term_reads (c : ℕ → ℝ) (v : Word n) : reads (E v) (term p c v) := by
  intro A B e
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  simp only [centered, Matrix.of_apply, e (edge v.2 i) (mem_image_of_mem _ (mem_univ _))]

lemma term_zero (c : ℕ → ℝ) {v : Word n} (hv : v ∈ paths n L) :
    ∫ A, term p c v A ∂bernoulliMatrix n p = 0 := by
  simp only [term, integral_const_mul, weight_eq, mean_monomial]
  have h := uses_le_one (mem_paths.1 hv).2 (edge v.2 0)
  have ne : uses v.2 (edge v.2 0) ≠ 0 := fun eq => uses_eq_zero.1 eq (mem_image_of_mem _ (mem_univ _))
  rw [prod_eq_zero (mem_univ (edge v.2 0)) (by rw [show uses v.2 (edge v.2 0) = 1 by omega, entry_one]), mul_zero]

lemma outside (c : ℕ → ℝ) (y : ℝ) {s : Finset (Fin n × Fin n)} {f : Sample n → ℝ} (hf : reads s f) :
    (∫ A, (f A : ℂ)*wave y (total (paths n L) (term p c) A-total (near L s) (term p c) A)
      ∂bernoulliMatrix n p) = (∫ A, f A ∂bernoulliMatrix n p : ℝ)*
        ∫ A, wave y (total (paths n L) (term p c) A-total (near L s) (term p c) A) ∂bernoulliMatrix n p := by
  refine separate hf fun A B e => congrArg (wave y) ?_
  simp only [total, ← sum_sdiff_eq_sub (near_sub _)]
  refine sum_congr rfl fun v hv => term_reads c v A B fun a ha => e a (mem_compl.2 fun hs => ?_)
  obtain ⟨h,hh⟩ := mem_sdiff.1 hv
  exact hh (mem_filter.2 ⟨h,fun dis => disjoint_left.1 dis hs ha⟩)

lemma variance_eq (p : unitInterval) (c : ℕ → ℝ) :
    (∑ i ∈ paths n L, ∑ j ∈ near L (E i), ∫ w, term p c i w*term p c j w ∂bernoulliMatrix n p) =
      ∫ w, total (paths n L) (term p c) w^2 ∂bernoulliMatrix n p := by
  simp only [total, sq, sum_mul_sum, FiniteMean.sum]
  refine sum_congr rfl fun i hi => sum_subset (near_sub _) fun j hj h => ?_
  have dis : Disjoint (E i) (E j) := by_contra fun q => h (mem_filter.2 ⟨hj,q⟩)
  have m := separate (p := p) (term_reads (p := p) c i) (g := fun A => (term p c j A : ℂ))
    (fun A B e => congrArg Complex.ofReal (term_reads c j A B fun a ha =>
      e a (mem_compl.2 fun hs => disjoint_left.1 dis hs ha)))
  rw [term_zero c hi, Complex.ofReal_zero, zero_mul] at m
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] using m

private lemma abs_monomial (p : unitInterval) (m : Fin n × Fin n → ℕ)
    (s : Finset (Fin n × Fin n)) (hs : ∀ e, m e = 0 ↔ e ∉ s) :
    ∫ A, |∏ e : Fin n × Fin n, centered p A e.1 e.2^m e| ∂bernoulliMatrix n p ≤ (2*p)^#s := by
  let F := fun e (b : Bool) => |(if b then (1:ℝ) else 0)-p|^m e
  let M := fun e => ∫ b, F e b ∂bernoulliMeasure true false p
  have eq : (∫ A, |∏ e : Fin n × Fin n, centered p A e.1 e.2^m e| ∂bernoulliMatrix n p) = ∏ e, M e := by
    simp only [abs_prod, abs_pow, Fintype.prod_prod_type, centered, Matrix.of_apply, bernoulliMatrix]
    rw [integral_fintype_prod_eq_prod (fun a (x : Fin n → Bool) => ∏ b, F (a,b) (x b))]
    exact prod_congr rfl fun a _ => integral_fintype_prod_eq_prod (fun b => F (a,b))
  rw [eq, ← prod_subset (subset_univ s) (fun e _ he => by simp [M,F,(hs e).2 he]), ← prod_const]
  refine prod_le_prod₀ (fun e _ => integral_nonneg fun b => pow_nonneg (abs_nonneg _) _) fun e he => ?_
  have a : 1 ≤ m e := Nat.one_le_iff_ne_zero.2 (fun h => (hs e).1 h he)
  have p0 := p.2.1
  have p1 := p.2.2
  simp only [M, F, integral_bernoulliMeasure, ite_true, Bool.false_eq_true, ite_false, zero_sub, abs_neg,
    abs_of_nonneg p0, abs_of_nonneg (sub_nonneg.2 p1), smul_eq_mul]
  nlinarith [mul_le_of_le_one_right p0 (pow_le_one₀ (sub_nonneg.2 p1) (by linarith) (n := m e)),
    mul_le_mul (show 1-(p:ℝ) ≤ 1 by linarith) (pow_le_of_le_one p0 p1 (Nat.ne_of_gt a)) (by positivity) zero_le_one]

lemma triple_abs (p : unitInterval) (u v w : Word n) :
    ∫ A, |weight (centered p A) u.2*weight (centered p A) v.2| *|weight (centered p A) w.2|
      ∂bernoulliMatrix n p ≤ (2*p)^#(E u ∪ E v ∪ E w) := by
  simp only [← abs_mul, weight_eq, ← prod_mul_distrib, ← pow_add]
  exact abs_monomial p _ _ fun e => by simp only [Nat.add_eq_zero_iff, uses_eq_zero, E, mem_union, not_or]

lemma product_abs (p : unitInterval) (hp : 2*(p:ℝ) ≤ 1) (u v w : Word n) :
    |∫ A, weight (centered p A) u.2*weight (centered p A) v.2 ∂bernoulliMatrix n p| *
    (∫ A, |weight (centered p A) w.2| ∂bernoulliMatrix n p) ≤ (2*p)^#(E u ∪ E v ∪ E w) := by
  have h : ∫ A, |weight (centered p A) w.2| ∂bernoulliMatrix n p ≤ (2*p)^#(E w) := by
    simp only [weight_eq]
    exact abs_monomial p _ _ fun _ => uses_eq_zero
  have := p.2.1
  refine (mul_le_mul (mean_weight_le p _ _) h (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by positivity) hp (card_union_le _ _)

end SparseEdge.Walks.PathWave
