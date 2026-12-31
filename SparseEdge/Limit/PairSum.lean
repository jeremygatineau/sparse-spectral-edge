module

public import SparseEdge.Limit.MarkMeas

@[expose] public section


open MeasureTheory Set Matrix Metric Filter Topology
open scoped ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {n k : ℕ} {R : ℝ} {f : ℂ × ℂ × ℂ → ℝ} {u b h : ℂ}

/-- Sum over all ordered occurrences, including the diagonal. -/
def pairs (f : ℂ × ℂ × ℂ → ℝ) (u b h : ℂ) (A : WindowPencil) : ℝ :=
  statistic (fun x => statistic (fun y => f (u*x+b,u*y+b,h*A.mark x y)) A.roots) A.roots

private lemma restrict_sum (Z : Multiset ℂ) (g : ℂ → ℝ) (zero : ∀ x, R < ‖x‖ → g x = 0) :
    statistic g Z = statistic g (Z.filter fun z => ‖z‖ ≤ R) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons z Z ih =>
    unfold statistic at *
    by_cases hz : ‖z‖ ≤ R
    · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => ‖z‖ ≤ R) _ hz]
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => ‖z‖ ≤ R) _ hz]
      simp only [Multiset.map_cons, Multiset.sum_cons, zero _ (not_le.mp hz),zero_add,ih]

lemma pairs_inside (A : WindowPencil) (w : Fin k → ℂ)
    (roots : A.inside R = Finset.univ.val.map w)
    (zero : ∀ x y z : ℂ, R < ‖x‖ ∨ R < ‖y‖ → f (u*x+b,u*y+b,h*z) = 0) :
    pairs f u b h A = ∑ i, ∑ j, f (u*w i+b,u*w j+b,h*A.mark (w i) (w j)) := by
  let g (x y : ℂ) := f (u*x+b,u*y+b,h*A.mark x y)
  have inner (x) : statistic (g x) A.roots = statistic (g x) (A.inside R) :=
    restrict_sum _ _ fun y hy => zero x y _ (.inr hy)
  have outer : statistic (fun x => statistic (g x) A.roots) A.roots =
      statistic (fun x => statistic (g x) A.roots) (A.inside R) := by
    apply restrict_sum
    intro x hx
    have e : g x = fun _ => 0 := funext fun y => zero x y _ (.inl hx)
    rw [e]; simp [statistic]
  refine outer.trans ?_
  simp only [inner,roots]
  simp only [statistic,Multiset.map_map]
  rfl

lemma pairs_range (A : WindowPencil) :
    pairs f u b h A = ∑ i ∈ Finset.range (number univ A.roots), ∑ j ∈ Finset.range (number univ A.roots),
      f (u*pick univ 0 i A.roots+b,u*pick univ 0 j A.roots+b,
        h*A.mark (pick univ 0 i A.roots) (pick univ 0 j A.roots)) := by
  have e (g : ℂ → ℝ) : statistic g A.roots =
      ∑ i ∈ Finset.range (number univ A.roots), g (pick univ 0 i A.roots) := by
    simpa using (sum_pick univ 0 g A.roots).symm
  unfold pairs
  simp only [e]

private lemma random_sum {Ω : Type*} [MeasurableSpace Ω] {m : Ω → ℕ} (mm : Measurable m)
    {F : ℕ → ℕ → Ω → ℝ} (mf : ∀ i j, Measurable (F i j)) :
    Measurable fun ω => ∑ i ∈ Finset.range (m ω), ∑ j ∈ Finset.range (m ω), F i j ω := by
  let S (p : Ω × ℕ) := ∑ i ∈ Finset.range p.2, ∑ j ∈ Finset.range p.2, F i j p.1
  have a : Measurable S := measurable_from_prod_countable_left fun k =>
    Finset.measurable_fun_sum (Finset.range k) fun i _ =>
      Finset.measurable_fun_sum (Finset.range k) fun j _ => mf i j
  exact a.comp (measurable_id.prodMk mm)

lemma measurable_pairs {Ω : Type*} [MeasurableSpace Ω] (cf : Continuous f)
    {u b h l : Ω → ℂ} {Q : Ω → Matrix (Fin n) (Fin n) ℂ}
    (mu : Measurable u) (mb : Measurable b) (mh : Measurable h) (mQ : Measurable Q) (ml : Measurable l) :
    Measurable fun ω => pairs f (u ω) (b ω) (h ω) ⟨n,Q ω,l ω⟩ := by
  let A (ω) : WindowPencil := ⟨n,Q ω,l ω⟩
  let x (i : ℕ) (ω) := pick univ 0 i (A ω).roots
  have mx (i) : Measurable (x i) := measurable_pick (measurable_roots mQ ml) MeasurableSet.univ 0 i
  have mm : Measurable fun ω => number univ (A ω).roots :=
    measurable_number (X := fun ω => (A ω).roots) (measurable_roots mQ ml) MeasurableSet.univ
  let F (i j : ℕ) (ω : Ω) := f (u ω*x i ω+b ω,u ω*x j ω+b ω,h ω*(A ω).mark (x i ω) (x j ω))
  have mf (i j) : Measurable (F i j) := by
    have e := measurable_mark mQ ml (mx i) (mx j)
    exact cf.measurable.comp (((mu.mul (mx i)).add mb).prodMk (((mu.mul (mx j)).add mb).prodMk (mh.mul e)))
  simp only [pairs_range]
  exact random_sum mm mf
end SparseEdge.Limit.WindowPencil
