module

public import SparseEdge.Walks.Statistic

@[expose] public section


/-! # Sums over walks

A walk with j steps is a map v from {0,…,j} to the vertices. Its weight under a matrix M is the product of M over
the edges (v i, v (i+1)), and 1ᵀMʲ1 is the sum of the weights (`total_pow`). For the centered matrix the mean of
the weight of two walks is a product over the edges of the complete graph (`mean_weight`). The factor of an edge
that is used m times is `entry p m`: it is one for m = 0, zero for m = 1 and at most 2p in general. This gives

* `mean_weight_le`: the mean is at most (2p)ᵉ, where e is the number of distinct edges,
* `mean_weight_self`: a walk with distinct vertices has the second moment (p(1-p))ʲ,
* `mean_weight_ne`: two different walks with distinct vertices and at least one step are orthogonal. -/
open Finset Matrix MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Walks
open SingularValues

variable {n i j : ℕ}

/-- The edge of a walk at step i. -/
def edge (v : Fin (j+1) → Fin n) (i : Fin j) : Fin n × Fin n := (v i.castSucc, v i.succ)

/-- The set of the edges of a walk. -/
def edges (v : Fin (j+1) → Fin n) : Finset (Fin n × Fin n) := univ.image (edge v)

/-- The number of times an edge is used. -/
def uses (v : Fin (j+1) → Fin n) (e : Fin n × Fin n) : ℕ := #{i | edge v i = e}

/-- The product of the matrix over the edges of a walk. -/
def weight (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin (j+1) → Fin n) : ℝ := ∏ i, M (edge v i).1 (edge v i).2

lemma edge_cons (x : Fin n) (v : Fin (j+1) → Fin n) (i : Fin j) :
    edge (Fin.cons x v : Fin (j+2) → Fin n) i.succ = edge v i := by
  simp [edge]

lemma edge_cons_zero (x : Fin n) (v : Fin (j+1) → Fin n) :
    edge (Fin.cons x v : Fin (j+2) → Fin n) 0 = (x, v 0) := by
  simp [edge]

/-- **The sum of the entries of a power is the sum over all walks.** -/
theorem total_pow (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : total (M^j) = ∑ v : Fin (j+1) → Fin n, weight M v := by
  have h (j : ℕ) : ∀ a, ∑ b, (M^j) a b = ∑ v : Fin j → Fin n, weight M (Fin.cons a v : Fin (j+1) → Fin n) := by
    induction j with
    | zero => intro a; simp [weight, Matrix.one_apply]
    | succ j ih =>
      intro a
      rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
      simp only [pow_succ', Matrix.mul_apply]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← mul_sum, ih, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [weight, Fin.prod_univ_succ (n := j), Fin.consEquiv, Equiv.coe_fn_mk, edge_cons, edge_cons_zero,
        Fin.cons_zero]
  rw [total, ← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => h j a

lemma weight_eq (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin (j+1) → Fin n) :
    weight M v = ∏ e : Fin n × Fin n, M e.1 e.2^uses v e := by
  rw [weight, ← prod_fiberwise' univ (edge v) fun e => M e.1 e.2]
  simp [uses]

lemma uses_eq_zero {v : Fin (j+1) → Fin n} {e : Fin n × Fin n} : uses v e = 0 ↔ e ∉ edges v := by
  simp [uses, edges, filter_eq_empty_iff]

lemma uses_le_one {v : Fin (j+1) → Fin n} (hv : v.Injective) (e : Fin n × Fin n) : uses v e ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact Fin.castSucc_injective _ (hv (congrArg Prod.fst (ha.trans hb.symm)))

/-! ### The mean -/

/-- The mean of the m-th power of a centered Bernoulli variable. -/
def entry (p : ℝ) (m : ℕ) : ℝ := p*(1-p)^m+(1-p)*(-p)^m

lemma entry_zero (p : ℝ) : entry p 0 = 1 := by simp [entry]
lemma entry_one (p : ℝ) : entry p 1 = 0 := by simp [entry]; ring
lemma entry_two (p : ℝ) : entry p 2 = p*(1-p) := by simp [entry]; ring

lemma entry_le (p : unitInterval) {m : ℕ} (hm : m ≠ 0) : |entry p m| ≤ 2*p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  have p0 := p.2.1
  have p1 := sub_nonneg.2 p.2.2
  have a : (p:ℝ)*(1-p)^(m+1) ≤ p := mul_le_of_le_one_right p0 (pow_le_one₀ p1 (by linarith))
  have b : (p:ℝ)^(m+1) ≤ p := pow_le_of_le_one p0 p.2.2 (by simp)
  have c : (1-(p:ℝ))*p^(m+1) ≤ 1*p := mul_le_mul (by linarith) b (by positivity) zero_le_one
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg p0, abs_of_nonneg p1]
  linarith

/-- Means of monomials in the entries of the centered matrix. -/
lemma mean_monomial (p : unitInterval) (m : Fin n × Fin n → ℕ) :
    ∫ A, ∏ e : Fin n × Fin n, centered p A e.1 e.2^m e ∂bernoulliMatrix n p = ∏ e, entry p (m e) := by
  simp only [Fintype.prod_prod_type, centered, of_apply, bernoulliMatrix]
  rw [integral_fintype_prod_eq_prod (fun a (x : Fin n → Bool) => ∏ b, ((if x b then (1:ℝ) else 0)-p)^m (a, b))]
  refine prod_congr rfl fun a _ => ?_
  rw [integral_fintype_prod_eq_prod (fun b (x : Bool) => ((if x then (1:ℝ) else 0)-p)^m (a, b))]
  refine prod_congr rfl fun b _ => ?_
  rw [integral_bernoulliMeasure]
  simp [entry]

/-- The mean of the weight of two walks. -/
theorem mean_weight (p : unitInterval) (v : Fin (i+1) → Fin n) (w : Fin (j+1) → Fin n) :
    ∫ A, weight (centered p A) v*weight (centered p A) w ∂bernoulliMatrix n p = ∏ e, entry p (uses v e+uses w e) := by
  simp only [weight_eq, ← prod_mul_distrib, ← pow_add]
  exact mean_monomial p _

lemma mean_weight_le (p : unitInterval) (v : Fin (i+1) → Fin n) (w : Fin (j+1) → Fin n) :
    |∫ A, weight (centered p A) v*weight (centered p A) w ∂bernoulliMatrix n p| ≤ (2*p)^#(edges v ∪ edges w) := by
  rw [mean_weight, abs_prod, ← prod_const, ← prod_subset (subset_univ (edges v ∪ edges w))]
  · refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => entry_le p fun h => ?_
    rw [Nat.add_eq_zero_iff, uses_eq_zero, uses_eq_zero] at h
    exact (mem_union.1 he).elim h.1 h.2
  · intro e _ he
    rw [mem_union, not_or, ← uses_eq_zero, ← uses_eq_zero] at he
    simp [he.1, he.2, entry_zero]

/-- The second moment of a walk with distinct vertices. -/
lemma mean_weight_self (p : unitInterval) {v : Fin (j+1) → Fin n} (hv : v.Injective) :
    ∫ A, weight (centered p A) v*weight (centered p A) v ∂bernoulliMatrix n p = (p*(1-p))^j := by
  have c : #(edges v) = j := by
    rw [edges, card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun a b h => Fin.castSucc_injective _ (hv (congrArg Prod.fst h))
  rw [mean_weight, ← prod_subset (subset_univ (edges v))]
  · refine (prod_congr rfl fun e he => ?_).trans (by rw [prod_const, c])
    have := uses_le_one hv e
    have : uses v e ≠ 0 := fun h => uses_eq_zero.1 h he
    rw [show uses v e = 1 by lia, entry_two]
  · intro e _ he
    simp [uses_eq_zero.2 he, entry_zero]

/-! ### Two walks with the same edges -/

/-- A walk with distinct vertices whose edges are those of another such walk follows it from the start. -/
lemma follow {v : Fin (i+1) → Fin n} {w : Fin (j+1) → Fin n} (hi : 0 < i) (hv : v.Injective) (hw : w.Injective)
    (h : edges v = edges w) : ∀ t (ht : t < i+1), ∃ ht' : t < j+1, v ⟨t, ht⟩ = w ⟨t, ht'⟩ := by
  have mem (a : Fin i) : ∃ b, edge w b = edge v a := by
    have : edge v a ∈ edges w := h ▸ mem_image_of_mem _ (mem_univ a)
    simpa [edges] using this
  have mem' (b : Fin j) : ∃ a, edge v a = edge w b := by
    have : edge w b ∈ edges v := h ▸ mem_image_of_mem _ (mem_univ b)
    simpa [edges] using this
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨by lia, ?_⟩
    obtain ⟨⟨b, hb⟩, e⟩ := mem ⟨0, hi⟩
    have e := congrArg Prod.fst e
    rcases b with _ | b
    · exact e.symm
    obtain ⟨a, e'⟩ := mem' ⟨b, by lia⟩
    have := hv ((congrArg Prod.snd e').trans e)
    simp [Fin.ext_iff] at this
  | succ t ih =>
    intro ht
    obtain ⟨_, e⟩ := ih (by lia)
    obtain ⟨b, e'⟩ := mem ⟨t, by lia⟩
    have := hw ((congrArg Prod.fst e').trans e)
    simp only [Fin.ext_iff, Fin.val_castSucc] at this
    refine ⟨by lia, (congrArg Prod.snd e').symm.trans (congrArg w (Fin.ext ?_))⟩
    simp [this]

/-- Different walks with distinct vertices are orthogonal. -/
lemma mean_weight_ne (p : unitInterval) {v : Fin (i+1) → Fin n} {w : Fin (j+1) → Fin n} (hi : 0 < i) (hj : 0 < j)
    (hv : v.Injective) (hw : w.Injective) (h : ¬∃ e : i = j, v = w ∘ Fin.cast (by rw [e])) :
    ∫ A, weight (centered p A) v*weight (centered p A) w ∂bernoulliMatrix n p = 0 := by
  rw [mean_weight, prod_eq_zero_iff]
  by_contra! c
  have s : edges v = edges w := by
    ext e
    have := c e (mem_univ e)
    have a := uses_le_one hv e
    have b := uses_le_one hw e
    have : uses v e+uses w e ≠ 1 := fun h => this (by rw [h, entry_one])
    rw [← not_iff_not, ← uses_eq_zero, ← uses_eq_zero]
    lia
  have f := follow hi hv hw s
  obtain ⟨a, _⟩ := f i (by lia)
  obtain ⟨b, _⟩ := follow hj hw hv s.symm j (by lia)
  obtain rfl : i = j := by lia
  exact h ⟨rfl, funext fun t => (f t t.2).2⟩

end SparseEdge.Walks
