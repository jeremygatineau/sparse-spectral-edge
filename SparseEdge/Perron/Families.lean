module

public import Mathlib.GroupTheory.Perm.Basic
public import SparseEdge.Perron.Analytic
public import SparseEdge.Perron.Entries

@[expose] public section


/-! # The coefficients of the determinant

By the Leibniz formula det(1-xS) is a sum over pairs (σ,T), where σ is a permutation of the vertices that fixes all
vertices outside of the set T (`fams`). The term is ±x^|T| times the product of the entries S(σi,i), i ∈ T: a family of
disjoint cycles. In the same way 1ᵀadj(1-xS)1 is a sum over triples (j,σ,T) with j ∉ T, where σ fixes all vertices outside
of T and j. Those with σj = j cancel n·det(1-xS) up to a factor -|T|. The others (`paths`) are a path that ends at j and
a disjoint family of cycles.

In both cases the set of the entries that are used determines the term. So for independent centered entries the terms are
orthogonal, and it remains to count them. For the coefficients a_k of det(1-xS) this gives E a_k² ≤ qᵏ
(`fam_second_moment`). The exact values for a common variance, also for `cwalk`, are in `Perron/Exact`. -/
open Finset Matrix MeasureTheory
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ}

/-- A permutation with the set of the vertices whose entry is used. -/
abbrev Fam (n : ℕ) := Equiv.Perm (Fin n) × Finset (Fin n)

/-- The entries that are used. -/
def Fam.edges (a : Fam n) : Finset (Fin n × Fin n) := a.2.image fun i => (a.1 i, i)

/-- The term of the Leibniz formula, without the power of x. -/
def Fam.term (S : Matrix (Fin n) (Fin n) ℝ) (a : Fam n) : ℝ := Equiv.Perm.sign a.1*(-1)^#a.2*∏ e ∈ a.edges, S e.1 e.2

/-- The cycle families. -/
def fams (n : ℕ) : Finset (Fam n) := {a | ∀ i ∉ a.2, a.1 i = i}

/-- A path that ends at j, together with a disjoint cycle family. -/
def paths (n : ℕ) : Finset (Fin n × Fam n) :=
  {b | b.1 ∉ b.2.2 ∧ b.2.1 b.1 ≠ b.1 ∧ ∀ i ∉ b.2.2, i ≠ b.1 → b.2.1 i = i}

lemma Fam.card_edges (a : Fam n) : #a.edges = #a.2 := card_image_of_injective _ fun _ _ h => congrArg Prod.snd h

lemma Fam.mem_edges {a : Fam n} {e : Fin n × Fin n} : e ∈ a.edges ↔ e.2 ∈ a.2 ∧ a.1 e.2 = e.1 := by
  simp only [edges, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨h, e'⟩; exact ⟨e.2, h, Prod.ext e' rfl⟩

lemma Fam.edges_eq {a b : Fam n} (h : a.edges = b.edges) : a.2 = b.2 ∧ ∀ i ∈ a.2, a.1 i = b.1 i := by
  have key (i j) : (j ∈ a.2 ∧ a.1 j = i) ↔ (j ∈ b.2 ∧ b.1 j = i) := by
    have := Finset.ext_iff.1 h (i, j); simpa only [mem_edges] using this
  have s : a.2 = b.2 := Finset.ext fun j =>
    ⟨fun hj => ((key _ j).1 ⟨hj, rfl⟩).1, fun hj => ((key _ j).2 ⟨hj, rfl⟩).1⟩
  exact ⟨s, fun i hi => ((key _ i).1 ⟨hi, rfl⟩).2.symm⟩

lemma fams_inj : Set.InjOn Fam.edges (fams n : Set (Fam n)) := by
  intro a ha b hb h
  simp only [fams, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  obtain ⟨s, e⟩ := Fam.edges_eq h
  refine Prod.ext (Equiv.ext fun i => ?_) s
  by_cases hi : i ∈ a.2
  · exact e i hi
  · rw [ha i hi, hb i (s ▸ hi)]

lemma paths_inj : Set.InjOn (fun b : Fin n × Fam n => b.2.edges) (paths n : Set (Fin n × Fam n)) := by
  rintro ⟨j, a⟩ ha ⟨l, b⟩ hb h
  simp only [paths, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  obtain ⟨s, e⟩ := Fam.edges_eq h
  obtain ⟨ja, na, fa⟩ := ha
  obtain ⟨lb, nb, fb⟩ := hb
  -- the end of the path is a target
  have target : j = l := by
    by_contra ne
    obtain ⟨i, hi⟩ := a.1.surjective j
    have ij : i ≠ j := fun h => na (h ▸ hi)
    have ia : i ∈ a.2 := by by_contra q; exact ij ((fa i q ij).symm.trans hi)
    have := fb j (s ▸ ja) ne
    exact ij (b.1.injective ((e i ia).symm.trans (hi.trans this.symm)))
  subst target
  have off (i) (hi : i ≠ j) : a.1 i = b.1 i := by
    by_cases h : i ∈ a.2
    · exact e i h
    · rw [fa i h hi, fb i (s ▸ h) hi]
  have on : a.1 j = b.1 j := by
    obtain ⟨i, hi⟩ := b.1.surjective (a.1 j)
    by_cases h : i = j
    · rw [← hi, h]
    · exact absurd (a.1.injective ((off i h).trans hi)) h
  refine Prod.ext rfl (Prod.ext (Equiv.ext fun i => ?_) s)
  by_cases h : i = j
  · rw [h]; exact on
  · exact off i h

/-! ### Counting -/

lemma card_fixing (U : Finset (Fin n)) : #{σ : Equiv.Perm (Fin n) | ∀ i ∉ U, σ i = i} = (#U).factorial := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ U)), Fintype.card_perm,
    Fintype.card_coe]

lemma choose_factorial (k : ℕ) : n.choose k*k.factorial ≤ n^k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k

lemma card_fams (k : ℕ) : #{a ∈ fams n | #a.2 = k} ≤ n^k := by
  have e : ({a ∈ fams n | #a.2 = k} : Finset (Fam n)) ⊆ (powersetCard k univ).biUnion fun T =>
      ({σ : Equiv.Perm (Fin n) | ∀ i ∉ T, σ i = i} : Finset _).image fun σ => (σ, T) := by
    rintro ⟨σ, T⟩ h
    simp only [fams, mem_filter, mem_univ, true_and] at h
    simp only [mem_biUnion, mem_powersetCard_univ, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨T, h.2, σ, h.1, rfl⟩
  refine (card_le_card e).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ k.factorial fun T hT => ?_).trans ?_))
  · refine card_image_le.trans ?_
    rw [card_fixing, mem_powersetCard_univ.1 hT]
  · rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]; exact choose_factorial k

lemma card_paths (k : ℕ) : #{b ∈ paths n | #b.2.2 = k} ≤ n*((k+1)*n^k) := by
  have e : ({b ∈ paths n | #b.2.2 = k} : Finset (Fin n × Fam n)) ⊆ (univ : Finset (Fin n)).biUnion fun j =>
      (powersetCard k univ).biUnion fun T =>
      ({σ : Equiv.Perm (Fin n) | ∀ i ∉ insert j T, σ i = i} : Finset _).image fun σ => (j, σ, T) := by
    rintro ⟨j, σ, T⟩ h
    simp only [paths, mem_filter, mem_univ, true_and] at h
    simp only [mem_biUnion, mem_powersetCard_univ, mem_image, mem_filter, mem_univ, true_and, mem_insert, not_or]
    exact ⟨j, T, h.2, σ, fun i hi => h.1.2.2 i hi.2 hi.1, rfl⟩
  refine (card_le_card e).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((k+1)*n^k) fun j _ => ?_).trans ?_))
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (k+1).factorial fun T hT => ?_).trans ?_)
    · refine card_image_le.trans ?_
      rw [card_fixing]
      exact Nat.factorial_le ((card_insert_le _ _).trans (by rw [mem_powersetCard_univ.1 hT]))
    · rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, Nat.factorial_succ]
      calc _ = (k+1)*(n.choose k*k.factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (choose_factorial k)
  · simp

/-! ### The second moments -/

/-- The coefficients of the determinant. -/
def detCoeff (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := ∑ a ∈ fams n with #a.2 = k, a.term S

/-- The part of the adjugate with a path. -/
def pathCoeff (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := ∑ b ∈ paths n with #b.2.2 = k, b.2.term S

/-- The coefficients of `cwalk`. -/
def walkCoeff (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := pathCoeff S k-k*detCoeff S k

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Matrix (Fin n) (Fin n) ℝ} {q : ℝ}

lemma sign_sq (a : Fam n) : ((Equiv.Perm.sign a.1 : ℤ):ℝ)^2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign a.1) with h | h <;> simp [h]

lemma term_moment (h : Entries P X q) {α : Type*} (s : Finset α) (f : α → Fam n) (k : ℕ) (hk : ∀ a ∈ s, #(f a).2 = k)
    (inj : Set.InjOn (fun a => (f a).edges) s) : ∫ w, (∑ a ∈ s, (f a).term (X w))^2 ∂P ≤ #s*(q/n)^k := by
  refine (h.orthogonal s (fun a => (Equiv.Perm.sign (f a).1 : ℤ)*(-1)^#(f a).2) (fun a => (f a).edges) inj).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a ha => ?_
  rw [mul_pow, sign_sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, Fam.card_edges, hk a ha, one_mul, one_mul]

omit [IsProbabilityMeasure P] in
lemma term_measurable (h : Entries P X q) (a : Fam n) : Measurable fun w => a.term (X w) :=
  (Finset.measurable_fun_prod _ fun e _ => h.measurable e.1 e.2).const_mul _

lemma term_memLp (h : Entries P X q) {α : Type*} (s : Finset α) (f : α → Fam n) :
    MemLp (fun w => ∑ a ∈ s, (f a).term (X w)) 2 P := by
  refine memLp_finsetSum s fun a _ => .of_bound (term_measurable h _).aestronglyMeasurable
    (∏ _e ∈ (f a).edges, q) (.of_forall fun w => ?_)
  have : ‖((Equiv.Perm.sign (f a).1 : ℤ):ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (f a).1) with h | h <;> simp [h]
  rw [Fam.term, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, this, one_mul, one_mul, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => h.bound w e.1 e.2

lemma count_bound {c n k : ℕ} (q : ℝ) (q0 : 0 ≤ q) (hn : 0 < n) {m : ℝ} (hc : (c:ℝ) ≤ m*n^k) :
    c*(q/n)^k ≤ m*q^k := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  calc _ ≤ m*n^k*(q/n)^k := by gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- **The coefficients of the determinant**: E a_k² ≤ qᵏ. -/
theorem fam_second_moment (h : Entries P X q) (q0 : 0 ≤ q) (hn : 0 < n) (k : ℕ) :
    ∫ w, detCoeff (X w) k^2 ∂P ≤ q^k := by
  have t := term_moment h ({a ∈ fams n | #a.2 = k}) (fun a => a) k (fun a ha => (mem_filter.1 ha).2)
    (fams_inj.mono fun a ha => (mem_filter.1 (mem_coe.1 ha)).1)
  have c : (#{a ∈ fams n | #a.2 = k} : ℝ) ≤ 1*n^k := by rw [one_mul]; exact_mod_cast card_fams k
  have := t.trans (count_bound q q0 hn c)
  rwa [one_mul] at this

lemma detCoeff_integrable (h : Entries P X q) (k : ℕ) : Integrable (fun w => detCoeff (X w) k^2) P := by
  have m : MemLp (fun w => detCoeff (X w) k) 2 P := by
    simp only [detCoeff]; exact term_memLp h _ fun a => a
  exact m.integrable_sq

lemma pathCoeff_integrable (h : Entries P X q) (k : ℕ) : Integrable (fun w => pathCoeff (X w) k^2) P := by
  have m : MemLp (fun w => pathCoeff (X w) k) 2 P := by
    have := term_memLp h ({b ∈ paths n | #b.2.2 = k}) (fun b : Fin n × Fam n => b.2)
    simp only [pathCoeff]; exact this
  exact m.integrable_sq

lemma pathCoeff_moment (h : Entries P X q) (q0 : 0 ≤ q) (hn : 0 < n) (k : ℕ) :
    ∫ w, pathCoeff (X w) k^2 ∂P ≤ n*(k+1)*q^k := by
  have t := term_moment h ({b ∈ paths n | #b.2.2 = k}) (fun b => b.2) k (fun a ha => (mem_filter.1 ha).2)
    (paths_inj.mono fun a ha => (mem_filter.1 (mem_coe.1 ha)).1)
  have c : (#{b ∈ paths n | #b.2.2 = k} : ℝ) ≤ n*(k+1)*n^k := by rw [mul_assoc]; exact_mod_cast card_paths k
  exact t.trans (count_bound q q0 hn c)

end SparseEdge.Perron
