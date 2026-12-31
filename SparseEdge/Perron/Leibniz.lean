module

public import SparseEdge.Perron.Families

@[expose] public section


/-! # The expansions of the determinant and of the adjugate

`cdet_expand` and `cwalk_expand`: the polynomials D(x) = det(1-xS) and G(x) = 1ᵀadj(1-xS)1 - nD(x) have the coefficients
`detCoeff` and `walkCoeff` of `Perron/Families`. Both follow from the Leibniz formula. For the adjugate note that the sum
of its row j is the determinant with column j replaced by ones. -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : ℂ)

/-- The term of a family is a product over its set of vertices. -/
lemma Fam.term_eq (a : Fam n) : ((a.term S : ℝ):ℂ)*x^#a.2 =
    ((Equiv.Perm.sign a.1 : ℤ):ℂ)*∏ i ∈ a.2, (-x*S (a.1 i) i) := by
  have e : ∏ e ∈ a.edges, S e.1 e.2 = ∏ i ∈ a.2, S (a.1 i) i := prod_image fun _ _ _ _ h => congrArg Prod.snd h
  rw [term, e, prod_mul_distrib, prod_const, neg_pow]
  push_cast
  ring

/-- The product over the columns in U, sorted by the set of the columns where an entry of S is used. -/
lemma column_product (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*∏ i ∈ U, (1-x•cx S) (σ i) i =
      ∑ T ∈ U.powerset with ∀ i ∈ U \ T, σ i = i, ((Fam.term S (σ, T) : ℝ):ℂ)*x^#T := by
  have e (i : Fin n) : (1-x•cx S) (σ i) i = -x*S (σ i) i+if σ i = i then 1 else 0 := by
    simp [Matrix.one_apply]; ring
  simp only [e]
  rw [prod_add, sum_filter, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_ite_zero, prod_const_one, Fam.term_eq S x (σ, T)]
  split_ifs <;> simp

/-- The determinant as a sum over cycle families. -/
lemma cdet_fams : cdet S x = ∑ a ∈ fams n, ((a.term S : ℝ):ℂ)*x^#a.2 := by
  rw [cdet, Matrix.det_apply']
  simp only [column_product, fams, sum_filter, powerset_univ, mem_sdiff, mem_univ, true_and]
  rw [← univ_product_univ, sum_product]

/-- The adjugate as a sum over cycle families with one free vertex. -/
lemma adjugate_fams : ctotal (1-x•cx S).adjugate =
    ∑ j, ∑ a : Fam n with j ∉ a.2 ∧ ∀ i ∉ a.2, i ≠ j → a.1 i = i, ((a.term S : ℝ):ℂ)*x^#a.2 := by
  have row (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ∑ l, M.adjugate j l = (M.updateCol j fun _ => 1).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [ctotal]
  refine sum_congr rfl fun j _ => ?_
  rw [row, Matrix.det_apply', sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun σ _ => ?_
  have e : ∏ i, ((1-x•cx S).updateCol j fun _ => 1) (σ i) i = ∏ i ∈ univ.erase j, (1-x•cx S) (σ i) i := by
    rw [← mul_prod_erase univ _ (mem_univ j), Matrix.updateCol_self, one_mul]
    exact prod_congr rfl fun i hi => Matrix.updateCol_ne (ne_of_mem_erase hi)
  rw [e, column_product, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter, mem_powerset, subset_erase, subset_univ, true_and, mem_sdiff, mem_erase, mem_univ, and_true]
  exact and_congr_right fun _ => ⟨fun h i a b => h i ⟨b, a⟩, fun h i a => h i a.2 a.1⟩

lemma cwalk_fams : cwalk S x = ∑ b ∈ paths n, ((b.2.term S : ℝ):ℂ)*x^#b.2.2-
    ∑ a ∈ fams n, (#a.2:ℂ)*(((a.term S : ℝ):ℂ)*x^#a.2) := by
  have split (j : Fin n) : ∑ a : Fam n with j ∉ a.2 ∧ ∀ i ∉ a.2, i ≠ j → a.1 i = i, ((a.term S : ℝ):ℂ)*x^#a.2 =
      ∑ a : Fam n with j ∉ a.2 ∧ a.1 j ≠ j ∧ ∀ i ∉ a.2, i ≠ j → a.1 i = i, ((a.term S : ℝ):ℂ)*x^#a.2+
      ∑ a ∈ fams n, if j ∉ a.2 then ((a.term S : ℝ):ℂ)*x^#a.2 else 0 := by
    rw [← sum_filter, ← sum_filter_not_add_sum_filter _ (fun a : Fam n => a.1 j = j), filter_filter, filter_filter, fams,
      filter_filter]
    congr 1
    · refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
      tauto
    · refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨⟨h, f⟩, e⟩
        refine ⟨fun i hi => ?_, h⟩
        by_cases ij : i = j
        · rw [ij]; exact e
        · exact f i hi ij
      · rintro ⟨f, h⟩
        exact ⟨⟨h, fun i hi _ => f i hi⟩, f j h⟩
  have count (a : Fam n) (c : ℂ) : ∑ j, (if j ∉ a.2 then c else 0) = (n-#a.2)*c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_not, filter_mem_eq_inter, univ_inter,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (card_finset_fin_le _)]
  rw [cwalk, adjugate_fams, cdet_fams]
  simp only [split, sum_add_distrib]
  rw [sum_comm (s := univ) (t := fams n)]
  simp only [count]
  have p : ∑ j, ∑ a : Fam n with j ∉ a.2 ∧ a.1 j ≠ j ∧ ∀ i ∉ a.2, i ≠ j → a.1 i = i, ((a.term S : ℝ):ℂ)*x^#a.2 =
      ∑ b ∈ paths n, ((b.2.term S : ℝ):ℂ)*x^#b.2.2 := by
    simp only [paths, sum_filter]
    exact (Fintype.sum_prod_type (fun b : Fin n × Fam n => if b.1 ∉ b.2.2 ∧ b.2.1 b.1 ≠ b.1 ∧
      ∀ i ∉ b.2.2, i ≠ b.1 → b.2.1 i = i then ((b.2.term S : ℝ):ℂ)*x^#b.2.2 else 0)).symm
  rw [p, mul_sum, add_sub_assoc, ← sum_sub_distrib, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun a _ => by ring

lemma card_mem (T : Finset (Fin n)) : #T ∈ range (n+1) := by
  have := card_le_univ T; rw [Fintype.card_fin] at this; exact mem_range.2 (by lia)

/-- **The coefficients of det(1-xS)** are `detCoeff`. -/
theorem cdet_expand : cdet S x = ∑ k ∈ range (n+1), (detCoeff S k:ℂ)*x^k := by
  rw [cdet_fams, ← sum_fiberwise_of_maps_to fun a _ => card_mem a.2]
  refine sum_congr rfl fun k _ => ?_
  rw [detCoeff, Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]

/-- **The coefficients of `cwalk`** are `walkCoeff`. -/
theorem cwalk_expand : cwalk S x = ∑ k ∈ range (n+1), (walkCoeff S k:ℂ)*x^k := by
  rw [cwalk_fams, ← sum_fiberwise_of_maps_to (s := fams n) fun a _ => card_mem a.2,
    ← sum_fiberwise_of_maps_to (s := paths n) fun b _ => card_mem b.2.2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [walkCoeff, detCoeff, pathCoeff]
  push_cast
  rw [sub_mul, sum_mul, mul_sum, sum_mul]
  congr 1
  · exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
  · exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2, mul_assoc]

end SparseEdge.Perron
