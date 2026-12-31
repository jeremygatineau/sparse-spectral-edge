module

public import SparseEdge.Perron.Families

@[expose] public section


/-! # Exact coefficient moments

For a fixed set T of k columns a family is a permutation supported on T. A path
uses one further vertex j outside T, moved by the permutation. There are
(k+1)! - k! choices. Both sorts of terms together are orthogonal. -/
open Finset Matrix MeasureTheory
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks
variable {n : ℕ}

private def fixes (T : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := {σ : Equiv.Perm (Fin n) | ∀ i ∉ T, σ i = i}

lemma card_fams_eq (n k : ℕ) : #{a ∈ fams n | #a.2 = k} = n.descFactorial k := by
  let S := (powersetCard k (univ : Finset (Fin n))).sigma fixes
  have e : #{a ∈ fams n | #a.2 = k} = #S := by
    refine card_bij' (fun a _ => ⟨a.2,a.1⟩) (fun a _ => (a.2,a.1)) ?_ ?_ ?_ ?_
    · simp [S, fixes, fams, and_comm]
    · simp [S, fixes, fams, and_comm]
    · intros; rfl
    · intros; rfl
  rw [e, card_sigma, sum_congr rfl (g := fun _ => k.factorial) fun T hT => by
    rw [fixes, card_fixing, mem_powersetCard_univ.1 hT]]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Nat.descFactorial_eq_factorial_mul_choose]

private def moving (T : Finset (Fin n)) (j : Fin n) : Finset (Equiv.Perm (Fin n)) := {σ ∈ fixes (insert j T) | σ j ≠ j}

private lemma card_moving (T : Finset (Fin n)) (j : Fin n) (hj : j ∉ T) :
    #(moving T j) = #T*(#T).factorial := by
  have e : {σ ∈ fixes (insert j T) | σ j = j} = fixes T := by
    ext σ
    simp only [fixes, mem_filter, mem_univ, true_and, mem_insert, not_or]
    grind
  have h := card_filter_add_card_filter_not (s := fixes (insert j T)) (fun σ => σ j = j)
  rw [e, show #(fixes T) = _ from card_fixing T, show #(fixes (insert j T)) = _ from card_fixing _,
    card_insert_of_notMem hj, Nat.factorial_succ, add_mul, one_mul] at h
  exact Nat.add_left_cancel (h.trans (add_comm _ _))

lemma card_paths_eq (n k : ℕ) : #{b ∈ paths n | #b.2.2 = k} = k*n.descFactorial (k+1) := by
  let S := (powersetCard k (univ : Finset (Fin n))).sigma fun T => Tᶜ.sigma (moving T)
  have e : #{b ∈ paths n | #b.2.2 = k} = #S := by
    refine card_bij' (fun b _ => ⟨b.2.2,b.1,b.2.1⟩) (fun a _ => (a.2.1,a.2.2,a.1)) ?_ ?_ ?_ ?_
    · simp only [S, paths, moving, fixes, mem_sigma, mem_compl, mem_powersetCard_univ, mem_filter,
        mem_univ, true_and, mem_insert, not_or]
      grind
    · simp only [S, paths, moving, fixes, mem_sigma, mem_compl, mem_powersetCard_univ, mem_filter,
        mem_univ, true_and, mem_insert, not_or]
      grind
    · intros; rfl
    · intros; rfl
  rw [e, card_sigma, sum_congr rfl (g := fun _ => (n-k)*(k*k.factorial)) fun T hT => ?_]
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, Nat.descFactorial_succ,
      Nat.descFactorial_eq_factorial_mul_choose]
    ring
  · rw [card_sigma, sum_congr rfl (g := fun _ => #T*(#T).factorial) fun j hj => card_moving T j (mem_compl.1 hj),
      sum_const, card_compl, Fintype.card_fin, smul_eq_mul, mem_powersetCard_univ.1 hT]

private lemma separate {b : Fin n × Fam n} (hb : b ∈ paths n) {a : Fam n} (ha : a ∈ fams n) :
    b.2.edges ≠ a.edges := by
  simp only [paths, fams, mem_filter, mem_univ, true_and] at ha hb
  intro e
  obtain ⟨s,h⟩ := Fam.edges_eq e
  obtain ⟨i,hi⟩ := b.2.1.surjective b.1
  have ij : i ≠ b.1 := fun eq => hb.2.1 (eq ▸ hi)
  have ia : i ∈ b.2.2 := by by_contra q; exact ij ((hb.2.2 i q ij).symm.trans hi)
  exact ij (a.1.injective ((h i ia).symm.trans (hi.trans (ha b.1 (s ▸ hb.1)).symm)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Matrix (Fin n) (Fin n) ℝ} {q v : ℝ}

private lemma weighted (h : Entries P X q) (hv : ∀ i j, ∫ w, X w i j^2 ∂P = v)
    {α : Type*} (s : Finset α) (f : α → Fam n) (c : α → ℝ) (k : ℕ) (hk : ∀ a ∈ s, #(f a).2 = k)
    (inj : Set.InjOn (fun a => (f a).edges) s) :
    ∫ w, (∑ a ∈ s, c a*(f a).term (X w))^2 ∂P = (∑ a ∈ s, c a^2)*v^k := by
  simp only [Fam.term, ← mul_assoc]
  rw [h.orthogonal_eq _ _ _ inj, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  simp only [hv, prod_const, Fam.card_edges, hk a ha, mul_pow, sign_sq, mul_one]
  rw [← pow_mul, mul_comm k, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The determinant coefficient. -/
theorem detCoeff_exact (h : Entries P X q) (hv : ∀ i j, ∫ w, X w i j^2 ∂P = v) (k : ℕ) :
    ∫ w, detCoeff (X w) k^2 ∂P = n.descFactorial k*v^k := by
  have e := weighted h hv {a ∈ fams n | #a.2 = k} id (fun _ => 1) k
    (fun a ha => (mem_filter.1 ha).2) (fams_inj.mono (filter_subset _ _))
  simpa only [id_eq, one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_fams_eq, detCoeff] using e

/-- The coefficient of G before division by √n. -/
theorem walkCoeff_exact (h : Entries P X q) (hv : ∀ i j, ∫ w, X w i j^2 ∂P = v) (k : ℕ) (hk : k ≤ n) :
    ∫ w, walkCoeff (X w) k^2 ∂P = k*n*(n.descFactorial k:ℝ)*v^k := by
  let s := {b ∈ paths n | #b.2.2 = k}
  let t := {a ∈ fams n | #a.2 = k}
  let f : (Fin n × Fam n) ⊕ Fam n → Fam n := Sum.elim Prod.snd id
  let c : (Fin n × Fam n) ⊕ Fam n → ℝ := Sum.elim (fun _ => 1) (fun _ => -(k:ℝ))
  have sz : ∀ a ∈ s.disjSum t, #(f a).2 = k := by
    rintro (b|a) ha
    · exact (mem_filter.1 (inl_mem_disjSum.1 ha)).2
    · exact (mem_filter.1 (inr_mem_disjSum.1 ha)).2
  have inj : Set.InjOn (fun a => (f a).edges) (s.disjSum t) := by
    rintro (b|a) hb (d|e) hd he <;>
      simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, s, t, mem_filter] at hb hd
    · exact congrArg Sum.inl (paths_inj hb.1 hd.1 he)
    · exact (separate hb.1 hd.1 he).elim
    · exact (separate hd.1 hb.1 he.symm).elim
    · exact congrArg Sum.inr (fams_inj hb.1 hd.1 he)
  have eq := weighted h hv _ f c k sz inj
  simp only [sum_disjSum, f, c, Sum.elim_inl, Sum.elim_inr, id_eq, one_mul, one_pow, ← mul_sum,
    neg_mul, sum_neg_distrib, ← sub_eq_add_neg, sum_const, nsmul_eq_mul, mul_one, s, t, card_paths_eq, card_fams_eq] at eq
  refine eq.trans ?_
  rw [Nat.descFactorial_succ]
  push_cast [Nat.cast_sub hk]
  ring

/-- The common second moment for the normalized centered adjacency matrix. -/
lemma scaledMatrix_variance (d : ℝ) (p : unitInterval) (i j : Fin n) :
    ∫ A, scaledMatrix d p A i j^2 ∂bernoulliMatrix n p = (p:ℝ)*(1-p)/d^2 := by
  simp only [scaledMatrix_apply]
  rw [entry_mean p (fun x => (d⁻¹*((if x then 1 else 0)-p))^2)]
  simp [div_eq_mul_inv]; ring

/-- Both equalities and bounds for the sparse matrix. -/
theorem coefficient_moments {d : ℝ} (hd : 0 < d) (p : unitInterval) (hn : 0 < n) (hp : (p:ℝ) = d/n)
    {k : ℕ} (hk : k ≤ n) :
    let S := scaledMatrix (n := n) d (d/n)
    let m := (n.descFactorial k:ℝ)*((1-d/n)/(n*d))^k
    (∫ A, detCoeff (S A) k^2 ∂bernoulliMatrix n p) = m ∧ m ≤ (1/d)^k ∧
    (∫ A, (walkCoeff (S A) k/√n)^2 ∂bernoulliMatrix n p) = k*m ∧ k*m ≤ k*(1/d)^k := by
  intro S m
  have h := sparse_entries hd p hn hp
  have hv := scaledMatrix_variance (n := n) d p
  rw [hp] at h
  simp only [hp] at hv
  have e : d/n*(1-d/n)/d^2 = (1-d/n)/(n*d) := by field_simp
  simp only [e] at hv
  have a := detCoeff_exact h hv k
  have b := a.symm.trans_le (fam_second_moment h (by positivity) hn k)
  refine ⟨a,b,?_,mul_le_mul_of_nonneg_left b (by positivity)⟩
  unfold S m
  simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_div, walkCoeff_exact h hv k hk]
  field_simp

end SparseEdge.Perron
