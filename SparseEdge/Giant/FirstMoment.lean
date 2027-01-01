module

public import SparseEdge.Giant.Rows
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The number of vertices from which a vertex is reached

For a vertex v of O let Y be the set of the vertices of O that reach v inside O (`above`). No edge enters Y from
O \ Y, and each vertex of Y other than v has an edge into Y. With `rows_le` and a sum over the sets Y of size k this
gives, up to factors which are polynomial in k, the bound `bin m q k` for

* the probability that a branching vertex has |Y| = k, with a factor q (`branching_size`),
* the mean number of vertices v with |Y| = k (`above_size`),
* the mean number of those for which in addition the graph induced on Y is not a tree with root v (`cyclic_size`), here
  without the factor 1/q ~ n. -/
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ} {p : unitInterval} {O : Finset (Fin n)} {A : Sample n} {k : ℕ} {L : ℝ}

open Classical in
/-- The vertices which reach v inside O. -/
def above (O : Finset (Fin n)) (A : Sample n) (v : Fin n) : Finset (Fin n) := {i | Reach (inside O A) i v}

/-- The vertices that reach r do not form a tree with root r: one of them has two edges in this set, or r has one. -/
def Cyclic (O : Finset (Fin n)) (A : Sample n) (r : Fin n) : Prop :=
  ∃ i a b, inside O A i a ∧ inside O A i b ∧ a ∈ above O A r ∧ b ∈ above O A r ∧ (i = r ∨ a ≠ b)

lemma mem_above {i v : Fin n} : i ∈ above O A v ↔ Reach (inside O A) i v := by simp [above]

lemma inside_iff {i j : Fin n} : inside O A i j = true ↔ A i j ∧ i ∈ O ∧ j ∈ O := by simp [inside]

lemma self_mem_above (v : Fin n) : v ∈ above O A v := mem_above.2 (.refl _ _)

lemma above_subset {v : Fin n} (hv : v ∈ O) : above O A v ⊆ O := fun i hi => by
  rcases Relation.ReflTransGen.cases_head (mem_above.1 hi) with rfl | ⟨c, e, _⟩
  · exact hv
  · exact (inside_iff.1 e).2.1

/-- No edge enters the set. -/
lemma above_closed {v : Fin n} (hv : v ∈ O) : ∀ i ∈ O \ above O A v, ∀ j ∈ above O A v, A i j = false := by
  intro i hi j hj
  rw [mem_sdiff] at hi
  by_contra e
  exact hi.2 (mem_above.2 ((Reach.edge (inside_iff.2 ⟨by simpa using e, hi.1, above_subset hv hj⟩)).trans
    (mem_above.1 hj)))

/-- Every vertex of the set other than v has an edge into the set. -/
lemma above_some {v i : Fin n} (hi : i ∈ above O A v) (ne : i ≠ v) : ∃ j ∈ above O A v, A i j = true := by
  obtain ⟨c, e, r⟩ := (Relation.ReflTransGen.cases_head (mem_above.1 hi)).resolve_left ne
  exact ⟨c, mem_above.2 r, (inside_iff.1 e).1⟩

/-- The probability that a row has an entry is at least of order kq. -/
lemma hit_lower (hk : k*(p:ℝ) ≤ L) : k*(p:ℝ) ≤ (1+L)*hit p k := by
  have a : (1+k*(p:ℝ))*(1-(p:ℝ))^k ≤ 1 := by
    calc _ ≤ (1+(p:ℝ))^k*(1-(p:ℝ))^k := by
          gcongr
          · exact pow_nonneg (sub_nonneg.2 p.2.2) _
          · exact one_add_mul_le_pow (by linarith [p.2.1]) k
      _ = (1-(p:ℝ)^2)^k := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith [p.2.1, p.2.2]) (by nlinarith [p.2.1])
  have b := mul_le_mul_of_nonneg_right (by linarith : 1+k*(p:ℝ) ≤ 1+L) (hit_nonneg p k)
  unfold hit at b ⊢; linarith

/-- A union bound over the sets of size k and a vertex of the set. -/
lemma union_sets {E : Finset (Fin n) → Fin n → Set (Sample n)} {c : ℝ}
    (h : ∀ Y ∈ O.powersetCard k, ∀ v ∈ Y, (bernoulliMatrix n p).real (E Y v) ≤ c*(1-hit p k)^(#O-k)) :
    ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, (bernoulliMatrix n p).real (E Y v) ≤
      k*c*((#O).choose k*(1-hit p k)^(#O-k)) := by
  calc _ ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, c*(1-hit p k)^(#O-k) :=
        sum_le_sum fun Y hY => sum_le_sum fun v hv => h Y hY v hv
    _ = _ := by
        rw [sum_congr rfl fun Y hY => by rw [sum_const, (mem_powersetCard.1 hY).2], sum_const, card_powersetCard]
        simp only [nsmul_eq_mul]; ring

/-- The product of the factors if one row is special. -/
lemma prod_special {Y : Finset (Fin n)} (hY : #Y = k) {v : Fin n} (hv : v ∈ Y) (a x : ℝ) :
    ∏ i ∈ Y, (if i = v then a else x) = a*x^(k-1) := by
  rw [← mul_prod_erase _ _ hv, ite_eq_left rfl, prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi),
    prod_const, card_erase_of_mem hv, hY]

/-- The sum over the vertices v of O is a sum over the pairs of a set Y and a vertex v of Y. -/
lemma sum_sets {E : Finset (Fin n) → Fin n → Set (Sample n)} {S : Fin n → Set (Sample n)}
    (h : ∀ v ∈ O, ∀ A ∈ S v, #(above O A v) = k ∧ A ∈ E (above O A v) v) :
    ∑ v ∈ O, (bernoulliMatrix n p).real (S v) ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, (bernoulliMatrix n p).real (E Y v) := by
  rw [sum_comm' (t' := O) (s' := fun v => {Y ∈ O.powersetCard k | v ∈ Y}) fun Y v => by
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b⟩, a.1 b⟩, fun ⟨a, _⟩ => a⟩]
  refine sum_le_sum fun v hv => ?_
  refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  obtain ⟨a, b⟩ := h v hv A hA
  exact Set.mem_biUnion (x := above O A v)
    (mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨above_subset hv, a⟩, self_mem_above v⟩)) b

/-- **The mean number of branching vertices reached by k vertices.** -/
theorem branching_mean (hk : k*(p:ℝ) ≤ L) :
    ∑ v ∈ O, (bernoulliMatrix n p).real {A | Branching (inside O A) v ∧ #(above O A v) = k} ≤
      (1+L)*k^2*p*bin #O p k := by
  let P := bernoulliMatrix n p
  let F (v i : Fin n) (Y : Finset (Fin n)) : Set (Fin n → Bool) :=
    if i = v then {y | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ y a = true ∧ y b = true} else {y | ∃ j ∈ Y, y j = true}
  let E (Y : Finset (Fin n)) (v : Fin n) : Set (Sample n) :=
    {A | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ i ∈ Y, A i ∈ F v i Y}
  have x0 := hit_nonneg p k
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  calc _ ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, P.real (E Y v) := by
        refine sum_sets fun v hv A ⟨⟨a, b, ne, ea, eb, ra, rb⟩, card⟩ =>
          ⟨card, above_closed hv, fun i hi => ?_⟩
        by_cases e : i = v
        · subst e
          simp only [F, ite_true]
          exact ⟨a, mem_above.2 ra, b, mem_above.2 rb, ne, (inside_iff.1 ea).1, (inside_iff.1 eb).1⟩
        · simp only [F, e, ite_false]; exact above_some hi e
    _ ≤ k*((k*(p:ℝ))^2*hit p k^(k-1))*((#O).choose k*(1-hit p k)^(#O-k)) := by
        refine union_sets fun Y hY v hv => ?_
        obtain ⟨sub, card⟩ := mem_powersetCard.1 hY
        have := rows_le p Y sub (E := fun i => F v i Y) (c := fun i => if i = v then (k*(p:ℝ))^2 else hit p k)
          fun i _ => by
            by_cases e : i = v
            · simp only [F, e, ite_true]; rw [← card]; exact row_two p Y
            · simp only [F, e, ite_false]; rw [← card]; exact (row_some p Y).le
        rwa [prod_special card hv, card] at this
    _ ≤ _ := by
        rcases k.eq_zero_or_pos with rfl | k0
        · simp
        have e : hit p k^k = hit p k*hit p k^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel k0]
        have h := mul_le_mul_of_nonneg_right (hit_lower hk) (show 0 ≤ k^2*(p:ℝ)*hit p k^(k-1)*
          ((#O).choose k*(1-hit p k)^(#O-k)) by have := p.2.1; positivity)
        rw [bin, e]; linarith

/-- **A branching vertex reached by k vertices.** -/
theorem branching_size (hk : k*(p:ℝ) ≤ L) :
    (bernoulliMatrix n p).real {A | ∃ v, Branching (inside O A) v ∧ #(above O A v) = k} ≤
      (1+L)*k^2*p*bin #O p k := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le O (fun v => {A | Branching (inside O A) v ∧ #(above O A v) = k})).trans
      (branching_mean hk))
  rintro A ⟨v, h, hc⟩
  have hv : v ∈ O := by
    obtain ⟨a, b, _, ea, _⟩ := h
    exact (inside_iff.1 ea).2.1
  exact Set.mem_biUnion (x := v) (mem_coe.2 hv) ⟨h, hc⟩

/-- **The mean number of vertices which are reached by k vertices.** -/
theorem above_size (hk : k*(p:ℝ) ≤ L) (p0 : 0 < (p:ℝ)) :
    ∑ v ∈ O, (bernoulliMatrix n p).real {A | #(above O A v) = k} ≤ (1+L)/p*bin #O p k := by
  let F (v i : Fin n) (Y : Finset (Fin n)) : Set (Fin n → Bool) :=
    if i = v then Set.univ else {y | ∃ j ∈ Y, y j = true}
  let E (Y : Finset (Fin n)) (v : Fin n) : Set (Sample n) :=
    {A | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ i ∈ Y, A i ∈ F v i Y}
  have x0 := hit_nonneg p k
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  calc _ ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, (bernoulliMatrix n p).real (E Y v) := by
        refine sum_sets fun v hv A hA => ⟨hA, above_closed hv, fun i hi => ?_⟩
        by_cases e : i = v
        · simp [F, e]
        · simp only [F, e, ite_false]; exact above_some hi e
    _ ≤ k*(1*hit p k^(k-1))*((#O).choose k*(1-hit p k)^(#O-k)) := by
        refine union_sets fun Y hY v hv => ?_
        obtain ⟨sub, card⟩ := mem_powersetCard.1 hY
        have := rows_le p Y sub (E := fun i => F v i Y) (c := fun i => if i = v then 1 else hit p k) fun i _ => by
          by_cases e : i = v
          · simp only [F, e, ite_true]; exact measureReal_le_one
          · simp only [F, e, ite_false]; rw [← card]; exact (row_some p Y).le
        rwa [prod_special card hv, card] at this
    _ ≤ _ := by
        rcases k.eq_zero_or_pos with rfl | k0
        · have := bin_nonneg p #O 0
          have : 0 ≤ L := (by simpa using hk)
          simp only [Nat.cast_zero, zero_mul]; positivity
        have e : hit p k^k = hit p k*hit p k^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel k0]
        have h := mul_le_mul_of_nonneg_right (hit_lower hk) (show 0 ≤ (p:ℝ)⁻¹*(hit p k^(k-1)*
          ((#O).choose k*(1-hit p k)^(#O-k))) by positivity)
        rw [bin, e]
        calc _ = k*(p:ℝ)*((p:ℝ)⁻¹*(hit p k^(k-1)*((#O).choose k*(1-hit p k)^(#O-k)))) := by field_simp
          _ ≤ _ := h
          _ = _ := by ring

/-- **The mean number of those which are not the root of a tree.** -/
theorem cyclic_size (hk : k*(p:ℝ) ≤ L) :
    ∑ v ∈ O, (bernoulliMatrix n p).real {A | #(above O A v) = k ∧ Cyclic O A v} ≤ (1+L)^2*k^2*bin #O p k := by
  have L0 : 0 ≤ L := (mul_nonneg k.cast_nonneg p.2.1).trans hk
  -- the row r is the root and the row i has two entries
  let F (r i j : Fin n) (Y : Finset (Fin n)) : Set (Fin n → Bool) :=
    if j = r then (if i = r then {y | ∃ l ∈ Y, y l = true} else Set.univ)
    else if j = i then {y | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ y a = true ∧ y b = true} else {y | ∃ l ∈ Y, y l = true}
  let D (Y : Finset (Fin n)) (r i : Fin n) : Set (Sample n) :=
    {A | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ j ∈ Y, A j ∈ F r i j Y}
  let E (Y : Finset (Fin n)) (r : Fin n) : Set (Sample n) := ⋃ i ∈ Y, D Y r i
  have x0 := hit_nonneg p k
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  have two : (k*(p:ℝ))^2 ≤ (1+L)^2*hit p k^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg k.cast_nonneg p.2.1) (hit_lower hk) 2
  have one : 1 ≤ (1+L)^2 := by nlinarith
  calc _ ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, (bernoulliMatrix n p).real (E Y v) := by
        refine sum_sets fun r hr A hA => ⟨hA.1, ?_⟩
        obtain ⟨-, i, a, b, ea, eb, ha, hb, c⟩ := hA
        have hi : i ∈ above O A r := mem_above.2 ((Reach.edge ea).trans (mem_above.1 ha))
        refine Set.mem_biUnion (x := i) hi ⟨above_closed hr, fun j hj => ?_⟩
        by_cases e : j = r
        · subst e
          by_cases e' : i = j
          · subst e'; simp only [F, ite_true]; exact ⟨a, ha, (inside_iff.1 ea).1⟩
          · simp [F, e']
        by_cases e' : j = i
        · subst e'
          simp only [F, e, ite_true, ite_false]
          exact ⟨a, ha, b, hb, c.resolve_left e, (inside_iff.1 ea).1, (inside_iff.1 eb).1⟩
        · simp only [F, e, e', ite_false]; exact above_some hj e
    _ ≤ k*(k*((1+L)^2*hit p k^k))*((#O).choose k*(1-hit p k)^(#O-k)) := by
        refine union_sets fun Y hY r hr => ?_
        obtain ⟨sub, card⟩ := mem_powersetCard.1 hY
        have piece (i) (hi : i ∈ Y) : (bernoulliMatrix n p).real (D Y r i) ≤
            (1+L)^2*hit p k^k*(1-hit p k)^(#O-k) := by
          have := rows_le p Y sub (E := fun j => F r i j Y)
            (c := fun j => if j = r then (if i = r then hit p k else 1) else if j = i then (k*(p:ℝ))^2 else hit p k)
            fun j _ => by
              by_cases e : j = r
              · by_cases e' : i = r
                · simp only [F, e, e', ite_true]; rw [← card]; exact (row_some p Y).le
                · simp only [F, e, e', ite_true, ite_false]; exact measureReal_le_one
              by_cases e' : j = i
              · subst e'
                simp only [F, e, ite_true, ite_false]; rw [← card]; exact row_two p Y
              · simp only [F, e, e', ite_false]; rw [← card]; exact (row_some p Y).le
          rw [card] at this
          refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rcases eq_or_ne i r with rfl | ne
          · rw [prod_congr rfl (g := fun _ => hit p k) fun j _ => by by_cases e : j = i <;> simp [e], prod_const, card]
            exact le_mul_of_one_le_left (by positivity) one
          · have hi' : i ∈ Y.erase r := mem_erase.2 ⟨ne, hi⟩
            have k2 : 2 ≤ k := by
              rw [← card]; exact one_lt_card.2 ⟨i, hi, r, hr, ne⟩
            rw [← mul_prod_erase _ _ hr, ite_eq_left rfl, ite_eq_right ne, one_mul,
              prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj),
              prod_special (k := k-1) (by rw [card_erase_of_mem hr, card]) hi']
            calc _ ≤ (1+L)^2*hit p k^2*hit p k^(k-1-1) := by gcongr
              _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; lia
        calc _ ≤ ∑ i ∈ Y, (bernoulliMatrix n p).real (D Y r i) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ i ∈ Y, (1+L)^2*hit p k^k*(1-hit p k)^(#O-k) := sum_le_sum piece
          _ = _ := by rw [sum_const, card, nsmul_eq_mul]; ring
    _ = _ := by rw [bin]; ring

end SparseEdge.Giant
