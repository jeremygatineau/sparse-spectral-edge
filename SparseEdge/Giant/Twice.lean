module

public import SparseEdge.Giant.Components

@[expose] public section


/-! # At most one surplus edge

Let Y be the set of the vertices of O that reach r inside O. Each vertex of Y other than r has an edge into Y. We say
that Y has two surplus edges if this remains true after two edges inside Y are removed (`Twice`). For a given set Y of k
vertices and two given edges the rows have this property with probability at most q² x^(k-1), where x = `hit q k`, and
there are at most k⁴ pairs of edges. So the mean number of vertices r with this property is at most C q if the graph
inside O is subcritical (`twice_few`), and with high probability there are none in the outer set (`outer_once`). -/
open Finset MeasureTheory ProbabilityTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {p : unitInterval} {O : Finset (Fin n)} {A : Sample n} {k : ℕ} {L : ℝ}

/-- The set of the vertices that reach r has two edges more than a tree. -/
def Twice (O : Finset (Fin n)) (A : Sample n) (r : Fin n) : Prop :=
  ∃ e₁ e₂ : Fin n × Fin n, e₁ ≠ e₂ ∧ (∀ e, e = e₁ ∨ e = e₂ → A e.1 e.2 ∧ e.1 ∈ above O A r ∧ e.2 ∈ above O A r) ∧
    ∀ j ∈ above O A r, j ≠ r → ∃ l ∈ above O A r, A j l ∧ (j, l) ≠ e₁ ∧ (j, l) ≠ e₂

/-- Entries which are one on S and zero on T. -/
lemma cylinder_two {S T : Finset (Fin n)} (dis : Disjoint S T) :
    (row n p).real {y | (∀ j ∈ S, y j = true) ∧ ∀ j ∈ T, y j = false} = (p:ℝ)^#S*(1-(p:ℝ))^#T := by
  have e : {y : Fin n → Bool | (∀ j ∈ S, y j = true) ∧ ∀ j ∈ T, y j = false} =
      Set.pi Set.univ fun j => if j ∈ S then {true} else if j ∈ T then {false} else Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, ← forall_and]
    refine forall_congr' fun j => ?_
    by_cases h : j ∈ S
    · simp [h, disjoint_left.1 dis h]
    · by_cases h' : j ∈ T <;> simp [h, h']
  have t (j) : (bernoulliMeasure true false p (if j ∈ S then {true} else if j ∈ T then {false} else Set.univ)).toReal =
      (if j ∈ S then (p:ℝ) else 1)*(if j ∈ T then 1-(p:ℝ) else 1) := by
    by_cases h : j ∈ S
    · simp [h, disjoint_left.1 dis h]
    · by_cases h' : j ∈ T <;> simp [h, h']
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [t]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const]

/-- A row with given entries in T and one more entry in Y. -/
lemma row_extra (T Y : Finset (Fin n)) :
    (row n p).real {y | (∀ j ∈ T, y j = true) ∧ ∃ l ∈ Y \ T, y l = true} ≤ (p:ℝ)^#T*hit p #Y := by
  have a := cylinder_two (p := p) (disjoint_empty_right T)
  have b := cylinder_two (p := p) (disjoint_sdiff (s := T) (t := Y))
  have c : {y : Fin n → Bool | (∀ j ∈ T, y j = true) ∧ ∃ l ∈ Y \ T, y l = true} =
      {y | (∀ j ∈ T, y j = true) ∧ ∀ j ∈ (∅ : Finset (Fin n)), y j = false} \
        {y | (∀ j ∈ T, y j = true) ∧ ∀ j ∈ Y \ T, y j = false} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, notMem_empty, false_imp_iff, implies_true, and_true, not_and,
      not_forall, Bool.not_eq_false]
    exact ⟨fun ⟨u, l, hl, v⟩ => ⟨u, fun _ => ⟨l, hl, v⟩⟩, fun ⟨u, v⟩ => ⟨u, by obtain ⟨l, hl, w⟩ := v u; exact ⟨l, hl, w⟩⟩⟩
  have sub : {y : Fin n → Bool | (∀ j ∈ T, y j = true) ∧ ∀ j ∈ Y \ T, y j = false} ⊆
      {y | (∀ j ∈ T, y j = true) ∧ ∀ j ∈ (∅ : Finset (Fin n)), y j = false} := fun y hy => ⟨hy.1, by simp⟩
  rw [c, measureReal_sdiff sub (Set.toFinite _).measurableSet, a, b, card_empty, pow_zero,
    mul_one, ← mul_one_sub, hit]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.2 p.2.2) (sub_le_self _ p.2.1)
    (card_le_card (sdiff_subset : Y \ T ⊆ Y))) 1) (pow_nonneg p.2.1 _)

/-- **The mean number of sets with two surplus edges.** -/
theorem twice_size (hk : k*(p:ℝ) ≤ L) :
    ∑ r ∈ O, (bernoulliMatrix n p).real {A | #(above O A r) = k ∧ Twice O A r} ≤ (1+L)*k^4*p*bin #O p k := by
  let T (e₁ e₂ : Fin n × Fin n) (Y : Finset (Fin n)) (j : Fin n) : Finset (Fin n) :=
    {l ∈ Y | (j, l) ∈ ({e₁, e₂} : Finset (Fin n × Fin n))}
  let F (r : Fin n) (e₁ e₂ : Fin n × Fin n) (Y : Finset (Fin n)) (j : Fin n) : Set (Fin n → Bool) :=
    {y | (∀ l ∈ T e₁ e₂ Y j, y l = true) ∧ (j ≠ r → ∃ l ∈ Y \ T e₁ e₂ Y j, y l = true)}
  let D (Y : Finset (Fin n)) (r : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)) : Set (Sample n) :=
    {A | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ j ∈ Y, A j ∈ F r e.1 e.2 Y j}
  let E (Y : Finset (Fin n)) (r : Fin n) : Set (Sample n) := ⋃ e ∈ (Y ×ˢ Y).offDiag, D Y r e
  have x0 := hit_nonneg p k
  have p0 := p.2.1
  have y0 : 0 ≤ 1-hit p k := sub_nonneg.2 (hit_le_one p k)
  calc _ ≤ ∑ Y ∈ O.powersetCard k, ∑ v ∈ Y, (bernoulliMatrix n p).real (E Y v) := by
        refine sum_sets fun r hr A hA => ⟨hA.1, ?_⟩
        obtain ⟨-, e₁, e₂, ne, he, rest⟩ := hA
        have h1 := he e₁ (.inl rfl)
        have h2 := he e₂ (.inr rfl)
        refine Set.mem_biUnion (x := (e₁, e₂)) (mem_coe.2 (mem_offDiag.2 ⟨mem_product.2 h1.2, mem_product.2 h2.2, ne⟩))
          ⟨above_closed hr, fun j hj => ⟨fun l hl => ?_, fun jr => ?_⟩⟩
        · have := (mem_filter.1 hl).2
          rw [mem_insert, mem_singleton] at this
          exact (he (j, l) this).1
        · obtain ⟨l, hl, a, b, c⟩ := rest j hj jr
          exact ⟨l, mem_sdiff.2 ⟨hl, fun h => by
            have := (mem_filter.1 h).2
            rw [mem_insert, mem_singleton] at this
            exact this.elim b c⟩, a⟩
    _ ≤ k*(k^4*((p:ℝ)^2*hit p k^(k-1)))*((#O).choose k*(1-hit p k)^(#O-k)) := by
        refine union_sets fun Y hY r hr => ?_
        obtain ⟨sub, card⟩ := mem_powersetCard.1 hY
        have piece (e) (he : e ∈ (Y ×ˢ Y).offDiag) : (bernoulliMatrix n p).real (D Y r e) ≤
            (p:ℝ)^2*hit p k^(k-1)*(1-hit p k)^(#O-k) := by
          obtain ⟨m1, m2, ne⟩ := mem_offDiag.1 he
          have := rows_le p Y sub (E := F r e.1 e.2 Y)
            (c := fun j => (p:ℝ)^#(T e.1 e.2 Y j)*(if j = r then 1 else hit p k)) fun j _ => by
              by_cases c : j = r
              · subst c
                have := cylinder_two (p := p) (disjoint_empty_right (T e.1 e.2 Y j))
                simpa [F] using this.le
              · simp only [F, c, ne_eq, not_false_eq_true, true_imp_iff, ite_false]
                rw [← card]; exact row_extra _ _
          have total : ∑ j ∈ Y, #(T e.1 e.2 Y j) = 2 := by
            rw [← card_pair ne]
            simp only [T, card_filter]
            rw [← sum_product' Y Y fun j l => if (j, l) ∈ ({e.1, e.2} : Finset (Fin n × Fin n)) then 1 else 0,
              ← card_filter]
            congr 1; ext x
            simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rwa [prod_mul_distrib, prod_pow_eq_pow_sum, total, prod_special card hr, one_mul, card] at this
        have num : (#(Y ×ˢ Y).offDiag : ℝ) ≤ k^4 := by
          have : #(Y ×ˢ Y).offDiag ≤ k^4 := by
            rw [offDiag_card, card_product, card]; exact (Nat.sub_le _ _).trans (by ring_nf; rfl)
          exact_mod_cast this
        calc _ ≤ ∑ e ∈ (Y ×ˢ Y).offDiag, (bernoulliMatrix n p).real (D Y r e) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ e ∈ (Y ×ˢ Y).offDiag, (p:ℝ)^2*hit p k^(k-1)*(1-hit p k)^(#O-k) := sum_le_sum piece
          _ = #(Y ×ˢ Y).offDiag*((p:ℝ)^2*hit p k^(k-1)*(1-hit p k)^(#O-k)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ k^4*((p:ℝ)^2*hit p k^(k-1)*(1-hit p k)^(#O-k)) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        rcases k.eq_zero_or_pos with rfl | k0
        · simp
        have e : hit p k^k = hit p k*hit p k^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel k0]
        have h := mul_le_mul_of_nonneg_right (hit_lower hk) (show 0 ≤ k^4*(p:ℝ)*hit p k^(k-1)*
          ((#O).choose k*(1-hit p k)^(#O-k)) by positivity)
        rw [bin, e]; linarith

/-- The constant: the sum of 2k⁴r^k. -/
def heavier (l : ℝ) : ℝ := ∑' k : ℕ, 2*((k:ℝ)^4*(l*exp (1-l))^k)

/-- **Few sets have two surplus edges.** -/
theorem twice_few {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (hO : #O*(p:ℝ) ≤ l) :
    (bernoulliMatrix n p).real {A | ∃ r ∈ O, Twice O A r} ≤ heavier l*p := by
  have r0 : 0 ≤ l*exp (1-l) := by positivity
  have p0 := p.2.1
  have sm : Summable fun k : ℕ => 2*((k:ℝ)^4*(l*exp (1-l))^k) := by
    have : ‖l*exp (1-l)‖ < 1 := by rw [Real.norm_of_nonneg r0]; exact rate_lt_one l1.ne
    exact Summable.mul_left 2 (summable_pow_mul_geometric_of_norm_lt_one 4 this)
  calc _ ≤ ∑ r ∈ O, ∑ k ∈ range (#O+1), (bernoulliMatrix n p).real {A | #(above O A r) = k ∧ Twice O A r} := by
        refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun v _ => measureReal_biUnion_finset_le _ _))
        obtain ⟨r, hr, h⟩ := hA
        exact Set.mem_biUnion hr (Set.mem_biUnion (x := #(above O A r))
          (mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (card_le_card (above_subset hr))))) ⟨rfl, h⟩)
    _ = ∑ k ∈ range (#O+1), ∑ r ∈ O, (bernoulliMatrix n p).real {A | #(above O A r) = k ∧ Twice O A r} := sum_comm
    _ ≤ ∑ k ∈ range (#O+1), 2*((k:ℝ)^4*(l*exp (1-l))^k)*p := by
        refine sum_le_sum fun k hk => ?_
        have hk := Nat.le_of_lt_succ (mem_range.1 hk)
        have small : k*(p:ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) p0).trans (hO.trans l1.le)
        refine (twice_size small).trans ?_
        calc _ ≤ (1+1)*(k:ℝ)^4*p*(l*exp (1-l))^k := by gcongr; exact bin_sub l0 l1 hO k
          _ = _ := by ring
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sm.sum_le_tsum _ fun k _ => by positivity) p0

lemma twice_congr {A B : Sample n} (h : inside O A = inside O B) {r : Fin n} (hr : r ∈ O) (t : Twice O A r) :
    Twice O B r := by
  have a := above_congr h r
  have e {i j} (hi : i ∈ above O A r) (hj : j ∈ above O A r) (ij : A i j) : B i j := by
    have : inside O A i j := inside_iff.2 ⟨ij, above_subset hr hi, above_subset hr hj⟩
    rw [h] at this; exact (inside_iff.1 this).1
  obtain ⟨e₁, e₂, ne, he, rest⟩ := t
  refine ⟨e₁, e₂, ne, fun e' h' => ?_, fun j hj jr => ?_⟩
  · obtain ⟨x, y, z⟩ := he e' h'; rw [← a]; exact ⟨e y z x, y, z⟩
  · rw [← a] at hj ⊢
    obtain ⟨l, hl, x, y⟩ := rest j hj jr
    exact ⟨l, hl, e hj hl x, y⟩

/-- **The outer set has no vertex with two surplus edges.** -/
theorem outer_once {d p : ℝ} (hd : 1 < d) (h : Root d p) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → ∀ r ∈ O, ¬Twice O x.2 r ∧ ¬Twice O (flip x.2) r := by
  have d0 : 0 < d := by linarith
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have lδ : Tendsto (fun n : ℕ => 2*(heavier ((1+d*p)/2)*(d/n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat d).const_mul (heavier ((1+d*p)/2))).const_mul 2
  refine outer_likely_inside (R := fun n O A => ∀ r ∈ O, ¬Twice O A r ∧ ¬Twice O (flip A) r) hd h lδ
    (fun n O A B e s r hr => ?_) (margin_pos hd h) ?_
  · have f : inside O (flip A) = inside O (flip B) := by rw [inside_flip, inside_flip, e]
    exact ⟨fun t => (s r hr).1 (twice_congr e.symm hr t), fun t => (s r hr).2 (twice_congr f.symm hr t)⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn dn O hO
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have sub := hO.sub hn d0.le hq
  rw [margin_sub hd] at sub
  have a := twice_few l0 l1 sub
  have b := a
  rw [← flip_law.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet] at b
  rw [hq] at a b
  calc _ ≤ (bernoulliMatrix n (edgeProb d.toNNReal n)).real ({A | ∃ r ∈ O, Twice O A r} ∪
        {A | ∃ r ∈ O, Twice O (flip A) r}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and] at c
        exact hA fun r hr => ⟨c.1 r hr, c.2 r hr⟩
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add a b).trans_eq (by ring))

end SparseEdge.Giant
