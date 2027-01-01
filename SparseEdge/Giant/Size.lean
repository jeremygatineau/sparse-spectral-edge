module

public import SparseEdge.Giant.Component

@[expose] public section


/-! # The size of the giant component

The ratio n/|H| is bounded in probability (`giant_size`). So the giant component has linear size, and it is the largest one.

About pn vertices are not reached from H. A vertex of the outer set O which is reached from H is reached inside O from the
end of an edge from H to O. These edges are fresh, and the vertices of O reach only a bounded number of vertices inside O
in the mean. So the number of the vertices of O reached from H is at most K|H| (`shadow_likely`), and (1-p-o(1))n is at
most (1+K)|H|. -/
open Finset MeasureTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro MicroLaw
variable {n : ℕ} {d p : ℝ} {O : Finset (Fin n)} {A B : Sample n} {w : Fin n}

/-- The edges from H to O, each counted with the number of vertices reached from its end inside O. -/
def shadow (O H : Finset (Fin n)) (A B : Sample n) : ℝ := ∑ i ∈ H, ∑ j ∈ O, if A i j then (#(below O B j) : ℝ) else 0

open Classical in
/-- All vertices of O reached from H are counted. -/
lemma reached_le (s : Split A O w) : (#{k ∈ O | Reach A w k} : ℝ) ≤ shadow O (heart O A) A A := by
  have sub : ({k ∈ O | Reach A w k} : Finset (Fin n)) ⊆
      (heart O A).biUnion fun i => ({j ∈ O | A i j} : Finset (Fin n)).biUnion fun j => below O A j := by
    intro k hk
    obtain ⟨kO, r⟩ := mem_filter.1 hk
    have main : k ∈ O → ∃ i ∈ comp A w, ∃ j ∈ O, A i j ∧ Reach (inside O A) j k := by
      clear hk kO
      induction r with
      | refl => exact fun c => (s.not_mem c).elim
      | @tail u v r e ih =>
        intro vO
        by_cases uO : u ∈ O
        · obtain ⟨i, hi, j, hj, e', r'⟩ := ih uO
          exact ⟨i, hi, j, hj, e', r'.trans (.edge (inside_iff.2 ⟨e, uO, vO⟩))⟩
        · exact ⟨u, mem_comp.2 ⟨r, (s.above u).2 uO⟩, v, vO, e, .refl _ _⟩
    obtain ⟨i, hi, j, hj, e, r⟩ := main kO
    refine mem_biUnion.2 ⟨i, by rwa [heart_eq s], mem_biUnion.2 ⟨j, mem_filter.2 ⟨hj, e⟩, ?_⟩⟩
    rw [below, mem_above, inside_flip, reach_flip]; exact r
  calc (#{k ∈ O | Reach A w k} : ℝ) ≤ ∑ i ∈ heart O A, ∑ j ∈ ({j ∈ O | A i j} : Finset (Fin n)), (#(below O A j) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
    _ = shadow O (heart O A) A A := by simp only [shadow, sum_filter]

/-- The mean over the fresh edges. -/
lemma shadow_mean (q : unitInterval) (H : Finset (Fin n)) (B : Sample n) :
    ∫ C, shadow O H C B ∂bernoulliMatrix n q = q*(#H*pairs O B) := by
  unfold shadow
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  have one (i j : Fin n) : ∫ C : Sample n, (if C i j then (#(below O B j) : ℝ) else 0) ∂bernoulliMatrix n q =
      q*#(below O B j) := by
    rw [Perron.entry_mean q (fun x => if x then (#(below O B j) : ℝ) else 0)]; simp
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, one, ← mul_sum]
  rw [sum_const, nsmul_eq_mul, pairs]

open Classical in
/-- The number of the vertices of O reached from H is at most K|H|. -/
theorem shadow_likely (hd : 1 < d) (h : Root d p) {η : ℝ} (hη : 0 < η) : ∃ K, 0 < K ∧ ∀ᶠ n in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬∀ O w, Split A O w → (#{k ∈ O | Reach A w k} : ℝ) ≤ K*#(comp A w)} ≤ η := by
  have d0 : 0 < d := by linarith
  obtain ⟨C, C0, hC⟩ := sizes hd h (half_pos hη)
  let K := d*C*(6/η)
  have K0 : 0 < K := by positivity
  refine ⟨K, K0, ?_⟩
  have key := outer_prob (R := fun n O A => pairs O A ≤ C*n → shadow O (heart O A) A A ≤ K*#(heart O A)) hd h
    (show 0 < η/6 by positivity) one_pos ?_
  · filter_upwards [hC, key] with n h1 h2
    refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add h1 h2).trans_eq (by ring)))
    by_contra c
    rw [Set.mem_union, not_or] at c
    refine hA fun O w s => (reached_le s).trans ?_
    have := not_not.1 c.2 O w s (not_not.1 c.1 O w s)
    rw [heart_eq s] at this ⊢; exact this
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn dn O _ A w s
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  -- the entries from the complement of O to O are fresh
  refine mix_le (fun i j => decide (i ∉ O)) fun B => ?_
  have H0 : (0:ℝ) < #(heart O A) := by
    rw [heart_eq s]; exact_mod_cast card_pos.2 ⟨w, mem_comp.2 ⟨.refl _ _, .refl _ _⟩⟩
  set H := heart O A with hH
  let m (D : Sample n) := mix (into O) A (mix (fun i j => decide (i ∉ O)) B D)
  have eH (D) : heart O (m D) = H := (heart_congr (agree_mix O A _)).symm
  have eB (D) : inside O (m D) = inside O B := by
    funext i j; by_cases hi : i ∈ O <;> by_cases hj : j ∈ O <;> simp [m, inside, mix, into, hi, hj]
  have eb (D) (j) : below O (m D) j = below O B j := above_congr (by rw [inside_flip, inside_flip, eB]) j
  have es (D) : shadow O H (m D) (m D) = shadow O H D B := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have : i ∉ O := disjoint_left.1 heart_disjoint hi
    rw [eb]; simp [m, mix, into, hj, this]
  have ep (D) : pairs O (m D) = pairs O B := by simp only [pairs, eb]
  have bad (D : Sample n) (hD : ¬(pairs O (m D) ≤ C*n → shadow O (heart O (m D)) (m D) (m D) ≤ K*#(heart O (m D)))) :
      pairs O B ≤ C*n ∧ ¬shadow O H D B ≤ K*#H := by
    rwa [Classical.not_imp, eH, es, ep] at hD
  by_cases g : pairs O B ≤ C*n
  · refine (measureReal_mono (s₂ := {D | ¬shadow O H D B ≤ K*#H}) (fun D hD => (bad D hD).2) (measure_ne_top _ _)).trans
      ((markov (fun D => ?_) (by positivity)).trans ?_)
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    · rw [shadow_mean, hq, div_le_iff₀ (by positivity)]
      calc _ ≤ d/n*(#H*(C*n)) := by gcongr
        _ = η/6*(K*#H) := by simp only [K]; field_simp
  · refine (measureReal_mono (s₂ := ∅) (fun D hD => (g (bad D hD).1).elim) (measure_ne_top _ _)).trans ?_
    rw [measureReal_empty]; positivity

open Classical in
/-- **The giant component has linear size**: n/|H| is bounded in probability. -/
theorem giant_size (hd : 1 < d) (h : Root d p) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬c*n ≤ #(giant A)} ≤ η := by
  have p1 : 0 < 1-p := sub_pos.2 h.lt_one
  obtain ⟨K, K0, hK⟩ := shadow_likely hd h (half_pos hη)
  obtain ⟨C, comps⟩ := components hd h
  have ev : ∀ᶠ x in sparse d, (∃ O w, Split x.2 O w ∧ giant x.2 = comp x.2 w) ∧
      ∃ v, giant x.2 = comp x.2 v ∧ (#{i | ¬Reach x.2 v i} : ℝ) ≤ (1+p)/2*x.1 := by
    filter_upwards [giant_comp hd h, comps ((1-p)/2) (by linarith), outer_graph hd h]
      with ⟨n, A⟩ ⟨u, e, hu⟩ ⟨v, hv, _, le, small⟩ g
    dsimp only at *
    obtain ⟨b, sb, hb⟩ := (branching_iff u).1 hu
    obtain ⟨O, w, s⟩ := exists_split ⟨b, hb⟩
    refine ⟨⟨O, w, s, ?_⟩, v, ?_, ?_⟩
    · have k : Same A u w := sb.trans (s.same (g O w s).simple hb).symm
      rw [e]; ext i; rw [mem_comp, mem_comp]; exact ⟨fun h => k.symm.trans h, fun h => k.trans h⟩
    · have : v ∈ giant A := by simpa [giant] using hv
      rw [e] at this ⊢
      have k := mem_comp.1 this
      ext i; rw [mem_comp, mem_comp]; exact ⟨fun h => k.symm.trans h, fun h => k.trans h⟩
    · linarith [(abs_le.1 le).2]
  refine ⟨(1-p)/2/(1+K), by positivity, ?_⟩
  filter_upwards [hK, (eventually_inProbability.1 ev).eventually_le_const (half_pos hη)] with n h1 h2
  refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (add_halves η)))
  by_contra c
  rw [Set.mem_union, not_or] at c
  refine hA ?_
  obtain ⟨⟨O, w, s, e⟩, v, e', le⟩ := not_not.1 c.2
  have k := not_not.1 c.1 O w s
  have vw : Same A v w := by
    refine mem_comp.1 ?_
    rw [← e', e]; exact mem_comp.2 ⟨.refl _ _, .refl _ _⟩
  -- the vertices reached from H are in H or in O
  have cov : (univ : Finset (Fin n)) ⊆ ({i | ¬Reach A v i} : Finset (Fin n)) ∪ (comp A w ∪ {k ∈ O | Reach A w k}) := by
    intro i _
    simp only [mem_union, mem_filter, mem_comp]
    by_cases r : Reach A v i
    · have r := vw.2.trans r
      by_cases hi : i ∈ O
      · exact .inr (.inr ⟨hi, r⟩)
      · exact .inr (.inl ⟨r, (s.above i).2 hi⟩)
    · exact .inl ⟨mem_univ _, r⟩
  have tot : (n:ℝ) ≤ #{i | ¬Reach A v i}+(#(comp A w)+#{k ∈ O | Reach A w k}) := by
    have := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_univ, Fintype.card_fin] at this; exact_mod_cast this
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end SparseEdge.Giant
