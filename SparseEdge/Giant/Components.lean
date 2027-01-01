module

public import SparseEdge.Giant.Likely

@[expose] public section


/-! # The strong components

Let d > 1. With high probability exactly one strong component H has more edges than vertices. The number of the vertices
that do not reach H is close to pn, and so is the number of those which are not reached from H. All other components
have at most C log n vertices (`components`).

By `outer_likely` the graph inside the outer set O has no branching vertex, and all sets of the vertices which reach a
given vertex inside O are of logarithmic size (`outer_graph`). The same holds for the reversed graph. A component
other than H lies in one of the two outer sets. -/
open Finset MeasureTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d p : ℝ} {A : Sample n}

open Classical in
/-- The strong component of v. -/
def comp (A : Sample n) (v : Fin n) : Finset (Fin n) := {i | Same A v i}

/-- The number of edges between vertices of H. -/
def edges (A : Sample n) (H : Finset (Fin n)) : ℕ := #{e ∈ H ×ˢ H | A e.1 e.2}

lemma mem_comp {v i : Fin n} : i ∈ comp A v ↔ Same A v i := by simp [comp]

lemma Same.symm {v i : Fin n} (h : Same A v i) : Same A i v := ⟨h.2, h.1⟩
lemma Same.trans {v i j : Fin n} (h : Same A v i) (k : Same A i j) : Same A v j := ⟨h.1.trans k.1, k.2.trans h.2⟩

/-- **A component has more edges than vertices if and only if it contains a branching vertex.** -/
theorem branching_iff (v : Fin n) : #(comp A v) < edges A (comp A v) ↔ ∃ u, Same A v u ∧ Branching A u := by
  classical
  let out (i : Fin n) : Finset (Fin n) := {j ∈ comp A v | A i j}
  have e : edges A (comp A v) = ∑ i ∈ comp A v, #(out i) := by
    simp only [edges, out, card_filter, sum_product]
  rw [e]
  constructor
  · intro h
    obtain ⟨u, hu, lt⟩ : ∃ u ∈ comp A v, 1 < #(out u) := by
      by_contra! c
      exact h.not_ge ((sum_le_sum c).trans_eq (by simp))
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 lt
    simp only [out, mem_filter, mem_comp] at ha hb hu
    exact ⟨u, hu, a, b, ne, ha.2, hb.2, ha.1.2.trans hu.1, hb.1.2.trans hu.1⟩
  · rintro ⟨u, hu, a, b, ne, ea, eb, ra, rb⟩
    have ma : Same A v a := ⟨hu.1.trans (.edge ea), ra.trans hu.2⟩
    have mb : Same A v b := ⟨hu.1.trans (.edge eb), rb.trans hu.2⟩
    have two : 1 < #(out u) := one_lt_card.2 ⟨a, by simp [out, mem_comp, ma, ea], b, by simp [out, mem_comp, mb, eb], ne⟩
    have one : ∀ i ∈ comp A v, 1 ≤ #(out i) := fun i hi => by
      by_cases e : i = u
      · subst e; exact two.le
      have hi := mem_comp.1 hi
      obtain ⟨c, ec, rc⟩ := (Relation.ReflTransGen.cases_head (hi.2.trans hu.1)).resolve_left e
      exact card_pos.2 ⟨c, by simpa [out, mem_comp, ec] using ⟨hi.1.trans (.edge ec), Reach.trans rc hu.2⟩⟩
    calc _ = ∑ i ∈ comp A v, 1 := by simp
      _ < _ := sum_lt_sum one ⟨u, mem_comp.2 hu, two⟩

/-- The constant in the bound for the small components. -/
def logConst (r : ℝ) : ℝ := 2/(-log r)+1

/-- The rate of decay for the graph inside the outer set. -/
def rate (d p : ℝ) : ℝ := (1+d*p)/2*exp (1-(1+d*p)/2)

lemma inside_flip (O : Finset (Fin n)) (A : Sample n) : inside O (flip A) = flip (inside O A) := by
  funext i j; simp only [inside, flip, and_comm]

lemma above_congr {O : Finset (Fin n)} {A B : Sample n} (h : inside O A = inside O B) (v : Fin n) :
    above O A v = above O B v := by unfold above; rw [h]

/-- The graph inside O: no branching vertex and logarithmic sets. -/
structure Tame (C : ℝ) (O : Finset (Fin n)) (A : Sample n) : Prop where
  simple : ∀ v, ¬Branching (inside O A) v
  above : ∀ v ∈ O, (#(above O A v) : ℝ) ≤ C*log n
  below : ∀ v ∈ O, (#(Giant.above O (flip A) v) : ℝ) ≤ C*log n

/-- The bound for a fixed set. -/
lemma tame_bound {q : unitInterval} {O : Finset (Fin n)} {l r : ℝ} (l0 : 0 < l) (l1 : l < 1) (hr : l*exp (1-l) = r)
    (sub : #O*(q:ℝ) ≤ l) (d0 : 0 < d) (hq : (q:ℝ) = d/n) (hn : 0 < n) (L1 : 1 ≤ log n) :
    (bernoulliMatrix n q).real {A | ¬Tame (logConst r) O A} ≤ heavy l*(d/n)+2*(2/d/(1-r)/n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have r0 : 0 < r := by rw [← hr]; positivity
  have r1 : r < 1 := by rw [← hr]; exact rate_lt_one l1.ne
  have c0 : 0 < -log r := neg_pos.2 (log_neg r0 r1)
  have q0 : 0 < (q:ℝ) := by rw [hq]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈2/(-log r)*log n⌉₊ := ⟨_, rfl⟩
  have K1 : (K:ℝ) ≤ logConst r*log n := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2/(-log r)*log n by positivity)).le
    rw [← hK] at this
    unfold logConst; rw [add_mul]; linarith
  have rK : r^K ≤ ((n:ℝ)^2)⁻¹ := by
    have : 2*log n ≤ K*(-log r) := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (2/(-log r)*log n)) c0.le
      rw [← hK] at this
      refine le_trans (le_of_eq ?_) this; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ c0.ne']
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow]; push_cast; linarith
  have big : (bernoulliMatrix n q).real {A | ∃ v ∈ O, K ≤ #(above O A v)} ≤ 2/d/(1-r)/n := by
    have r2 : 0 < 1-r := by linarith
    refine (above_large l0 l1 sub q0 K).trans ?_
    rw [hr]
    calc _ ≤ 2/(q:ℝ)*((n:ℝ)^2)⁻¹/(1-r) := by gcongr
      _ = _ := by rw [hq]; field_simp
  have big' : (bernoulliMatrix n q).real {A | ∃ v ∈ O, K ≤ #(above O (flip A) v)} ≤ 2/d/(1-r)/n := by
    rwa [← flip_law.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet] at big
  have simple := no_branching l0 l1 sub
  rw [hq] at simple
  calc _ ≤ (bernoulliMatrix n q).real ({A | ∃ v, Branching (inside O A) v} ∪ ({A | ∃ v ∈ O, K ≤ #(above O A v)} ∪
        {A | ∃ v ∈ O, K ≤ #(above O (flip A) v)})) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at c
        exact hA ⟨c.1, fun v hv => le_trans (by exact_mod_cast (c.2.1 v hv).le) K1,
          fun v hv => le_trans (by exact_mod_cast (c.2.2 v hv).le) K1⟩
    _ ≤ heavy l*(d/n)+(2/d/(1-r)/n+2/d/(1-r)/n) := (measureReal_union_le _ _).trans
        (add_le_add simple ((measureReal_union_le _ _).trans (add_le_add big big')))
    _ = _ := by ring

/-- **The graph inside the outer set.** -/
theorem outer_graph (hd : 1 < d) (h : Root d p) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → Tame (logConst (rate d p)) O x.2 := by
  have d0 : 0 < d := by linarith
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have lδ : Tendsto (fun n : ℕ => heavy ((1+d*p)/2)*(d/n)+2*(2/d/(1-rate d p)/n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat d).const_mul (heavy ((1+d*p)/2))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (2/d/(1-rate d p))).const_mul 2)
  refine outer_likely_inside (R := fun n => Tame (logConst (rate d p))) hd h lδ (fun n O A B e s => ?_)
    (margin_pos hd h) ?_
  · have f : inside O (flip A) = inside O (flip B) := by rw [inside_flip, inside_flip, e]
    exact ⟨by rw [← e]; exact s.simple, fun v hv => by rw [← above_congr e]; exact s.above v hv,
      fun v hv => by rw [← above_congr f]; exact s.below v hv⟩
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d, lg.eventually_ge_atTop 1]
    with n hn dn L1 O hO
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have sub := hO.sub hn d0.le hq
  rw [margin_sub hd] at sub
  exact tame_bound l0 l1 rfl sub d0 hq hn L1

/-- A component inside the outer set is small. -/
lemma comp_outer {O : Finset (Fin n)} {w v : Fin n} (s : Split A O w) (hv : v ∈ O) : comp A v ⊆ above O A v :=
  fun _ hi => mem_above.2 ((mem_comp.1 hi).2.inside s.closed ((mem_comp.1 hi).1.stays s.closed hv))

/-- The component is the same for the reversed graph. -/
lemma same_flip {v i : Fin n} : Same (flip A) v i ↔ Same A v i := by
  unfold Same; rw [reach_flip, reach_flip]; exact and_comm

/-- A branching vertex is in the component of w. -/
lemma Split.same {O : Finset (Fin n)} {w v : Fin n} (s : Split A O w) (t : ∀ v, ¬Branching (inside O A) v)
    (b : Branching A v) : Same A w v := by
  have hv : v ∉ O := fun c => t v (s.inside_branching b c)
  exact ⟨s.least v b hv, (s.above v).2 hv⟩

/-- The two outer sets belong to the same component. -/
lemma Split.same_flip {O I : Finset (Fin n)} {w w' : Fin n} (s : Split A O w) (t : ∀ v, ¬Branching (inside O A) v)
    (s' : Split (flip A) I w') : Same A w w' := by
  obtain ⟨u, hu, bu⟩ := s'.branching.flip
  exact (s.same t bu).trans (Giant.same_flip.1 hu).symm

open Classical in
/-- **The strong components of a random directed graph.** One component has more edges than vertices, and up to o(n)
errors pn vertices do not reach it and pn are not reached from it. The others have at most C log n vertices. -/
theorem components (hd : 1 < d) (h : Root d p) : ∃ C : ℝ, ∀ ε > 0, ∀ᶠ x in sparse d, ∃ v : Fin x.1,
    #(comp x.2 v) < edges x.2 (comp x.2 v) ∧
    |(#{i | ¬Reach x.2 i v} : ℝ)-p*x.1| ≤ ε*x.1 ∧ |(#{i | ¬Reach x.2 v i} : ℝ)-p*x.1| ≤ ε*x.1 ∧
    ∀ u ∉ comp x.2 v, edges x.2 (comp x.2 u) ≤ #(comp x.2 u) ∧ (#(comp x.2 u) : ℝ) ≤ C*log x.1 := by
  refine ⟨logConst (rate d p), fun ε hε => ?_⟩
  have ex : ∀ᶠ x in sparse d, ∃ O w, Split x.2 O w :=
    (branching_likely hd).mono fun _ => exists_split
  have nice := split_nice hd h hε
  filter_upwards [ex, eventually_flip ex, nice, eventually_flip nice, outer_graph hd h, eventually_flip (outer_graph hd h)]
    with ⟨n, A⟩ ⟨O, w, s⟩ ⟨I, w', s'⟩ N N' g g'
  have g := g O w s
  have g' := g' I w' s'
  have same := s.same_flip g.simple s'
  have eO : ({i | ¬Reach A i w} : Finset (Fin n)) = O := by ext i; simp [s.above]
  have eI : ({i | ¬Reach A w i} : Finset (Fin n)) = I := by
    ext i
    rw [mem_filter_univ, ← not_iff_not, ← s'.above, reach_flip, not_not]
    exact ⟨fun k => same.2.trans k, fun k => same.1.trans k⟩
  refine ⟨w, (branching_iff w).2 ⟨w, ⟨.refl _ _, .refl _ _⟩, s.branching⟩, by rw [eO]; exact N O w s,
    by rw [eI]; exact N' I w' s', fun u hu => ⟨not_lt.1 fun c => ?_, ?_⟩⟩
  · obtain ⟨y, hy, b⟩ := (branching_iff u).1 c
    exact hu (mem_comp.2 ((s.same g.simple b).trans hy.symm))
  · by_cases hO : u ∈ O
    · exact le_trans (by exact_mod_cast card_le_card (comp_outer s hO)) (g.above u hO)
    · have hI : u ∈ I := by
        rw [← eI, mem_filter_univ]; exact fun c => hu (mem_comp.2 ⟨c, (s.above u).2 hO⟩)
      have e : comp A u = comp (flip A) u := by ext i; rw [mem_comp, mem_comp, same_flip]
      rw [e]
      exact le_trans (by exact_mod_cast card_le_card (comp_outer s' hI)) (g'.above u hI)

/-! ### The giant component -/

/-- The vertices whose strong component has more edges than vertices. -/
def giant (A : Sample n) : Finset (Fin n) := {i | #(comp A i) < edges A (comp A i)}

/-- **The giant component is one strong component.** -/
theorem giant_comp (hd : 1 < d) (h : Root d p) : ∀ᶠ x in sparse d, ∃ v, giant x.2 = comp x.2 v ∧
    #(comp x.2 v) < edges x.2 (comp x.2 v) := by
  obtain ⟨C, hC⟩ := components hd h
  filter_upwards [hC 1 one_pos] with ⟨n, A⟩ ⟨v, big, _, _, small⟩
  refine ⟨v, ?_, big⟩
  ext i
  rw [giant, mem_filter_univ]
  constructor
  · intro hi; by_contra c; exact absurd (small i c).1 (not_le.2 hi)
  · intro hi
    have k := mem_comp.1 hi
    have : comp A i = comp A v := by
      ext j; rw [mem_comp, mem_comp]; exact ⟨fun h => k.trans h, fun h => k.symm.trans h⟩
    rwa [this]

section heart
variable {O : Finset (Fin n)} {A B : Sample n} {i : Fin n}

open Classical in
/-- The vertices outside O which are reached from all vertices outside O by paths outside O. -/
def heart (O : Finset (Fin n)) (A : Sample n) : Finset (Fin n) :=
  {h | h ∉ O ∧ ∀ i ∉ O, Reach (fun i j => A i j && decide (j ∉ O)) i h}

lemma heart_congr (g : Agree O A B) : heart O A = heart O B := by
  have : (fun i j => A i j && decide (j ∉ O)) = fun i j => B i j && decide (j ∉ O) := by
    funext i j
    by_cases h : j ∈ O
    · simp [h]
    · rw [g i j h]
  unfold heart; rw [this]

lemma heart_disjoint : Disjoint (heart O A) O := disjoint_left.2 fun i hi => by
  classical exact (mem_filter.1 hi).2.1

/-- For a split this is the giant component. -/
lemma heart_eq {w : Fin n} (s : Split A O w) : heart O A = comp A w := by
  have g : Agree O A (fun i j => A i j && decide (j ∉ O)) := fun i j h => by simp [h]
  ext h
  rw [mem_comp, heart]; classical
  rw [mem_filter_univ]
  constructor
  · rintro ⟨hO, r⟩
    exact ⟨(Split.reach (s.congr g).closed g.symm (r w s.not_mem) hO).1, (s.above h).2 hO⟩
  · rintro ⟨r, r'⟩
    have hO := (s.above h).1 r'
    exact ⟨hO, fun i hi => (Split.reach s.closed g (((s.above i).2 hi).trans r) hO).1⟩

end heart

end SparseEdge.Giant
