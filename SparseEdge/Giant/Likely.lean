module

public import SparseEdge.Giant.Above
public import SparseEdge.Giant.Exists
public import SparseEdge.Giant.Fresh

@[expose] public section


/-! # The outer set of a random graph

Let d > 1. With high probability there is a split (`exists_split` and `branching_likely`), and |O|/n is close to p for
every split (`split_nice`). By `transfer`, a property of the entries in the columns O holds for the random set O with
high probability if it holds for every fixed set O with |O|/n close to p, with a uniform error (`outer_likely`). -/
open Finset MeasureTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {q : unitInterval} {d p l : ℝ}

/-- The number of vertices of O is close to pn. -/
def Nice (p ε : ℝ) (O : Finset (Fin n)) : Prop := |#O-p*n| ≤ ε*n

/-- The Markov inequality. -/
lemma markov {q : unitInterval} {f : Sample n → ℝ} (h : ∀ A, 0 ≤ f A) {a : ℝ} (ha : 0 < a) :
    (bernoulliMatrix n q).real {A | ¬f A ≤ a} ≤ (∫ A, f A ∂bernoulliMatrix n q)/a := by
  rw [le_div_iff₀' ha]
  have m : (bernoulliMatrix n q).real {A | ¬f A ≤ a} ≤ (bernoulliMatrix n q).real {A | a ≤ f A} :=
    measureReal_mono (fun A hA => (not_le.1 hA).le) (measure_ne_top _ _)
  exact (mul_le_mul_of_nonneg_left m ha.le).trans (mul_meas_ge_le_integral_of_nonneg (.of_forall h) .of_finite _)

/-- The filter does not see a reversal of the edges. -/
lemma flip_law : MeasurePreserving (flip (n := n)) (bernoulliMatrix n q) (bernoulliMatrix n q) :=
  Green.Micro.transpose_law q

lemma eventually_flip {P : (Σ n, Sample n) → Prop} (h : ∀ᶠ x in sparse d, P x) : ∀ᶠ x in sparse d, P ⟨x.1, flip x.2⟩ := by
  refine eventually_inProbability.2 ((eventually_inProbability.1 h).congr fun n => ?_)
  exact (flip_law.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet).symm

lemma split_card {A : Sample n} {O : Finset (Fin n)} {w : Fin n} (h : Split A O w) :
    (#O : ℝ) = n-#(above univ A w) := by
  have : above univ A w = Oᶜ := by ext i; rw [mem_above, inside_univ, h.above, mem_compl]
  rw [this, card_compl, Fintype.card_fin, Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin n))]; ring

/-- **The size of the outer set.** -/
theorem split_nice (hd : 1 < d) (h : Root d p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → Nice p ε O :=
  (branching_above hd h hε).mono fun x hx O w s => by
    have := hx w s.branching
    rw [Nice, split_card s, ← abs_neg]; convert this using 2; ring

/-- For a nice set the graph inside it is subcritical. -/
lemma Nice.sub {ε : ℝ} {O : Finset (Fin n)} (hO : Nice p ε O) (hn : 0 < n) (d0 : 0 ≤ d) (hq : (q:ℝ) = d/n) :
    #O*(q:ℝ) ≤ d*(p+ε) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a := (abs_le.1 hO).2
  rw [hq, mul_div_assoc', div_le_iff₀ n0]
  calc _ = d*#O := mul_comm _ _
    _ ≤ d*((p+ε)*n) := mul_le_mul_of_nonneg_left (by linarith) d0
    _ = _ := by ring

/-- A margin for which the graph inside a nice set is subcritical. -/
def margin (d p : ℝ) : ℝ := (1/d-p)/2

lemma margin_pos (hd : 1 < d) (h : Root d p) : 0 < margin d p := by
  have : p < 1/d := by rw [lt_div_iff₀ (by linarith), mul_comm]; exact h.sub
  unfold margin; linarith

lemma margin_sub (hd : 1 < d) : d*(p+margin d p) = (1+d*p)/2 := by unfold margin; field_simp; ring

/-- **A property of the columns O holds for the random set O**, up to a small probability. -/
theorem outer_prob (hd : 1 < d) (h : Root d p) {R : ∀ n, Finset (Fin n) → Sample n → Prop} {c : ℝ} (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) (hR : ∀ᶠ n in atTop, ∀ O : Finset (Fin n), Nice p ε O → ∀ A w, Split A O w →
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {B | ¬R n O (mix (into O) A B)} ≤ c) :
    ∀ᶠ n in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬∀ O w, Split A O w → R n O A} ≤ 3*c := by
  classical
  have d0 : 0 < d := by linarith
  have ε1 : 0 < min ε (margin d p) := lt_min hε (margin_pos hd h)
  have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
  have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
  have t : Tendsto (fun n : ℕ => heavy ((1+d*p)/2)*(d/n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat d).const_mul (heavy ((1+d*p)/2))
  filter_upwards [hR, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d,
    t.eventually_le_const one_half_pos,
    (eventually_inProbability.1 (split_nice hd h ε1)).eventually_le_const hc] with n hR hn dn small nice
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have key := transfer (n := n) (p := edgeProb d.toNNReal n) (N := {O | Nice p (min ε (margin d p)) O})
    (R := fun O => {A | ¬R n O A}) hc.le (fun O hO => ?_) fun O hO A w s => ?_
  · refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add key nice).trans_eq (by ring)))
    by_contra c
    rw [Set.mem_union, not_or] at c
    refine hA fun O w s => ?_
    by_contra r
    have N := not_not.1 c.2 O w s
    exact c.1 ⟨O, by simpa using N, ⟨w, s⟩, r⟩
  · have hO := (mem_filter.1 hO).2
    have hO : Nice p (margin d p) O := hO.trans (by gcongr; exact min_le_right _ _)
    refine (no_branching l0 l1 (by rw [← margin_sub hd]; exact hO.sub hn d0.le hq)).trans ?_
    rwa [hq]
  · have hO : Nice p ε O := (mem_filter.1 hO).2.trans (by gcongr; exact min_le_left _ _)
    exact hR O hO A w s

/-- The same with a probability that tends to one. -/
theorem outer_likely (hd : 1 < d) (h : Root d p) {R : ∀ n, Finset (Fin n) → Sample n → Prop} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (hR : ∀ᶠ n in atTop, ∀ O : Finset (Fin n), Nice p ε O →
      ∀ A w, Split A O w → (bernoulliMatrix n (edgeProb d.toNNReal n)).real {B | ¬R n O (mix (into O) A B)} ≤ δ n) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → R x.1 O x.2 := by
  refine eventually_inProbability.2 (tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun a ha => ?_⟩)
  have c0 : 0 < a/4 := by positivity
  have b := outer_prob hd h c0 hε (R := R) (by
    filter_upwards [hR, hδ.eventually_le_const c0] with n h1 h2 O hO A w s using (h1 O hO A w s).trans h2)
  filter_upwards [b] with n hn
  linarith

/-- The same if the property depends only on the graph inside O. -/
theorem outer_likely_inside (hd : 1 < d) (h : Root d p) {R : ∀ n, Finset (Fin n) → Sample n → Prop} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (cong : ∀ n O A B, inside O A = inside O B → R n O A → R n O B) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ᶠ n in atTop, ∀ O : Finset (Fin n), Nice p ε O →
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {B | ¬R n O B} ≤ δ n) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → R x.1 O x.2 :=
  outer_likely hd h hδ hε (hR.mono fun n hn O hO A w _ => by
    refine (measureReal_mono (fun B hB => ?_) (measure_ne_top _ _)).trans (hn O hO)
    exact fun c => hB (cong n O _ _ (inside_mix O A B).symm c))

/-- The same up to a small probability. -/
theorem outer_prob_inside (hd : 1 < d) (h : Root d p) {R : ∀ n, Finset (Fin n) → Sample n → Prop} {c : ℝ} (hc : 0 < c)
    (cong : ∀ n O A B, inside O A = inside O B → R n O A → R n O B) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ᶠ n in atTop, ∀ O : Finset (Fin n), Nice p ε O →
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {B | ¬R n O B} ≤ c) :
    ∀ᶠ n in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬∀ O w, Split A O w → R n O A} ≤ 3*c :=
  outer_prob hd h hc hε (hR.mono fun n hn O hO A w _ => by
    refine (measureReal_mono (fun B hB => ?_) (measure_ne_top _ _)).trans (hn O hO)
    exact fun c => hB (cong n O _ _ (inside_mix O A B).symm c))

/-- A statement holds with high probability if, for every η > 0, it holds up to a set of probability at most η. -/
lemma eventually_of_prob {R : (Σ n, Sample n) → Prop} (h : ∀ η > 0, ∃ G : (Σ n, Sample n) → Prop,
    (∀ᶠ n in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬G ⟨n, A⟩} ≤ η) ∧
      ∀ᶠ x in sparse d, G x → R x) : ∀ᶠ x in sparse d, R x := by
  refine eventually_inProbability.2 (tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun a ha => ?_⟩)
  obtain ⟨G, h1, h2⟩ := h (a/3) (by positivity)
  filter_upwards [h1, (eventually_inProbability.1 h2).eventually_le_const (show 0 < a/3 by positivity)] with n b1 b2
  calc _ ≤ (bernoulliMatrix n (edgeProb d.toNNReal n)).real ({A | ¬G ⟨n, A⟩} ∪ {A | ¬(G ⟨n, A⟩ → R ⟨n, A⟩)}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        by_cases g : G ⟨n, A⟩
        · exact .inr fun k => hA (k g)
        · exact .inl g
    _ ≤ a/3+a/3 := (measureReal_union_le _ _).trans (add_le_add b1 b2)
    _ < a := by linarith

end SparseEdge.Giant
