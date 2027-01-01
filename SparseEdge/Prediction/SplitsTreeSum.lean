module

public import SparseEdge.Prediction.Splits

@[expose] public section


/-! # Sums along the branches of a tree

For split times h the sets S with `within h S` < `outside h S` which contain i are the balls {k | h_ik ≤ x}. They are
nested, and the time at which one of them separates is the time at which the next one splits. So the sum of φ(within S) -
φ(outside S) over these S is a telescoping sum (`branch_sum`). It gives the correlations of the Gaussian copies
(`rowCorr_split`), and a recursion for the sum over all branches which meet a set U (`meetSum_insert`), which determines the
laws of the completions in SplitsTreeLaw.lean. The split times of copies which all separate at one time are `commonSplits`. -/
open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction

variable {ι κ : Type*} {h : ι → ι → ℝ≥0∞} {S : Finset ι} {i j : ι} {x : ℝ≥0∞}

lemma SplitTimes.comp (H : SplitTimes h) (e : κ → ι) : SplitTimes fun a b => h (e a) (e b) :=
  ⟨fun _ => H.self _, fun _ _ => H.symm _ _, fun _ _ _ => H.ultra _ _ _⟩

lemma le_within (hi : i ∈ S) (hj : j ∈ S) : h i j ≤ within h S := le_iSup₂_of_le i hi (le_iSup₂_of_le j hj le_rfl)

lemma within_le (H : ∀ i ∈ S, ∀ j ∈ S, h i j ≤ x) : within h S ≤ x := iSup₂_le fun i hi => iSup₂_le fun j hj => H i hi j hj

lemma outside_le (hi : i ∈ S) (hj : j ∉ S) : outside h S ≤ h i j := iInf₂_le_of_le i hi (iInf₂_le_of_le j hj le_rfl)

lemma le_outside (H : ∀ i ∈ S, ∀ j ∉ S, x ≤ h i j) : x ≤ outside h S := le_iInf₂ fun i hi => le_iInf₂ fun j hj => H i hi j hj

/-- A branch is a ball around each of its elements. -/
lemma mem_branch (hS : within h S < outside h S) (hi : i ∈ S) : j ∈ S ↔ h i j ≤ within h S :=
  ⟨le_within hi, fun le => by_contra fun hj => ((outside_le hi hj).trans le).not_gt hS⟩

variable [Fintype ι]

open Classical in
/-- **The telescoping sum along the branches which contain i**, up to the time t at which another completion separates. -/
theorem branch_sum (H : SplitTimes h) (φ : ℝ≥0∞ → ℝ) (i : ι) {t : ℝ≥0∞} (ht : t = ∞ ∨ ∃ j, h i j = t) :
    ∑ S, (if i ∈ S ∧ within h S < outside h S ∧ within h S < t then φ (within h S)-φ (outside h S) else 0) = φ 0-φ t := by
  induction hc : #{k | h i k < t} using Nat.strong_induction_on generalizing t with
  | _ c ih =>
  subst hc
  rcases eq_or_ne t 0 with rfl | t0
  · simp
  let D : Finset ι := {k | h i k < t}
  have mD (k) : k ∈ D ↔ h i k < t := by simp [D]
  have iD : i ∈ D := by rw [mD, H.self]; exact pos_iff_ne_zero.2 t0
  obtain ⟨j, jD, top⟩ := D.exists_max_image (h i) ⟨i, iD⟩
  have jt := (mD j).1 jD
  have w : within h D = h i j := le_antisymm (within_le fun a ha b hb => (H.ultra a b i).trans
    (max_le (by rw [H.symm]; exact top a ha) (top b hb))) (le_within iD jD)
  have o : outside h D = t := by
    refine le_antisymm ?_ (le_outside fun a ha b hb => ?_)
    · rcases ht with rfl | ⟨k, rfl⟩
      · exact le_top
      · exact outside_le iD (by simp [mD])
    · have b' := not_lt.1 (hb ∘ (mD b).2)
      exact (le_max_iff.1 (b'.trans (H.ultra i b a))).resolve_left ((mD a).1 ha).not_ge
  have rest := ih #{k | h i k < h i j} (card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨fun k hk => by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk.trans jt,
      fun e => by have : j ∈ D := jD; simp only [D, ← e] at this; simp at this⟩)) (.inr ⟨j, rfl⟩) rfl
  have term (S : Finset ι) :
      (if i ∈ S ∧ within h S < outside h S ∧ within h S < t then φ (within h S)-φ (outside h S) else 0) =
      (if S = D then φ (h i j)-φ t else 0)+
      if i ∈ S ∧ within h S < outside h S ∧ within h S < h i j then φ (within h S)-φ (outside h S) else 0 := by
    by_cases e : S = D
    · subst e; simp [w, o, iD, jt]
    rw [ite_eq_right e, zero_add]
    refine if_congr ⟨fun ⟨a, b, c⟩ => ⟨a, b, not_le.1 fun le => e ?_⟩, fun ⟨a, b, c⟩ => ⟨a, b, c.trans jt⟩⟩ rfl rfl
    ext k
    rw [mem_branch b a, mD]
    exact ⟨fun u => u.trans_lt c, fun u => (top k ((mD k).2 u)).trans le⟩
  simp only [term, sum_add_distrib, rest, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **The copies for the split times h have the correlations C(h_ij).** -/
theorem rowCorr_split_sub (H : SplitTimes h) {C : ℝ≥0∞ → ℝ} (hC : Antitone C) (i j : ι) :
    rowCorr (splitCoef C h) i j = C (h i j)-C ∞ := by
  classical
  have a := branch_sum H C i (.inl rfl)
  have b := branch_sum H C i (.inr ⟨j, rfl⟩)
  have : rowCorr (splitCoef C h) i j = (C 0-C ∞)-(C 0-C (h i j)) := by
    rw [← a, ← b, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    swap
    · simp [splitCoef, hi]
    by_cases hS : within h S < outside h S
    · have p := sub_nonneg.2 (hC hS.le)
      have t : within h S < ∞ := hS.trans_le le_top
      by_cases hj : j ∈ S
      · have := (mem_branch hS hi).1 hj
        simp [splitCoef, hi, hj, hS, t, this.not_gt, Real.mul_self_sqrt p]
      · have := not_le.1 (hj ∘ (mem_branch hS hi).2)
        simp [splitCoef, hi, hj, hS, t, this]
    · have := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (hC (not_lt.1 hS)))
      simp [splitCoef, hi, hS, this]
  rw [this]; ring

/-- The copies for the split times h have the correlations C(h_ij), for decreasing C with C(∞) = 0. -/
theorem rowCorr_split (H : SplitTimes h) {C : ℝ≥0∞ → ℝ} (hC : Antitone C) (C1 : C ∞ = 0) (i j : ι) :
    rowCorr (splitCoef C h) i j = C (h i j) := by rw [rowCorr_split_sub H hC, C1, sub_zero]

/-! ### The two correlations -/

lemma correlation_anti (m : ℕ) : Antitone (correlation m) := by
  intro s t st
  unfold correlation
  split_ifs with a b b
  · rfl
  · positivity
  · exact absurd (top_unique (b ▸ st)) a
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have := ENNReal.toReal_mono a st
    gcongr

@[simp] lemma correlation_top (m : ℕ) : correlation m ∞ = 0 := by simp [correlation]

lemma correlation_zero {m : ℕ} (hm : 0 < m) : correlation m 0 = 1 := by
  have : √(m:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  simp [correlation, this]

lemma linearCorr_anti {T : ℝ} (hT : 0 ≤ T) : Antitone (linearCorr T) := by
  intro s t st
  unfold linearCorr
  split_ifs with a b b
  · rfl
  · positivity
  · exact absurd (top_unique (b ▸ st)) a
  · have := ENNReal.toReal_mono a st
    gcongr

@[simp] lemma linearCorr_top (T : ℝ) : linearCorr T ∞ = 0 := by simp [linearCorr]

@[simp] lemma linearCorr_zero (T : ℝ) : linearCorr T 0 = 1 := by simp [linearCorr]

lemma linearCorr_eq {T : ℝ} (hT : 0 < T) {s : ℝ≥0∞} (hs : s ≤ ENNReal.ofReal T) : linearCorr T s = 1-s.toReal/T := by
  rw [linearCorr, ite_eq_right (hs.trans_lt ENNReal.ofReal_lt_top).ne, max_eq_right]
  exact sub_nonneg.2 ((div_le_one hT).2 (ENNReal.toReal_le_of_le_ofReal hT.le hs))

/-- The copies of a tree at the size m have the correlations √m/(√m+h_ij). -/
theorem rowCorr_correlation (H : SplitTimes h) (m : ℕ) (i j : ι) :
    rowCorr (splitCoef (correlation m) h) i j = correlation m (h i j) :=
  rowCorr_split H (correlation_anti m) (correlation_top m) i j

/-- The copies of a tree given the graph retained at T have the correlations 1 - h_ij/T. -/
theorem rowCorr_linear (H : SplitTimes h) {T : ℝ} (hT : 0 ≤ T) (i j : ι) :
    rowCorr (splitCoef (linearCorr T) h) i j = linearCorr T (h i j) :=
  rowCorr_split H (linearCorr_anti hT) (linearCorr_top T) i j

/-! ### Branches which meet a set -/

open Classical in
/-- The sum of φ(within S) - φ(outside S) over the branches S which meet U. -/
def meetSum (φ : ℝ≥0∞ → ℝ) (h : ι → ι → ℝ≥0∞) (U : Finset ι) : ℝ :=
  ∑ S, if (∃ i ∈ U, i ∈ S) ∧ within h S < outside h S then φ (within h S)-φ (outside h S) else 0

@[simp] lemma meetSum_empty (φ : ℝ≥0∞ → ℝ) : meetSum φ h ∅ = 0 := by simp [meetSum]

/-- **One more completion.** The new branches are those of i before it meets U. -/
theorem meetSum_insert [DecidableEq ι] (H : SplitTimes h) (φ : ℝ≥0∞ → ℝ) (i : ι) (U : Finset ι) :
    meetSum φ h (insert i U) = meetSum φ h U+(φ 0-φ (U.inf (h i))) := by
  classical
  have ht : U.inf (h i) = ∞ ∨ ∃ j, h i j = U.inf (h i) := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact .inl inf_empty
    · obtain ⟨j, -, e⟩ := U.exists_mem_eq_inf hU (h i)
      exact .inr ⟨j, e.symm⟩
  rw [← branch_sum H φ i ht, meetSum, meetSum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : within h S < outside h S
  swap
  · simp [hS]
  by_cases hi : i ∈ S
  swap
  · simp [hi]
  have key : within h S < U.inf (h i) ↔ ¬∃ j ∈ U, j ∈ S := by
    refine ⟨fun lt ⟨j, hj, jS⟩ => ((inf_le hj).trans (le_within hi jS)).not_gt lt, fun no => ?_⟩
    exact hS.trans_le (Finset.le_inf fun j hj => outside_le hi fun jS => no ⟨j, hj, jS⟩)
  by_cases c : ∃ j ∈ U, j ∈ S <;> simp [hi, hS, key, c]

/-- The sum depends only on the times between the elements of U. -/
theorem meetSum_image [Fintype κ] [DecidableEq ι] (H : SplitTimes h) (φ : ℝ≥0∞ → ℝ) (e : κ → ι) (U : Finset κ) :
    meetSum φ h (U.image e) = meetSum φ (fun a b => h (e a) (e b)) U := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U _ ih => rw [image_insert, meetSum_insert H, meetSum_insert (H.comp e), ih, inf_image]; rfl

/-- **Two groups.** If all completions of the two groups separate by the time R, and exactly at R if they are in different
groups, then the branches after R are those of the two groups, and all completions are equal between R and T. -/
theorem meetSum_groups {α β : Type*} [Fintype α] [Fintype β] {h : α ⊕ β → α ⊕ β → ℝ≥0∞} (H : SplitTimes h)
    (φ : ℝ≥0∞ → ℝ) {R T : ℝ≥0∞} (RT : R ≤ T) (across : ∀ a b, h (.inl a) (.inr b) = R) (left : ∀ a a', h (.inl a) (.inl a') ≤ R)
    (right : ∀ b b', h (.inr b) (.inr b') ≤ R) (U : Finset (α ⊕ β)) :
    meetSum (fun s => φ (min T s)) h U = (if U.Nonempty then φ R-φ T else 0)+
      (meetSum (fun s => φ (min R s)) (fun a a' => h (.inl a) (.inl a')) U.toLeft+
        meetSum (fun s => φ (min R s)) (fun b b' => h (.inr b) (.inr b')) U.toRight) := by
  classical
  have across' b a : h (.inr b) (.inl a) = R := (H.symm _ _).trans (across a b)
  have all (p q) : h p q ≤ R := by rcases p with a | b <;> rcases q with a' | b' <;> simp [*]
  have e₁ : (∅ : Finset (α ⊕ β)).toLeft = ∅ := by ext; simp
  have e₂ : (∅ : Finset (α ⊕ β)).toRight = ∅ := by ext; simp
  induction U using Finset.induction_on with
  | empty => simp [e₁, e₂]
  | insert p U _ ih =>
    rw [meetSum_insert H, ih, ite_eq_left (insert_nonempty _ _)]
    rcases U.eq_empty_or_nonempty with rfl | hU
    · rcases p with a | b
      · rw [toLeft_insert_inl, toRight_insert_inl, e₁, e₂, meetSum_insert (H.comp Sum.inl)]; simp
      · rw [toLeft_insert_inr, toRight_insert_inr, e₁, e₂, meetSum_insert (H.comp Sum.inr)]; simp
    obtain ⟨q, hq⟩ := hU
    have low : U.inf (h p) ≤ R := (inf_le hq).trans (all p q)
    rw [ite_eq_left ⟨q, hq⟩, min_eq_right (low.trans RT)]
    rcases p with a | b
    · have e : U.inf (h (.inl a)) = min R (U.toLeft.inf fun a' => h (.inl a) (.inl a')) := by
        refine le_antisymm (le_min low (Finset.le_inf fun a' ha => inf_le (mem_toLeft.1 ha))) (Finset.le_inf ?_)
        rintro (a' | b') hs
        · exact (min_le_right _ _).trans (inf_le (mem_toLeft.2 hs))
        · rw [across]; exact min_le_left _ _
      rw [toLeft_insert_inl, toRight_insert_inl, meetSum_insert (H.comp Sum.inl), e]
      simp; ring
    · have e : U.inf (h (.inr b)) = min R (U.toRight.inf fun b' => h (.inr b) (.inr b')) := by
        refine le_antisymm (le_min low (Finset.le_inf fun a' ha => inf_le (mem_toRight.1 ha))) (Finset.le_inf ?_)
        rintro (a' | b') hs
        · rw [across']; exact min_le_left _ _
        · exact (min_le_right _ _).trans (inf_le (mem_toRight.2 hs))
      rw [toLeft_insert_inr, toRight_insert_inr, meetSum_insert (H.comp Sum.inr), e]
      simp; ring

/-- One common time t. -/
theorem meetSum_common (H : SplitTimes h) (φ : ℝ≥0∞ → ℝ) {t : ℝ≥0∞} (ht : ∀ i j, i ≠ j → h i j = t) (U : Finset ι) :
    meetSum φ h U = (if U.Nonempty then φ t-φ ∞ else 0)+#U*(φ 0-φ t) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [meetSum_insert H, ih, ite_eq_left (insert_nonempty _ _), card_insert_of_notMem hi]
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp
    have : U.inf (h i) = t := (inf_congr rfl fun j hj => ht i j fun e => hi (e ▸ hj)).trans (inf_const hU t)
    rw [this, ite_eq_left hU]; push_cast; ring

/-! ### Copies which separate at one time -/

/-- All copies separate at the time t. -/
def commonSplits {ι : Type*} (t : ℝ≥0∞) (i j : ι) : ℝ≥0∞ := open Classical in if i = j then 0 else t

lemma commonSplits_ne {ι : Type*} (t : ℝ≥0∞) {i j : ι} (h : i ≠ j) : commonSplits t i j = t := ite_eq_right h

lemma commonSplits_tree {ι : Type*} (t : ℝ≥0∞) : SplitTimes (commonSplits (ι := ι) t) where
  self _ := by simp [commonSplits]
  symm i j := by unfold commonSplits; congr 1; exact propext eq_comm
  ultra i j k := by
    unfold commonSplits
    by_cases a : i = j
    · simp [a]
    · by_cases b : i = k
      · subst b; simp [a]
      · simp [a, b]

lemma commonSplits_tendsto {ι : Type*} {t : ℕ → ℝ≥0∞} {τ : ℝ≥0∞} (h : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun n => commonSplits (ι := ι) (t n)) atTop (𝓝 (commonSplits τ)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by unfold commonSplits; split_ifs <;> [exact tendsto_const_nhds; exact h]

end SparseEdge.Prediction
