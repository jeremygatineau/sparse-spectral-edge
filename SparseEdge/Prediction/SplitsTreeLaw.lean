module

public import SparseEdge.Prediction.SplitsTreeSum
public import SparseEdge.Prediction.SplitsInterface
public import SparseEdge.Prediction.Refresh

@[expose] public section


/-! # The laws of completions with several split times

The law of a random family of graphs is determined by the probabilities that prescribed entries are empty (`law_of_empty`).
For the completions of a tree such a probability is the product over the positions (x, y) of exp(Σ_S (φ(within S) -
φ(outside S))), φ = log(1 - p), where the sum is over the branches S which meet the set of completions with a prescribed
entry at (x, y) (`splits_empty`). SplitsTreeSum.lean has these sums. This gives the law of subfamilies (`splits_comp`), of
one completion (`splitCopy_law`), of completions with one common split time (`splits_common`), and the independence of two
groups given the graph retained at the time at which they separate (`splits_groups`, `splits_groups_mean`). -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {ι κ α β : Type} {n : ℕ} {d : ℝ≥0} {T R : ℝ≥0∞} {h : ι → ι → ℝ≥0∞}

/-! ### Probabilities of empty entries -/

/-- The entries (x, y) of the graphs i ∈ U_xy are empty. -/
def emptyAt (U : Fin n → Fin n → Finset ι) : Set (ι → Sample n) := {X | ∀ x y, ∀ i ∈ U x y, X i x y = false}

/-- The law of finitely many graphs is determined by the probabilities of empty entries. -/
theorem law_of_empty [Finite ι] {μ ν : Measure (ι → Sample n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ∀ U, μ.real (emptyAt U) = ν.real (emptyAt U)) : μ = ν := by
  classical
  refine ext_of_generate_finite (Set.range emptyAt) (le_antisymm ?_ ?_) ?_ ?_ (by simp)
  · have m (i : ι) (x y : Fin n) : Measurable[MeasurableSpace.generateFrom (Set.range (emptyAt (ι := ι) (n := n)))]
        fun X : ι → Sample n => X i x y := by
      refine @measurable_to_bool _ (.generateFrom _) _ ?_
      have : (fun X : ι → Sample n => X i x y)⁻¹' {true} =
          (emptyAt fun x' y' => if x' = x ∧ y' = y then {i} else ∅)ᶜ := by
        ext X
        simp only [emptyAt, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · intro e all; have := all x y i (by simp); simp [e] at this
        · intro no; by_contra e
          refine no fun x' y' j hj => ?_
          split_ifs at hj with c
          · obtain ⟨rfl, rfl⟩ := c; rw [mem_singleton.1 hj]; simpa using e
          · simp at hj
      rw [this]
      exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self _)).compl
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine iSup_le fun y => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    exact fun s hs => m i x y hs
  · exact MeasurableSpace.generateFrom_le fun _ _ => .of_discrete
  · rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ -
    refine ⟨fun x y => U x y ∪ V x y, ?_⟩
    ext X
    simp only [emptyAt, mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun a => ⟨fun x y i hi => a x y i (.inl hi), fun x y i hi => a x y i (.inr hi)⟩,
      fun a x y i hi => hi.elim (a.1 x y i) (a.2 x y i)⟩
  · rintro _ ⟨U, rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (H U)

open Classical in
/-- The probability that prescribed entries of one graph are empty. -/
lemma matrix_empty (q : unitInterval) (P : Fin n → Fin n → Prop) :
    (bernoulliMatrix n q).real {A | ∀ x y, P x y → A x y = false} = ∏ x, ∏ y, if P x y then 1-(q:ℝ) else 1 := by
  have e : {A : Sample n | ∀ x y, P x y → A x y = false} =
      Set.univ.pi fun x => Set.univ.pi fun y => if P x y then {false} else Set.univ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun x => forall_congr' fun y => ?_
    by_cases c : P x y <;> simp [c]
  rw [e, measureReal_def, bernoulliMatrix, Measure.pi_pi, ENNReal.toReal_prod]
  refine prod_congr rfl fun x _ => ?_
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  refine prod_congr rfl fun y _ => ?_
  by_cases c : P x y
  · rw [ite_eq_left c, ite_eq_left c, bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton _) (by simp) rfl]
    rfl
  · simp [c]

/-! ### The completions of a tree -/

/-- The logarithm of the probability that an entry of the graph retained at t is empty. -/
def emptyLog (d : ℝ≥0) (n : ℕ) (t : ℝ≥0∞) : ℝ := Real.log (1-keep d t n)

@[simp] lemma emptyLog_top (d : ℝ≥0) (n : ℕ) : emptyLog d n ∞ = 0 := by simp [emptyLog, keep]

lemma keep_pos (hn : (d:ℝ) < n) (t : ℝ≥0∞) : 0 < 1-(keep d t n : ℝ) := sub_pos.2 (retention_spec hn).1

lemma fresh_empty (hn : (d:ℝ) < n) {s t : ℝ≥0∞} (st : s ≤ t) :
    1-(fresh (keep d t n) (keep d s n) : ℝ) = Real.exp (emptyLog d n s-emptyLog d n t) := by
  rw [Real.exp_sub, emptyLog, emptyLog, Real.exp_log (keep_pos hn s), Real.exp_log (keep_pos hn t),
    eq_div_iff (keep_pos hn t).ne', mul_comm, fresh_spec (keep_anti d n st)]

lemma fresh_none {r p : unitInterval} (h : p ≤ r) : fresh r p = 0 := by
  unfold fresh
  split_ifs with c
  · have : p = r := le_antisymm h c.1
    subst this; ext; simp
  · rfl

variable [Fintype ι]

/-- **The probability that prescribed entries of the completions are empty.** -/
theorem splits_empty (hn : (d:ℝ) < n) (hT : ∀ i j, h i j ≤ T) (U : Fin n → Fin n → Finset ι) :
    (splitsFrom d T h n).real {ω | (fun i => splitCopy i ω) ∈ emptyAt U} =
      ∏ x, ∏ y, Real.exp (meetSum (fun s => emptyLog d n (min T s)) h (U x y)) := by
  classical
  have e : {ω : Finset ι → Sample n | (fun i => splitCopy i ω) ∈ emptyAt U} =
      Set.univ.pi fun S => {A | ∀ x y, (∃ i ∈ U x y, i ∈ S) → A x y = false} := by
    ext ω
    simp only [emptyAt, splitCopy, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, decide_eq_false_iff_not,
      not_exists, not_and, Bool.not_eq_true]
    exact ⟨fun a S x y ⟨i, hi, iS⟩ => a x y i hi S iS, fun a x y i hi S iS => a S x y ⟨i, hi, iS⟩⟩
  rw [e, measureReal_def, splitsFrom, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, matrix_empty, meetSum, Real.exp_sum]
  rw [prod_comm]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun y _ => prod_congr rfl fun S _ => ?_
  by_cases c : ∃ i ∈ U x y, i ∈ S
  swap
  · simp [c]
  have w : within h S ≤ T := within_le fun i _ j _ => hT i j
  by_cases b : within h S < outside h S
  · rw [ite_eq_left c, ite_eq_left ⟨c, b⟩, fresh_empty hn (le_min w b.le), min_eq_right w]
  · rw [ite_eq_left c, ite_eq_right fun a => b a.2,
      fresh_none (keep_anti d n ((min_le_right _ _).trans (not_lt.1 b)))]
    simp

omit [Fintype ι] in
/-- A probability space for a random family of graphs. -/
lemma family_prob {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ι → Sample n) : IsProbabilityMeasure (μ.map X) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite X).aemeasurable).2 inferInstance

/-- Two random families of graphs have the same law if the probabilities of empty entries agree. -/
lemma families_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ω']
    [Finite Ω'] [MeasurableSingletonClass Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : Ω → ι → Sample n} {Y : Ω' → ι → Sample n}
    (H : ∀ U, μ.real {ω | X ω ∈ emptyAt U} = ν.real {ω | Y ω ∈ emptyAt U}) : μ.map X = ν.map Y := by
  have := family_prob (μ := μ) X
  have := family_prob (μ := ν) Y
  refine law_of_empty fun U => ?_
  rw [map_measureReal_apply (measurable_of_finite X) .of_discrete, map_measureReal_apply (measurable_of_finite Y) .of_discrete]
  exact H U

/-- **Subfamilies.** The completions e(a) are the completions with the split times of the points e(a). -/
theorem splits_comp [Fintype κ] (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (e : κ → ι) :
    (splitsFrom d T h n).map (fun ω a => splitCopy (e a) ω) =
      (splitsFrom d T (fun a b => h (e a) (e b)) n).map fun ω a => splitCopy a ω := by
  classical
  refine families_eq fun U => ?_
  rw [splits_empty hn fun a b => hT _ _]
  refine Eq.trans ?_ ((splits_empty hn hT fun x y => (U x y).image e).trans
    (prod_congr rfl fun x _ => prod_congr rfl fun y _ => by rw [meetSum_image H]))
  congr 1; ext ω
  change (∀ x y, ∀ i ∈ U x y, _) ↔ ∀ x y, ∀ i ∈ (U x y).image e, _
  simp only [forall_mem_image]

omit [Fintype ι] in
lemma fill_false (A B : Sample n) (x y : Fin n) : fill A B x y = false ↔ A x y = false ∧ B x y = false :=
  Bool.or_eq_false_iff

variable [Fintype α] [Fintype β]

/-- The graph which is common to two groups between R and T, and the later branches of each of them. -/
abbrev groupsLaw (d : ℝ≥0) (T R : ℝ≥0∞) (h₁ : α → α → ℝ≥0∞) (h₂ : β → β → ℝ≥0∞) (n : ℕ) :
    Measure (Sample n × (Finset α → Sample n) × (Finset β → Sample n)) :=
  (bernoulliMatrix n (fresh (keep d T n) (keep d R n))).prod ((splitsFrom d R h₁ n).prod (splitsFrom d R h₂ n))

/-- **Independence of two groups.** Let all completions of two groups separate by the time R, and exactly at R if they are
in different groups. Then they have a common graph between the times R and T, and independent branches after R. -/
theorem splits_groups (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (RT : R ≤ T) (e₁ : α → ι) (e₂ : β → ι)
    (across : ∀ a b, h (e₁ a) (e₂ b) = R) (left : ∀ a a', h (e₁ a) (e₁ a') ≤ R) (right : ∀ b b', h (e₂ b) (e₂ b') ≤ R) :
    (splitsFrom d T h n).map (fun ω p => splitCopy (Sum.elim e₁ e₂ p) ω) =
      (groupsLaw d T R (fun a a' => h (e₁ a) (e₁ a')) (fun b b' => h (e₂ b) (e₂ b')) n).map
        fun ω => Sum.elim (fun a => fill ω.1 (splitCopy a ω.2.1)) fun b => fill ω.1 (splitCopy b ω.2.2) := by
  classical
  rw [splits_comp hn H hT (Sum.elim e₁ e₂)]
  refine families_eq fun U => ?_
  rw [splits_empty hn fun p q => hT _ _]
  have e : {ω : Sample n × (Finset α → Sample n) × (Finset β → Sample n) | Sum.elim (fun a => fill ω.1 (splitCopy a ω.2.1))
      (fun b => fill ω.1 (splitCopy b ω.2.2)) ∈ emptyAt U} = {A | ∀ x y, (U x y).Nonempty → A x y = false} ×ˢ
      ({ω | (fun a => splitCopy a ω) ∈ emptyAt fun x y => (U x y).toLeft} ×ˢ
        {ω | (fun b => splitCopy b ω) ∈ emptyAt fun x y => (U x y).toRight}) := by
    ext ω
    simp only [emptyAt, Set.mem_ofPred_eq, Set.mem_prod, mem_toLeft, mem_toRight]
    constructor
    · intro a
      refine ⟨fun x y ⟨p, hp⟩ => ?_, fun x y i hi => ?_, fun x y i hi => ?_⟩
      · have := a x y p hp
        rcases p with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, fill_false] at this <;> exact this.1
      · have := a x y _ hi; simp only [Sum.elim_inl, fill_false] at this; exact this.2
      · have := a x y _ hi; simp only [Sum.elim_inr, fill_false] at this; exact this.2
    · rintro ⟨a, b, c⟩ x y (i | i) hi
      · exact (fill_false _ _ _ _).2 ⟨a x y ⟨_, hi⟩, b x y i hi⟩
      · exact (fill_false _ _ _ _).2 ⟨a x y ⟨_, hi⟩, c x y i hi⟩
  rw [e, measureReal_prod_prod, measureReal_prod_prod, matrix_empty, splits_empty hn left, splits_empty hn right]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun x _ => prod_congr rfl fun y _ => ?_
  rw [meetSum_groups (H.comp _) (emptyLog d n) RT across left right, Real.exp_add, Real.exp_add]
  congr 1
  rw [fresh_empty hn RT]; split_ifs <;> simp

/-- **The mean of a product over two groups** is the mean over the graph retained at R of the product of the two
conditional means. -/
theorem splits_groups_mean (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (RT : R ≤ T) (e₁ : α → ι) (e₂ : β → ι)
    (across : ∀ a b, h (e₁ a) (e₂ b) = R) (left : ∀ a a', h (e₁ a) (e₁ a') ≤ R) (right : ∀ b b', h (e₂ b) (e₂ b') ≤ R)
    (f : (α → Sample n) → ℝ) (g : (β → Sample n) → ℝ) :
    ∫ ω, f (fun a => splitCopy (e₁ a) ω)*g (fun b => splitCopy (e₂ b) ω) ∂splitsFrom d T h n =
      ∫ B, (∫ ω, f (fun a => fill B (splitCopy a ω)) ∂splitsFrom d R (fun a a' => h (e₁ a) (e₁ a')) n)*
        (∫ ω, g (fun b => fill B (splitCopy b ω)) ∂splitsFrom d R (fun b b' => h (e₂ b) (e₂ b')) n)
          ∂bernoulliMatrix n (fresh (keep d T n) (keep d R n)) := by
  let F (X : α ⊕ β → Sample n) : ℝ := f (fun a => X (.inl a))*g fun b => X (.inr b)
  have := congrArg (fun μ => ∫ X, F X ∂μ) (splits_groups hn H hT RT e₁ e₂ across left right)
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_prod _ .of_finite] at this
  refine this.trans (integral_congr_ae (.of_forall fun B => ?_))
  exact integral_prod_mul (fun ω => f fun a => fill B (splitCopy a ω)) fun ω => g fun b => fill B (splitCopy b ω)

end SparseEdge.Prediction
