module

public import SparseEdge.Prediction.SplitsTreeLaw

@[expose] public section


/-! # One completion, one split time, and the graph at the root of a tree

Consequences of the laws in SplitsTreeLaw.lean. Each completion has the law of the graph (`splitCopy_law`), and completions
with one common split time t have the law of completions of the graph retained at t (`splits_common`). The completions are the unions of the graph A retained at a later
time T with the branches from T (`splits_root`), and each of them is coupled to A as the original and the retained graph
(`splits_root_joint`). -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {ι α β : Type} [Fintype ι] {n : ℕ} {d : ℝ≥0} {T R t : ℝ≥0∞} {h : ι → ι → ℝ≥0∞}

lemma fresh_zero (p : unitInterval) : fresh 0 p = p := by
  unfold fresh
  rw [dite_eq_left ⟨unitInterval.nonneg', zero_lt_one⟩]; ext; simp

lemma fresh_top (d : ℝ≥0) (p : unitInterval) : fresh (keep d ∞ n) p = p := by
  rw [show keep d ∞ n = 0 by simp [keep], fresh_zero]

/-- The completions are the branches from T = ∞. -/
lemma splitsLaw_top (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : splitsLaw d h n = splitsFrom d ∞ h n := by
  simp [splitsLaw, splitsFrom]

/-! ### One completion -/

/-- The edges of one completion after the time T. -/
theorem splitCopy_from (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (i : ι) :
    MeasurePreserving (splitCopy (n := n) i) (splitsFrom d T h n) (bernoulliMatrix n (fresh (keep d T n) (edgeProb d n))) := by
  classical
  have key : (splitsFrom d T h n).map (fun ω (_ : Unit) => splitCopy i ω) =
      (bernoulliMatrix n (fresh (keep d T n) (edgeProb d n))).map fun A _ => A := by
    rw [splits_comp hn H hT fun _ : Unit => i]
    refine families_eq fun U => ?_
    rw [splits_empty hn fun _ _ => hT _ _]
    have e : {A : Sample n | (fun _ : Unit => A) ∈ emptyAt U} = {A | ∀ x y, (U x y).Nonempty → A x y = false} := by
      ext A; exact ⟨fun a x y ⟨u, hu⟩ => a x y u hu, fun a x y u hu => a x y ⟨u, hu⟩⟩
    rw [e, matrix_empty]
    refine prod_congr rfl fun x _ => prod_congr rfl fun y _ => ?_
    rw [meetSum_common (t := ∞) (H.comp _) _ (fun a b ne => (ne rfl).elim), ← keep_zero hn.le]
    rcases (U x y).eq_empty_or_nonempty with e | e
    · simp [e]
    · have c : #(U x y) = 1 := le_antisymm (card_le_univ _) e.card_pos
      rw [ite_eq_left e, ite_eq_left e, c, fresh_empty hn zero_le]; simp
  refine ⟨.of_discrete, ?_⟩
  have := congrArg (Measure.map fun X : Unit → Sample n => X ()) key
  rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete] at this
  exact this.trans Measure.map_id

/-- **Each completion has the law of the graph.** -/
theorem splitCopy_law (hn : (d:ℝ) < n) (H : SplitTimes h) (i : ι) :
    MeasurePreserving (splitCopy (n := n) i) (splitsLaw d h n) (graphLaw d n) := by
  have := splitCopy_from (T := ∞) hn H (fun _ _ => le_top) i
  rwa [fresh_top, ← splitsLaw_top] at this

/-! ### One common split time -/

/-- **One split time.** Completions which all separate at the time t are the completions of the graph retained at t. -/
theorem splits_common (hn : (d:ℝ) < n) (H : SplitTimes h) (ht : ∀ i j, i ≠ j → h i j = t) :
    (splitsLaw d h n).map (fun ω i => splitCopy i ω) = (copiesLaw d t ι n).map fun ω i => completion i ω := by
  classical
  refine families_eq fun U => ?_
  rw [splitsLaw_top, splits_empty hn fun _ _ => le_top]
  have e : {ω : Sample n × (ι → Sample n) | (fun i => completion i ω) ∈ emptyAt U} =
      {A | ∀ x y, (U x y).Nonempty → A x y = false} ×ˢ Set.univ.pi fun i => {A | ∀ x y, i ∈ U x y → A x y = false} := by
    ext ω
    simp only [emptyAt, completion, fill_false, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun a => ⟨fun x y ⟨i, hi⟩ => (a x y i hi).1, fun i x y hi => (a x y i hi).2⟩,
      fun a x y i hi => ⟨a.1 x y ⟨i, hi⟩, a.2 i x y hi⟩⟩
  rw [e, copiesLaw, measureReal_prod_prod, matrix_empty, measureReal_def (Measure.pi _), Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, matrix_empty]
  rw [prod_comm (s := (univ : Finset ι)), ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_comm (s := (univ : Finset ι)), ← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  have q (c : ℝ) : (∏ i, @ite _ (i ∈ U x y) (Classical.propDecidable _) c 1) = c^#(U x y) :=
    (prod_subset (subset_univ _) fun i _ hi => ite_eq_right hi).symm.trans
      ((prod_congr rfl fun i hi => ite_eq_left hi).trans (prod_const c))
  rw [meetSum_common H _ ht, q, ← keep_zero hn.le, fresh_empty hn zero_le,
    Real.exp_add, Real.exp_nat_mul]
  simp only [min_eq_right le_top, emptyLog_top, sub_zero]
  congr 1
  split_ifs
  · exact Real.exp_log (keep_pos hn t)
  · simp

/-! ### The graph at the root -/

/-- The branches from T are a common graph up to the time R ≤ T and the branches from R. -/
theorem splits_tower (hn : (d:ℝ) < n) (H : SplitTimes h) (hR : ∀ i j, h i j ≤ R) (RT : R ≤ T) :
    (splitsFrom d T h n).map (fun ω i => splitCopy i ω) =
      ((bernoulliMatrix n (fresh (keep d T n) (keep d R n))).prod (splitsFrom d R h n)).map
        fun x i => fill x.1 (splitCopy i x.2) := by
  have key := splits_groups (β := Empty) hn H (fun i j => (hR i j).trans RT) RT id Empty.elim (fun _ b => b.elim) hR
    fun b => b.elim
  have := congrArg (Measure.map fun (X : ι ⊕ Empty → Sample n) i => X (.inl i)) key
  rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete] at this
  refine this.trans ?_
  have p : MeasurePreserving (Prod.map id Prod.fst : _ → Sample n × (Finset ι → Sample n))
      (groupsLaw d T R h (fun a b : Empty => h a.elim b.elim) n)
      ((bernoulliMatrix n (fresh (keep d T n) (keep d R n))).prod (splitsFrom d R h n)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  rw [← p.map_eq, Measure.map_map .of_discrete p.measurable]
  rfl

/-- **The root.** The completions are the unions of the graph retained at T with the branches from T. -/
theorem splits_root (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) :
    (splitsLaw d h n).map (fun ω i => splitCopy i ω) =
      ((bernoulliMatrix n (keep d T n)).prod (splitsFrom d T h n)).map fun x i => fill x.1 (splitCopy i x.2) := by
  rw [splitsLaw_top, splits_tower hn H hT le_top, fresh_top]

/-- The mean of a function of all completions is the mean over the graph retained at T of the conditional means. -/
theorem splits_root_mean (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (f : (ι → Sample n) → ℝ) :
    ∫ ω, f (fun i => splitCopy i ω) ∂splitsLaw d h n =
      ∫ A, ∫ ω, f (fun i => fill A (splitCopy i ω)) ∂splitsFrom d T h n ∂bernoulliMatrix n (keep d T n) := by
  have := congrArg (fun μ => ∫ X, f X ∂μ) (splits_root hn H hT)
  rwa [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_prod _ .of_finite] at this

/-- **A completion and the graph at the root** are coupled as the original and the retained graph on common uniforms. -/
theorem splits_root_joint (hn : (d:ℝ) < n) (H : SplitTimes h) (hT : ∀ i j, h i j ≤ T) (i : ι) :
    MeasurePreserving (fun x : Sample n × (Finset ι → Sample n) => (fill x.1 (splitCopy i x.2), x.1))
      ((bernoulliMatrix n (keep d T n)).prod (splitsFrom d T h n))
      (Walks.PathCoupling.joint n (edgeProb d n) (keep d T n)) :=
  (fill_joint (keep_le d T n)).comp ((MeasurePreserving.id _).prod (splitCopy_from hn H hT i))

/-! ### Two groups at the distance R -/

/-- The split times of two groups which separate at the time R. -/
def groupTimes (h₁ : α → α → ℝ≥0∞) (h₂ : β → β → ℝ≥0∞) (R : ℝ≥0∞) : α ⊕ β → α ⊕ β → ℝ≥0∞
  | .inl a, .inl a' => h₁ a a'
  | .inr b, .inr b' => h₂ b b'
  | _, _ => R

lemma groupTimes_split {h₁ : α → α → ℝ≥0∞} {h₂ : β → β → ℝ≥0∞} (H₁ : SplitTimes h₁) (H₂ : SplitTimes h₂)
    (le₁ : ∀ a a', h₁ a a' ≤ R) (le₂ : ∀ b b', h₂ b b' ≤ R) : SplitTimes (groupTimes h₁ h₂ R) where
  self := by rintro (a | b); exacts [H₁.self a, H₂.self b]
  symm := by rintro (a | b) (a' | b'); exacts [H₁.symm _ _, rfl, rfl, H₂.symm _ _]
  ultra := by
    rintro (a | b) (a' | b') (c | c) <;> simp only [groupTimes] <;>
      first | exact H₁.ultra _ _ _ | exact H₂.ultra _ _ _ | simp [le₁, le₂]

/-- **Two groups.** The mean of a product over two groups which separate at R is the mean over the graph retained at R of
the product of the conditional means. -/
theorem splits_two (hn : (d:ℝ) < n) [Fintype α] [Fintype β] {h₁ : α → α → ℝ≥0∞} {h₂ : β → β → ℝ≥0∞} (H₁ : SplitTimes h₁) (H₂ : SplitTimes h₂)
    (le₁ : ∀ a a', h₁ a a' ≤ R) (le₂ : ∀ b b', h₂ b b' ≤ R) (f : (α → Sample n) → ℝ) (g : (β → Sample n) → ℝ) :
    ∫ ω, f (fun a => splitCopy (.inl a) ω)*g (fun b => splitCopy (.inr b) ω) ∂splitsLaw d (groupTimes h₁ h₂ R) n =
      ∫ B, (∫ ω, f (fun a => fill B (splitCopy a ω)) ∂splitsFrom d R h₁ n)*
        (∫ ω, g (fun b => fill B (splitCopy b ω)) ∂splitsFrom d R h₂ n) ∂bernoulliMatrix n (keep d R n) := by
  have := splits_groups_mean (T := ∞) hn (groupTimes_split H₁ H₂ le₁ le₂) (fun _ _ => le_top) le_top Sum.inl Sum.inr
    (fun _ _ => rfl) le₁ le₂ f g
  rwa [fresh_top, ← splitsLaw_top] at this

end SparseEdge.Prediction
