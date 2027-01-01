module

public import SparseEdge.Giant.Digraph
public import SparseEdge.Tools.Mean
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The edges into the outer set are fresh

`mix T A B` has the entries of B on a set T of pairs and those of A elsewhere. If A and B are independent, then the
mixture has the law of A (`mix_law`). So a probability is the mean of the conditional probability given the entries
outside T (`mix_real`).

Take for T the pairs (i,j) with j ∈ O. The statement `Split A O w` depends only on the other entries. Suppose that for
each admissible O the graph induced on O has no branching vertex with probability at least 1/2. Then the events
"O belongs to a split" have probabilities whose sum is at most 2, since O is unique if the induced graph has no
branching vertex. Hence a property which fails with conditional probability at most δ for each fixed O fails for the
random set O with probability at most 2δ (`transfer`). -/
open Finset MeasureTheory
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ} {p : unitInterval}

/-- The entries of B on T, those of A elsewhere. -/
def mix (T : Fin n → Fin n → Bool) (A B : Sample n) : Sample n := fun i j => if T i j then B i j else A i j

/-- The pairs with an end in O. -/
def into (O : Finset (Fin n)) : Fin n → Fin n → Bool := fun _ j => decide (j ∈ O)

/-- A map of pairs in each coordinate. -/
private lemma pi_pair {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : ι → Ω × Ω → Ω} (h : ∀ i, MeasurePreserving (f i) (ρ.prod ρ) ρ) :
    MeasurePreserving (fun (x : (ι → Ω) × (ι → Ω)) i => f i (x.1 i, x.2 i))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ρ)) (Measure.pi fun _ => ρ) :=
  (measurePreserving_pi _ _ h).comp ((measurePreserving_arrowProdEquivProdArrow Ω Ω ι (fun _ => ρ) fun _ => ρ).symm _)

/-- **The mixture of two independent samples is a sample.** -/
theorem mix_law (T : Fin n → Fin n → Bool) : MeasurePreserving (fun x : Sample n × Sample n => mix T x.1 x.2)
    ((bernoulliMatrix n p).prod (bernoulliMatrix n p)) (bernoulliMatrix n p) := by
  refine pi_pair (f := fun i (x : (Fin n → Bool) × (Fin n → Bool)) j => if T i j then x.2 j else x.1 j) fun i =>
    pi_pair (f := fun j (x : Bool × Bool) => if T i j then x.2 else x.1) fun j => ?_
  cases T i j
  · simpa using measurePreserving_fst
  · simpa using measurePreserving_snd

/-- The probability is the mean of the conditional probability given the entries outside T. -/
lemma mix_real (T : Fin n → Fin n → Bool) (E : Set (Sample n)) : (bernoulliMatrix n p).real E =
    ∫ A, (bernoulliMatrix n p).real {B | mix T A B ∈ E} ∂bernoulliMatrix n p := by
  have m := E.toFinite.measurableSet
  rw [← (mix_law T).measureReal_preimage m.nullMeasurableSet,
    ← integral_indicator_one ((mix_law (p := p) T).measurable m), integral_prod _ .of_finite]
  exact integral_congr_ae (.of_forall fun A =>
    integral_indicator_one (s := {B | mix T A B ∈ E}) (Set.toFinite _).measurableSet)

/-- A bound for all conditional probabilities. -/
lemma mix_le (T : Fin n → Fin n → Bool) {E : Set (Sample n)} {δ : ℝ}
    (h : ∀ A, (bernoulliMatrix n p).real {B | mix T A B ∈ E} ≤ δ) : (bernoulliMatrix n p).real E ≤ δ := by
  rw [mix_real T]; integrate h; rfl

lemma inside_mix (O : Finset (Fin n)) (A B : Sample n) : inside O (mix (into O) A B) = inside O B := by
  funext i j; by_cases h : j ∈ O <;> simp [inside, mix, into, h]

lemma agree_mix (O : Finset (Fin n)) (A B : Sample n) : Agree O A (mix (into O) A B) := fun i j h => by
  simp [mix, into, h]

/-- **From fixed sets to the random set O.** -/
theorem transfer {N : Finset (Finset (Fin n))} {δ : ℝ} (hδ : 0 ≤ δ)
    (simple : ∀ O ∈ N, (bernoulliMatrix n p).real {B | ∃ v, Branching (inside O B) v} ≤ 1/2)
    {R : Finset (Fin n) → Set (Sample n)}
    (hR : ∀ O ∈ N, ∀ A w, Split A O w → (bernoulliMatrix n p).real {B | mix (into O) A B ∈ R O} ≤ δ) :
    (bernoulliMatrix n p).real {A | ∃ O ∈ N, (∃ w, Split A O w) ∧ A ∈ R O} ≤ 2*δ := by
  let P := bernoulliMatrix n p
  let S (O : Finset (Fin n)) : Set (Sample n) := {A | ∃ w, Split A O w}
  let U (O : Finset (Fin n)) : Set (Sample n) := {B | ∃ v, Branching (inside O B) v}
  have inv {O A B} : mix (into O) A B ∈ S O ↔ A ∈ S O :=
    ⟨fun ⟨w, h⟩ => ⟨w, h.congr (agree_mix O A B).symm⟩, fun ⟨w, h⟩ => ⟨w, h.congr (agree_mix O A B)⟩⟩
  have mean (O) : ∫ A, (S O).indicator 1 A ∂P = P.real (S O) := integral_indicator_one (S O).toFinite.measurableSet
  have upper (O) (hO : O ∈ N) : P.real (S O ∩ R O) ≤ P.real (S O)*δ := by
    rw [mix_real (into O), ← mean, ← integral_mul_const]
    refine FiniteMean.mono fun A => ?_
    by_cases hA : A ∈ S O
    · rw [Set.indicator_of_mem hA, Pi.one_apply, one_mul]
      obtain ⟨w, hw⟩ := hA
      refine (measureReal_mono fun B hB => ?_).trans (hR O hO A w hw)
      exact hB.2
    · rw [show {B | mix (into O) A B ∈ S O ∩ R O} = ∅ from
        Set.eq_empty_of_forall_notMem fun B hB => hA (inv.1 hB.1), measureReal_empty]
      simp [hA]
  have lower (O) (hO : O ∈ N) : P.real (S O) ≤ 2*P.real (S O \ U O) := by
    have a : P.real (S O ∩ U O) ≤ P.real (S O)*(1/2) := by
      rw [mix_real (into O), ← mean, ← integral_mul_const]
      refine FiniteMean.mono fun A => ?_
      by_cases hA : A ∈ S O
      · rw [Set.indicator_of_mem hA, Pi.one_apply, one_mul]
        refine (measureReal_mono fun B hB => ?_).trans (simple O hO)
        have := hB.2
        simpa only [U, Set.mem_ofPred_eq, inside_mix] using this
      · rw [show {B | mix (into O) A B ∈ S O ∩ U O} = ∅ from
          Set.eq_empty_of_forall_notMem fun B hB => hA (inv.1 hB.1), measureReal_empty]
        simp [hA]
    have b := measureReal_inter_add_sdiff (μ := P) (s := S O) (U O).toFinite.measurableSet
    linarith
  have disj : (N : Set (Finset (Fin n))).PairwiseDisjoint fun O => S O \ U O := by
    intro O _ O' _ ne
    refine Set.disjoint_left.2 fun A hA hA' => ne ?_
    obtain ⟨⟨w, hw⟩, u⟩ := hA
    obtain ⟨⟨w', hw'⟩, u'⟩ := hA'
    exact hw.unique hw' (not_exists.1 u) (not_exists.1 u')
  calc P.real {A | ∃ O ∈ N, (∃ w, Split A O w) ∧ A ∈ R O} ≤ P.real (⋃ O ∈ N, S O ∩ R O) :=
        by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        obtain ⟨O, hO, h⟩ := hA
        exact Set.mem_biUnion hO h
    _ ≤ ∑ O ∈ N, P.real (S O ∩ R O) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ O ∈ N, 2*δ*P.real (S O \ U O) := sum_le_sum fun O hO => (upper O hO).trans (by nlinarith [lower O hO])
    _ = 2*δ*P.real (⋃ O ∈ N, S O \ U O) := by
        rw [← mul_sum, measureReal_biUnion_finset disj fun O _ => (Set.toFinite _).measurableSet]
    _ ≤ 2*δ*1 := by gcongr; exact measureReal_le_one
    _ = 2*δ := mul_one _

end SparseEdge.Giant
