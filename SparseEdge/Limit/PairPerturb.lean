module

public import SparseEdge.Limit.GraphScores
public import SparseEdge.Limit.PairSumModel
public import SparseEdge.Limit.PairSumMove

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.PairPerturb
open Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby Walks Perron Own WindowPencil

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {A : ∀ n, Ω n → WindowPencil}

def LocalTight (P : ∀ n, Measure (Ω n)) (A : ∀ n, Ω n → WindowPencil) :=
  ∀ R > 0, BoundedInLaw P fun n ω => (diskSize R (A n ω) : ℝ)

lemma disk_mono {R S : ℝ} (h : R ≤ S) (A : WindowPencil) : diskSize R A ≤ diskSize S A := by
  classical
  simp only [diskSize, number, codes, Multiset.length_sort, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hx => closedBall_subset_closedBall h hx)

lemma envelope (t : LocalTight P A) {ε : ℝ} (he : 0 < ε) :
    ∃ G : ∀ n, Set (Ω n), (∀ n, (P n).real (G n)ᶜ < ε) ∧
      ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ ω ∈ G n, (diskSize R (A n ω):ℝ) ≤ C := by
  classical
  obtain ⟨δ,hδ,s⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr he).ne' ℕ
  let B (j n : ℕ) (C : ℝ) := {ω | C < |(diskSize (j+1) (A n ω):ℝ)|}
  choose C hc using fun j : ℕ => t (j+1) (by positivity) (δ j) (hδ j)
  let E (n j : ℕ) := if (P n).real (B j n (C j)) ≤ δ j then B j n (C j) else ∅
  refine ⟨fun n => (⋃ j, E n j)ᶜ,fun n => ?_,fun R => ?_⟩
  · rw [compl_compl]
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr ?_).trans_eq (ENNReal.toReal_ofReal he.le)
    refine (measure_iUnion_le _).trans_lt ((tsum_le_tsum fun j => ?_).trans_lt s)
    unfold E
    split_ifs with h
    · exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp h
    simp
  · obtain ⟨j,hj⟩ := exists_nat_gt R
    refine ⟨C j,?_⟩
    filter_upwards [hc j] with n hn ω hw
    have e : E n j = B j n (C j) := ite_eq_left hn
    have m : ω ∉ B j n (C j) := fun h => hw (mem_iUnion.mpr ⟨j,e.symm ▸ h⟩)
    exact (Nat.cast_le.mpr (disk_mono (by linarith : R ≤ (j:ℝ)+1) _)).trans
      ((le_abs_self _).trans (not_lt.mp m))

/-- It suffices to work along deterministic samples whose scores converge
and whose local counts are bounded on every disk. -/
theorem by_score {X Y : ∀ n, Ω n → ℝ} (tx : BoundedInLaw P X) (t : LocalTight P A)
    (step : ∀ (s : ℕ → ℕ) (ω : ∀ n, Ω (s n)), Tendsto s atTop atTop →
      ∀ x : ℝ, Tendsto (fun n => X (s n) (ω n)) atTop (𝓝 x) →
      (∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, (diskSize R (A (s n) (ω n)):ℝ) ≤ C) →
      Tendsto (fun n => Y (s n) (ω n)) atTop (𝓝 0)) :
    Tendsto (fun x : Σ n, Ω n => Y x.1 x.2) (inProbability P atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr ?_
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨G,g,b⟩ := envelope t (half_pos hd)
  obtain ⟨K,hK⟩ := tx _ (half_pos hd)
  have ok : ∀ᶠ n in atTop, ∀ ω ∈ G n, |X n ω| ≤ K → dist (Y n ω) 0 < ε := by
    by_contra bad
    obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    push Not at h
    choose ω hw hk fail using h
    obtain ⟨x,_,u,hu,lim⟩ := (isCompact_Icc (a := -K) (b := K)).tendsto_subseq
      (x := fun n => X (s n) (ω n)) fun n => abs_le.mp (hk n)
    have st := hs.tendsto_atTop.comp hu.tendsto_atTop
    have l := step (s ∘ u) (fun n => ω (u n)) st x lim fun R => by
      obtain ⟨C,c⟩ := b R
      exact ⟨C,(st.eventually c).mono fun n hn => hn _ (hw _)⟩
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp l ε he).exists
    exact (fail (u n)).not_gt hn
  filter_upwards [ok,hK] with n hn kn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le (g n) kn).trans_eq (add_halves δ)))
  intro ω bad
  by_cases a : ω ∈ G n
  · exact .inr (lt_of_not_ge fun h => bad (hn ω a h))
  exact .inl a
end SparseEdge.Limit.PairPerturb
