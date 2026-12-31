module

public import SparseEdge.Exploration.Bound

@[expose] public section


/-! # From rows to both diagonal blocks of the resolvent

The first half of the diagonal of the resolvent is the second half for Q*. So if transposition of the sample gives a
matrix of the same kind, a bound for the event `HighRow` is a bound for `HighDiag` (`highDiag_tail`).

`adaptive_diagonals` applies this to the matrices without perturbation. It covers minors, a constant shift
of all entries and every intensity up to d/N, so centered and tilted matrices are special cases. -/
noncomputable section
open Filter MeasureTheory Matrix Finset
open scoped NNReal ComplexConjugate

namespace SparseEdge.Green.Micro
open SingularValues Resolvent

variable {n : ℕ} {η N c : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- If the law of Q* is again of the type for which rows are controlled, both blocks are. -/
lemma highDiag_tail {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Q : X → Mat} {R : Y → Mat} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (adj : ∀ x, R (f x) = (Q x)ᴴ) (he : 0 < η) {b : ℝ}
    (hQ : μ.real {x | HighRow (Q x) η N c} ≤ b) (hR : ν.real {y | HighRow (R y) η N c} ≤ b) :
    μ.real {x | HighDiag (Q x) η N c} ≤ 2*b := by
  have h : μ.real (f ⁻¹' {y | HighRow (R y) η N c}) ≤ ν.real {y | HighRow (R y) η N c} :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      ((Measure.le_map_apply hf.measurable.aemeasurable _).trans_eq (by rw [hf.map_eq]))
  simp only [highDiag_iff he, ← adj]
  exact (measureReal_union_le _ _).trans ((add_le_add hQ (h.trans hR)).trans_eq (two_mul b).symm)

/-- Without perturbation the row control is trivial. -/
lemma row_control_zero (Q : Mat) : RowControl 0 Q η N := fun i => by
  simp [weightedRow, rowScale, Real.sqrt_nonneg]

variable {d : ℝ≥0}

private lemma exploreShift_adjoint (d N : ℝ) (z τ : ℂ) (A : Sample n) :
    exploreShift d N (conj z) (conj τ) (fun i j => A j i) = (exploreShift d N z τ A)ᴴ := by
  ext i j
  by_cases h : i = j
  · subst h; simp [exploreShift, shifted]
  · simp [exploreShift, shifted, h, Ne.symm h]

/-- One exceptional set for both explorations, shared across shifts and widths.
The residual bound applies separately at each point of a polynomial mesh. -/
theorem adaptive_diagonals_depth_common (hd : 1 < (d:ℝ)) (T : ℝ) {α : ℝ} (hα : 0 < α)
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ N : ℕ in atTop, 0 ≤ c N ∧
    ∀ n : ℕ, n ≤ N → ∀ q : unitInterval, (N:ℝ)*q.val ≤ d →
    ∃ Bad : Set (Sample n), (bernoulliMatrix n q).real Bad ≤ 2*c N/N ∧
    ∀ z v τ : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    (bernoulliMatrix n q).real {A | A ∉ Bad ∧ HighDiag (exploreShift d N z τ A) η N (c N)} ≤
      2/(N:ℝ)^j := by
  obtain ⟨c, hc, dc, h⟩ := adaptive_perturbed_depth_common hd T α hα j hj
  refine ⟨c, hc, dc, h.mono fun N hN => ⟨hN.1, fun n hn q hq => ?_⟩⟩
  obtain ⟨Bad, hb, hr⟩ := hN.2 n hn q hq
  let tr : Sample n → Sample n := fun A i k => A k i
  have law : MeasurePreserving tr (bernoulliMatrix n q) (bernoulliMatrix n q) := transpose_law q
  have pre (S : Set (Sample n)) : (bernoulliMatrix n q).real (tr ⁻¹' S) = (bernoulliMatrix n q).real S :=
    law.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet
  refine ⟨Bad ∪ tr ⁻¹' Bad, ?_, fun z v τ hv hz ht η he => ?_⟩
  · rw [mul_div_assoc, two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hb ((pre Bad).trans_le hb))
  let E := fun z τ => {A | A ∉ Bad ∧ HighRow (exploreShift d N z τ A) η N (c N)}
  have row (z v τ : ℂ) (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ 1/(N:ℝ)^α) (ht : ‖τ‖ ≤ T) :
      (bernoulliMatrix n q).real (E z τ) ≤ 1/(N:ℝ)^j := by
    simpa only [E, add_zero, row_control_zero, true_and] using hr z v τ hv hz ht η he 0
  refine (measureReal_mono (s₂ := E z τ ∪ tr ⁻¹' E (conj z) (conj τ)) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · rintro A ⟨safe, high⟩
    rcases (highDiag_iff he _).mp high with h | h
    · exact Or.inl ⟨fun ha => safe (Or.inl ha), h⟩
    · exact Or.inr ⟨fun ha => safe (Or.inr ha), by rwa [← exploreShift_adjoint] at h⟩
  · rw [pre]
    refine (add_le_add (row z v τ hv hz ht) (row _ (conj v) _ (by simpa)
      (by rwa [← map_sub, Complex.norm_conj]) (by simpa))).trans_eq ?_
    ring

/-- **Both diagonal blocks of the resolvent**, for a matrix of size at most N with normalization N. -/
theorem adaptive_diagonals_depth (hd : 1 < (d:ℝ)) (T : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ N : ℕ in atTop, 0 ≤ c N ∧
    ∀ n : ℕ, n ≤ N → ∀ q : unitInterval, (N:ℝ)*q.val ≤ d → ∀ z v τ : ℂ, ‖v‖ = 1 →
    ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    (bernoulliMatrix n q).real {A | HighDiag (exploreShift d N z τ A) η N (c N)} ≤ 2*c N/N := by
  obtain ⟨c, hc, dc, h⟩ := adaptive_perturbed_depth hd T α hα
  refine ⟨c, hc, dc, h.mono fun N hN => ⟨hN.1, fun n hn q hq z v τ hv hz ht η he => ?_⟩⟩
  have row (z v τ : ℂ) (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ 1/(N:ℝ)^α) (ht : ‖τ‖ ≤ T) := by
    simpa only [add_zero, row_control_zero, true_and] using hN.2 n hn q hq z v τ hv hz ht η he 0
  rw [mul_div_assoc]
  refine highDiag_tail (transpose_law q) (R := exploreShift d N (conj z) (conj τ)) (fun A => ?_) he
    (row z v τ hv hz ht) (row _ (conj v) _ (by simpa) (by rwa [← map_sub, Complex.norm_conj]) (by simpa))
  exact exploreShift_adjoint _ _ _ _ _

/-- The subpower formulation used by the trace and noise estimates. -/
theorem adaptive_diagonals (hd : 1 < (d:ℝ)) (T : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ N : ℕ in atTop, 0 ≤ c N ∧
    ∀ n : ℕ, n ≤ N → ∀ q : unitInterval, (N:ℝ)*q.val ≤ d → ∀ z v τ : ℂ, ‖v‖ = 1 →
    ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    (bernoulliMatrix n q).real {A | HighDiag (exploreShift d N z τ A) η N (c N)} ≤ 2*c N/N := by
  obtain ⟨c,hc,_,h⟩ := adaptive_diagonals_depth hd T hα
  exact ⟨c,hc,h⟩

end SparseEdge.Green.Micro
