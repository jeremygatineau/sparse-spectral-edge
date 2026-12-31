module

public import SparseEdge.Exploration.Diagonal
public import SparseEdge.Exploration.Tilted
public import SparseEdge.Noise.GaussianControl

@[expose] public section


/-! # The diagonal bound for the tilted matrix with Gaussian noise

For a fixed sample of the noise the bound for perturbed matrices applies, as long as the noise satisfies the
row control. For a fixed sample of the bits the row control fails with small probability
(`gaussian_control`). This bounds the diagonal block of the second index. Transposing both samples gives a
matrix of the same kind, with conjugated noise, and therefore the other block (`noisy_diagonals`). -/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Drift
open Green.Micro SingularValues Resolvent
variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The complex conjugate noise. -/
def conjugated (N : Noise) : Noise where
  c := N.c
  e := fun i => conj (N.e i)
  unit := by simpa using N.unit
  iso B := by
    have h := N.iso (B.compl₁₂ Complex.conjAe.toLinearMap Complex.conjAe.toLinearMap)
    simp only [LinearMap.compl₁₂_apply] at h
    change (∑ a, ∑ b, B (conj (N.e a*N.e b)) (conj (N.e a*N.e b))) =
      ∑ a, B (conj (N.e a)) (conj (N.e a)) at h
    simpa only [map_mul] using h

/-- Transposition of the bits and of the noise. -/
def transposed (N : Noise) (x : Sample n × Gauss n N) : Sample n × Gauss n (conjugated N) :=
  (fun i j => x.1 j i, fun p => x.2 (p.2.1, p.1, p.2.2))

/-- Transposition preserves the joint law of bits and noise. -/
lemma transposed_law (q : unitInterval) (N : Noise) :
    MeasurePreserving (transposed N) ((bernoulliMatrix n q).prod (std _))
      ((bernoulliMatrix n q).prod (std _)) := by
  let e : Equiv.Perm (Fin n × Fin n × Fin N.c) :=
    ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
  have h : MeasurePreserving (fun g : Gauss n N => fun p => g (e p)) (std _) (std _) :=
    (measurePreserving_piCongrLeft (fun _ => ProbabilityTheory.gaussianReal 0 1) e).symm
  exact (show MeasurePreserving _ (bernoulliMatrix n q) (bernoulliMatrix n q) from transpose_law q).prod h

/-- Transposing the samples gives the adjoint matrix. -/
lemma transposed_adjoint (d s : ℝ) (z : ℂ) (N : Noise) (t : ℝ) (x : Sample n × Gauss n N) :
    tiltedQ d s (conj z) (transposed N x).1 + perturb (conjugated N) t (transposed N x).2 =
      (tiltedQ d s z x.1 + perturb N t x.2)ᴴ := by
  ext i j : 1
  by_cases h : i = j
  · subst h; simp [transposed, tiltedQ, shifted, perturb, Noise.mat, conjugated]; rfl
  · simp [transposed, tiltedQ, shifted, perturb, Noise.mat, conjugated, h, Ne.symm h]; rfl

/-- The event of a large diagonal entry is measurable. -/
lemma diag_meas {X : Type*} [MeasurableSpace X] {Q : X → Mat}
    (hq : ∀ i j, Measurable fun x => Q x i j) (η c : ℝ) :
    MeasurableSet {x | HighDiag (Q x) η n c} := by
  simp only [HighDiag, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_lt ?_
    (Complex.measurable_im.comp (measurable_res hq i i))
  exact measurable_const.mul (((measurable_const.add (measurable_reg hq)).div_const _).add_const _)

/-- One block: condition on the noise where it satisfies the row control, and on the bits elsewhere. -/
lemma noisy_row (μ : Measure (Sample n)) [IsProbabilityMeasure μ] (N : Noise) (t : ℝ) (k : ℕ)
    (Q : Sample n → Mat) (he : 0 < η) {c b : ℝ} (hb : 0 ≤ b)
    (h : ∀ W, μ.real {A | RowControl W (Q A + W) η n ∧ HighRow (Q A + W) η n c} ≤ b) :
    (μ.prod (std _)).real {x : Sample n × Gauss n N | HighRow (Q x.1 + perturb N t x.2) η n c} ≤
      b + n*(momC (k+1)*(n*t^2)^(k+1)) := by
  let ν := std (Fin n × Fin n × Fin N.c)
  let W := fun x : Sample n × Gauss n N => perturb N t x.2
  let R := fun x : Sample n × Gauss n N => Q x.1 + W x
  let S := {x | HighRow (R x) η n c}
  let B := {x | ¬RowControl (W x) (R x) η n}
  have mw (i j) : Measurable fun x => W x i j := (perturb_meas N t i j).comp measurable_snd
  have mr (i j) : Measurable fun x => R x i j :=
    ((measurable_of_finite fun A => Q A i j).comp measurable_fst).add (mw i j)
  have mB : MeasurableSet B := by
    simp only [B, RowControl, not_forall, not_le, Set.ofPred_exists]
    exact MeasurableSet.iUnion (row_bad_meas mw mr he)
  have mS : MeasurableSet S := by
    simp only [S, HighRow, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => measurableSet_lt ?_ (Complex.measurable_im.comp (measurable_res mr _ _))
    exact measurable_const.mul (((measurable_const.add (measurable_reg mr)).div_const _).add_const _)
  have mp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have := momC_nonneg (k+1)
  refine (measureReal_mono (Set.subset_sdiff_union S B)).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (prod_tail μ ν mB (by positivity) fun A => gaussian_control N t (Q A) he k)))
  rw [← mp.measureReal_preimage (mS.diff mB).nullMeasurableSet]
  refine prod_tail ν μ (mp.measurable (mS.diff mB)) hb fun g => (measureReal_mono ?_).trans (h (perturb N t g))
  exact fun A hA => ⟨of_not_not hA.2, hA.1⟩

/-- A noisy matrix with any smaller edge probability and a bounded shift of the mean.
For a minor of size n cut from size N, use the original probability and multiply the mean
shift by n/N. The normalization in the diagonal bound is the size of the minor. -/
theorem noisy_explore {d α : ℝ} (hd : 1 < d) (hα : 0 < α) (B : ℝ) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ q : unitInterval, (n:ℝ)*q.val ≤ d → ∀ z v τ : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α → ‖τ‖ ≤ B →
    ∀ η : ℝ, 0 < η → ∀ (N : Noise) (t : ℝ) (k : ℕ),
    ((bernoulliMatrix n q).prod (std _)).real
      {x : Sample n × Gauss n N | HighDiag (exploreShift d n z τ x.1 + perturb N t x.2) η n (c n)} ≤
      2*c n / n + 2*(n*(momC (k+1)*(n*t^2)^(k+1))) := by
  obtain ⟨c, hc, h⟩ := adaptive_perturbed (d := ⟨d, by linarith⟩) hd B α hα
  refine ⟨c, hc, h.mono fun n hn => ⟨hn.1, fun q hq z v τ hv hz ht η he N t k => ?_⟩⟩
  have row (z v τ : ℂ) (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ 1/(n:ℝ)^α) (ht : ‖τ‖ ≤ B) (N : Noise) :=
    noisy_row _ N t k (exploreShift d n z τ) he (div_nonneg hn.1 (Nat.cast_nonneg _))
      (hn.2 n le_rfl q hq z v τ hv hz ht η he)
  rw [mul_div_assoc, ← mul_add]
  refine highDiag_tail (transposed_law q N) (fun x => ?_) he (row z v τ hv hz ht N)
    (row _ (conj v) (conj τ) (by simpa) (by rwa [← map_sub, Complex.norm_conj]) (by simpa) (conjugated N))
  ext i j : 1
  by_cases h : i = j
  · subst h; simp [transposed, exploreShift, shifted, perturb, Noise.mat, conjugated]; rfl
  · simp [transposed, exploreShift, shifted, perturb, Noise.mat, conjugated, h, Ne.symm h]; rfl

/-- **Both diagonal blocks for the tilted matrix with independent Gaussian noise.** -/
theorem noisy_diagonals {d α : ℝ} (hd : 1 < d) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ s : ℝ, 0 ≤ s → ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α → ∀ η : ℝ, 0 < η →
    ∀ (N : Noise) (t : ℝ) (k : ℕ),
    ((bernoulliMatrix n (tilt d s n)).prod (std _)).real
      {x : Sample n × Gauss n N | HighDiag (tiltedQ d s z x.1 + perturb N t x.2) η n (c n)} ≤
      2*c n / n + 2*(n*(momC (k+1)*(n*t^2)^(k+1))) := by
  obtain ⟨c, hc, h⟩ := tilted_perturbed hd hα
  refine ⟨c, hc, h.mono fun n hn => ⟨hn.1, fun s hs z v hv hz η he N t k => ?_⟩⟩
  have row (z v : ℂ) (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ 1/(n:ℝ)^α) (N : Noise) :=
    noisy_row _ N t k (tiltedQ d s z) he (div_nonneg hn.1 (Nat.cast_nonneg _)) (hn.2 s hs z v hv hz η he)
  rw [mul_div_assoc, ← mul_add]
  exact highDiag_tail (transposed_law _ N) (transposed_adjoint d s z N t) he (row z v hv hz N)
    (row _ (conj v) (by simpa) (by rwa [← map_sub, Complex.norm_conj]) (conjugated N))

end SparseEdge.MicroLaw.Drift
