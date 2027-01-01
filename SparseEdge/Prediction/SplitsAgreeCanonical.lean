module

public import SparseEdge.Prediction.SplitsAgree
public import SparseEdge.Prediction.SplitsStatLimit

@[expose] public section


/-! # Gaussian copies of two sizes with several split times

This is `SplitCanonical` for all arrays of split times with a common limit in [0,∞] (`split_canonical`). At the size m the
copies which separate at the time t have the correlation √m/(√m + t), hence √m(1 - correlation) → t. So the copies form
the sequences of Ginibre pencils of `canonical_similar` and `canonical_decays`, and `families_agree` applies. -/
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open Eigen Assembly
open MicroLaw (Noise complexNoise realNoise)

variable {N : Noise} {ι I : Type} [Fintype ι] [Fintype I]

/-- The scaled distance √m(1-ρ) of the correlation from one tends to τ. -/
private lemma correlation_gap {m : ℕ → ℕ} {t : ℕ → ℝ≥0∞} {τ : ℝ≥0∞} (hm : Tendsto m atTop atTop) (ht : Tendsto t atTop (𝓝 τ))
    (hτ : τ ≠ ⊤) : Tendsto (fun n => √(m n:ℝ)*(1-correlation (m n) (t n))) atTop (𝓝 τ.toReal) := by
  have root : Tendsto (fun n => √(m n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have s := (ENNReal.tendsto_toReal hτ).comp ht
  have q := (s.div_atTop root).const_add 1
  have := s.div q (by simp)
  simp only [add_zero, div_one] at this
  refine this.congr' ?_
  filter_upwards [ht.eventually_ne hτ, root.eventually_gt_atTop 0] with n hn hr
  have : 0 ≤ (t n).toReal := ENNReal.toReal_nonneg
  simp only [correlation, hn, ite_false, Pi.div_apply, Function.comp_apply]
  field_simp; ring

/-- The Ginibre pencils of size m with the correlations √m/(√m + t). -/
def ginibreFamily (N : Noise) (κ : I → ℝ) (m : ℕ) (w : I → ℂ) : CopyFamily N I where
  size := m
  κ := κ
  T := √(m:ℝ)
  C := correlation m
  anti := correlation_anti m
  top := by simp [correlation]
  Δ := Ginibre.slopeLevels 1 √(m:ℝ) 0 m w

omit [Fintype I] in
lemma ginibreFamily_canonical (κ : I → ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (w : I → ℂ) :
    Canonical (fun n => ginibreFamily N κ (m n) w) κ w 1 :=
  ⟨hm, ⟨fun _ => w, tendsto_const_nhds, (hm.eventually_gt_atTop 0).mono fun _ h => ⟨rfl, rfl, rfl, correlation_zero h⟩⟩,
    fun _ _ hs ht => by rw [one_mul]; exact correlation_gap hm ht hs⟩

/-- Two sequences of laws have the same limits, if the means of all products of smooth tests have. -/
lemma products_dense {K₁ K₂ X : Type*} [Fintype K₁] [Fintype K₂] {L : Filter X} (μ ν : X → Measure (K₁ × K₂ → ℝ))
    [∀ x, IsProbabilityMeasure (μ x)] [∀ x, IsProbabilityMeasure (ν x)]
    (h : ∀ G : K₁ → (K₂ → ℝ) → ℝ, (∀ r, ContDiff ℝ ∞ (G r) ∧ HasCompactSupport (G r)) →
      Tendsto (fun x => ∫ y, ∏ r, G r (fun q => y (r, q)) ∂μ x-∫ y, ∏ r, G r (fun q => y (r, q)) ∂ν x) L (𝓝 0))
    {F : (K₁ × K₂ → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun x => ∫ y, F y ∂μ x-∫ y, F y ∂ν x) L (𝓝 0) := by
  have key := dense_means (L := L) (m := fun _ => 0) (fun _ => graphLaw 1 0) (fun x _ => μ x) (fun x _ => ν x)
    (fun G hG => by simpa using (h G hG).abs) hF hs
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 (by simpa [Function.comp_def] using key)

/-- **The Gaussian copies of two sizes have asymptotically the same joint counts**, for all split times with a common limit
in [0,∞]. -/
theorem split_canonical (kind : N = complexNoise ∨ N = realNoise) (ι : Type) [Fintype ι] : SplitCanonical N ι := by
  classical
  intro m m' t t' τ hm hm' H H' ht ht'
  have fam {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {t : ℕ → ι → ι → ℝ≥0∞} (H : ∀ n, SplitTimes (t n)) :=
    Limit.canonical_family (P := fun n => partsLaw N (Finset ι) (m n)) (fun _ : ι => kind) hm
      (G := fun n i (g : Finset ι → space N (m n)) => mixed (splitCoef (correlation (m n)) (t n)) i g) fun n i => split_copy (H n) (m n) i
  have S := fam hm H
  have S' := fam hm' H'
  refine fun {_} _ => agreement_of_smooth (fun _ => measurable_const) (fun _ => measurable_const)
    S.measurable_pencil S'.measurable_pencil (fun j => Empty.elim j) (fun j => Empty.elim j)
    (fun i w κ hκ => S.tight_count i w hκ) (fun i w κ hκ => S'.tight_count i w hκ) ?_
  intro A _ w κ hκ F hF hs
  let e (y : ι × A → ℝ) : Empty ⊕ ι × A → ℝ := Sum.elim Empty.elim y
  have ce : Continuous e := continuous_pi fun i => by
    rcases i with i | i
    exacts [i.elim, continuous_apply i]
  have emb : IsClosedEmbedding e := Function.LeftInverse.isClosedEmbedding (f := fun x q => x (.inr q)) (fun _ => rfl)
    (by fun_prop) ce
  let Q (m : ℕ → ℕ) (t : ℕ → ι → ι → ℝ≥0∞) (n : ℕ) := counts w κ (Bulk.EdgeFamily.canonical (fun _ : ι => N) m
    fun n i g => mixed (splitCoef (correlation (m n)) (t n)) i g) (fun n _ => Limit.edgeSlope (m n)) n
  have mQ (n) : Measurable (Q m t n) := S.measurable_counts w κ n
  have mQ' (n) : Measurable (Q m' t' n) := S'.measurable_counts w κ n
  have (n : ℕ) := (Measure.isProbabilityMeasure_map_iff (μ := partsLaw N (Finset ι) (m n)) (mQ n).aemeasurable).2 inferInstance
  have (n : ℕ) := (Measure.isProbabilityMeasure_map_iff (μ := partsLaw N (Finset ι) (m' n)) (mQ' n).aemeasurable).2 inferInstance
  have cF := hF.continuous.comp ce
  have key := products_dense (L := atTop) (fun n => (partsLaw N (Finset ι) (m n)).map (Q m t n))
    (fun n => (partsLaw N (Finset ι) (m' n)).map (Q m' t' n)) (fun G hG => ?_) cF (hs.comp_isClosedEmbedding emb)
  · refine key.congr fun n => ?_
    rw [integral_map (mQ n).aemeasurable cF.aestronglyMeasurable, integral_map (mQ' n).aemeasurable cF.aestronglyMeasurable]
    rfl
  · have cG := (prodTest_smooth hG).1.continuous
    have L := ginibreFamily_canonical (N := N) κ hm w
    have L' := ginibreFamily_canonical (N := N) κ hm' w
    refine (families_agree (canonical_similar kind hκ L L') (canonical_decays kind hκ one_pos L') ι t t' τ (.of_forall H)
      (.of_forall H') ht ht' G hG).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0, hm'.eventually_gt_atTop 0] with n p p'
    have i₁ := integral_map (μ := partsLaw N (Finset ι) (m n)) (mQ n).aemeasurable (f := prodTest G) cG.aestronglyMeasurable
    have i₂ := integral_map (μ := partsLaw N (Finset ι) (m' n)) (mQ' n).aemeasurable (f := prodTest G) cG.aestronglyMeasurable
    refine Eq.trans (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) i₁ i₂).symm
    · exact (IsGinibre.mean_eq (P := ginibreFamily N κ (m n) w) ⟨rfl, rfl, rfl, correlation_zero p⟩ _ _ p)
    · exact (IsGinibre.mean_eq (P := ginibreFamily N κ (m' n) w) ⟨rfl, rfl, rfl, correlation_zero p'⟩ _ _ p')

end SparseEdge.Prediction
