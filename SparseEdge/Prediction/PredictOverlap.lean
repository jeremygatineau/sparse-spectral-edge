module

public import SparseEdge.Prediction.PredictLaw

@[expose] public section


/-! # The mean of a test of the statistics and the overlap of two residuals

Let Y be a bounded test of the statistics which is continuous at almost every limiting reading. Then its mean Q(p) at the
score p is continuous at almost every p (`testMean_continuousAt`). The mean product L(h) of the residuals of two copies is
continuous in h on [0,∞], with L(0) = V and L(∞) = 0 (`testOverlap_continuous`, `testOverlap_zero`, `testOverlap_top`).
This follows from the theorem on successive splits for one and two copies. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent

/-- A product of bounded numbers is bounded. -/
lemma prod_bound {ι : Type*} [Fintype ι] {f : ι → ℝ} {K : ℝ} (h : ∀ i, |f i| ≤ K) : |∏ i, f i| ≤ K^Fintype.card ι := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i).trans_eq (by simp)

/-! ### Two copies -/

lemma twoSplits_eq (t : ℝ≥0∞) : twoSplits t = commonSplits t := by
  funext i j; unfold twoSplits commonSplits; congr

lemma twoSplits_tendsto {t : ℕ → ℝ≥0∞} {τ : ℝ≥0∞} (h : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun n => twoSplits (t n)) atTop (𝓝 (twoSplits τ)) := by
  simpa only [twoSplits_eq] using commonSplits_tendsto h

lemma twoSplits_tree (t : ℝ≥0∞) : SplitTimes (twoSplits t) := twoSplits_eq t ▸ commonSplits_tree t

lemma twoSplits_zero : twoSplits 0 = fun _ _ => 0 := by funext i j; simp [twoSplits]

lemma one_tree : SplitTimes fun _ _ : Fin 1 => (0 : ℝ≥0∞) := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => zero_le⟩

variable {Γ J : Type} [Fintype Γ] [Countable J] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}

/-- The limiting law of the statistics of one copy. -/
abbrev oneLaw (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (p : ℝ) : ProbabilityMeasure (J → ℝ) :=
  splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) p

/-- The limiting law of the statistics of two copies which separate at the time t. -/
abbrev twoLaw (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (t : ℝ≥0∞) (p : ℝ) : ProbabilityMeasure (Fin 2 × J → ℝ) :=
  splitLimit d v (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst (twoSplits t) p

variable (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) {a : J → Γ} {s : J → Statistic}

include S in
/-- **The statistics of one of several copies** have the same law at every split time. The statistics f(j) are those of the
copy i. -/
theorem common_marginal {ι J' : Type} [Fintype ι] [Countable J'] {a : J' → Γ} {s : J' → Statistic} {k : J' → ι}
    (ok : ∀ j, (s j).Fits (v (a j))) (t : ℝ≥0∞) (p : ℝ) {i : ι} {f : J → J'} (hf : ∀ j, k (f j) = i) :
    (splitLimit d v a s k (commonSplits t) p : Measure (J' → ℝ)).map (fun y j => y (f j)) =
      oneLaw d v (fun j => a (f j)) (fun j => s (f j)) p := by
  have A := splitLimit_image (S ι) a s k ok (commonSplits_tree t) f p
  have B := splitLimit_copies (S ι) (S (Fin 1)) (fun j => a (f j)) (fun j => s (f j)) (fun _ => 0) (fun j => ok (f j))
    (fun _ => i) (commonSplits_tree t) p
  rw [show (fun _ _ : Fin 1 => commonSplits t i i) = fun _ _ => 0 by simp [commonSplits]] at B
  simp only [hf] at A
  exact A.symm.trans B.symm

include S in
/-- What holds almost surely for the statistics of one copy holds for those of each copy. -/
theorem common_ae {ι J' : Type} [Fintype ι] [Countable J'] {a : J' → Γ} {s : J' → Statistic} {k : J' → ι}
    (ok : ∀ j, (s j).Fits (v (a j))) (t : ℝ≥0∞) {p : ℝ} {i : ι} {f : J → J'} (hf : ∀ j, k (f j) = i) {G : Set (J → ℝ)}
    (h : ∀ᵐ y ∂(oneLaw d v (fun j => a (f j)) (fun j => s (f j)) p : Measure (J → ℝ)), y ∈ G) :
    ∀ᵐ y ∂(splitLimit d v a s k (commonSplits t) p : Measure (J' → ℝ)), (fun j => y (f j)) ∈ G :=
  ae_of_ae_map (f := fun (y : J' → ℝ) j => y (f j)) (Measurable.of_eval fun _ => by fun_prop).aemeasurable
    ((common_marginal S ok t p hf).symm ▸ h)

variable (ok : ∀ j, (s j).Fits (v (a j)))
include S ok

/-- **The statistics of one of the two copies** have the same law at every split time. -/
theorem twoLaw_marginal (t : ℝ≥0∞) (p : ℝ) (i : Fin 2) :
    (twoLaw d v a s t p : Measure (Fin 2 × J → ℝ)).map (fun y j => y (i, j)) = oneLaw d v a s p := by
  rw [twoLaw, twoSplits_eq]
  exact common_marginal S (a := fun q : Fin 2 × J => a q.2) (s := fun q => s q.2) (k := Prod.fst) (fun q => ok q.2) t p
    fun _ => rfl

/-- At time zero the two copies are equal. -/
theorem twoLaw_zero (p : ℝ) :
    (twoLaw d v a s 0 p : Measure (Fin 2 × J → ℝ)) = (oneLaw d v a s p : Measure (J → ℝ)).map fun y q => y q.2 := by
  have A := splitLimit_image (S (Fin 1)) a s (fun _ => 0) ok one_tree (Prod.snd : Fin 2 × J → J) p
  have B := splitLimit_copies (S (Fin 1)) (S (Fin 2)) (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst (fun q => ok q.2)
    (fun _ => 0) one_tree p
  rw [twoLaw, twoSplits_zero]
  exact B.trans A

/-- What holds almost surely for the statistics of one copy holds for each of two copies. -/
theorem twoLaw_ae {G : Set (J → ℝ)} (t : ℝ≥0∞) {p : ℝ}
    (h : ∀ᵐ y ∂(oneLaw d v a s p : Measure (J → ℝ)), y ∈ G) :
    ∀ᵐ y ∂(twoLaw d v a s t p : Measure (Fin 2 × J → ℝ)), ∀ i, (fun j => y (i, j)) ∈ G :=
  ae_all_iff.2 fun i => by
    rw [twoLaw, twoSplits_eq]
    exact common_ae S (a := fun q : Fin 2 × J => a q.2) (s := fun q => s q.2) (k := Prod.fst) (fun q => ok q.2) t (i := i)
      (fun _ => rfl) h

/-! ### The mean -/

variable {Y : (J → ℝ) → ℝ} {B : ℝ} (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
  (cY : ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(oneLaw d v a s x.1 : Measure (J → ℝ)), ContinuousAt Y y)

omit S ok in
include hB in
lemma testMean_bound (p : ℝ) : |testMean d v a s Y p| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := (oneLaw d v a s p : Measure (J → ℝ))) (f := Y) (.of_forall hB)
  simpa [testMean] using h

include mY in
lemma testMean_measurable : Measurable (testMean d v a s Y) :=
  (mY.stronglyMeasurable.integral_kernel (κ := splitKernel (S (Fin 1)) a s (fun _ => 0) ok one_tree)).measurable

include mY hB cY in
/-- **The mean Q is continuous at almost every score.** -/
theorem testMean_continuousAt : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt (testMean d v a s Y) x.1 := by
  filter_upwards [cY] with x hx
  exact tendsto_of_seq_tendsto fun u hu => law_mean
    (law_id ((splitLimit_continuous (S (Fin 1)) a s (fun _ => 0) ok one_tree).seqContinuous hu)) mY hB hx

/-! ### The overlap -/

/-- The mean product of the residuals of two copies at a fixed score. -/
def overlapAt (d : ℝ≥0) (v : Γ → ℂ) (a : J → Γ) (s : J → Statistic) (Y : (J → ℝ) → ℝ) (t : ℝ≥0∞) (p : ℝ) : ℝ :=
  ∫ y, ∏ i : Fin 2, (Y (fun j => y (i, j))-testMean d v a s Y p) ∂(twoLaw d v a s t p : Measure (Fin 2 × J → ℝ))

omit S ok in
include hB in
lemma product_bound (p : ℝ) (y : Fin 2 × J → ℝ) :
    |∏ i : Fin 2, (Y (fun j => y (i, j))-testMean d v a s Y p)| ≤ (B+B)^2 :=
  (prod_bound fun _ => (abs_sub _ _).trans (add_le_add (hB _) (testMean_bound hB _))).trans_eq (by simp)

include mY in
lemma product_measurable : Measurable fun x : ℝ × (Fin 2 × J → ℝ) =>
    ∏ i : Fin 2, (Y (fun j => x.2 (i, j))-testMean d v a s Y x.1) :=
  Finset.measurable_fun_prod _ fun i _ => (mY.comp (by fun_prop)).sub ((testMean_measurable S ok mY).comp measurable_fst)

omit S ok in
include mY in
private lemma product_section (p : ℝ) : Measurable fun y : Fin 2 × J → ℝ =>
    ∏ i : Fin 2, (Y (fun j => y (i, j))-testMean d v a s Y p) :=
  Finset.measurable_fun_prod _ fun _ _ => (mY.comp (.of_eval fun _ => measurable_pi_apply _)).sub_const _

include mY in
private lemma overlapAt_measurable (t : ℝ≥0∞) : Measurable (overlapAt d v a s Y t) :=
  ((product_measurable S ok mY).stronglyMeasurable.integral_kernel_prod_right' (κ := splitKernel (S (Fin 2))
    (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst (fun q => ok q.2) (twoSplits_tree t))).measurable

include mY hB cY in
/-- **The overlap is continuous in the time**, also at zero and at infinity. -/
theorem testOverlap_continuous (hd : 1 < (d:ℝ)) : Continuous (testOverlap d v a s Y) := by
  refine continuous_iff_seqContinuous.2 fun h H hh => ?_
  have pos : ENNReal.ofReal √((d:ℝ)/(d-1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (div_pos (zero_lt_one.trans hd) (sub_pos.2 hd)))).ne'
  have ht : Tendsto (fun n => scaled d (h n)) atTop (𝓝 (scaled d H)) := ENNReal.Tendsto.div_const hh (.inr pos)
  refine tendsto_integral_of_dominated_convergence (F := fun n (x : Score) => overlapAt d v a s Y (scaled d (h n)) x.1)
    (f := fun x => overlapAt d v a s Y (scaled d H) x.1) (fun _ => (B+B)^2)
    (fun n => ((overlapAt_measurable S ok mY _).comp measurable_fst).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun x => ?_) ?_
  · have t := norm_integral_le_of_norm_le_const (μ := (twoLaw d v a s (scaled d (h n)) x.1 : Measure (Fin 2 × J → ℝ)))
      (f := fun y => ∏ i : Fin 2, (Y (fun j => y (i, j))-testMean d v a s Y x.1)) (.of_forall (product_bound hB x.1))
    rwa [probReal_univ, mul_one] at t
  · filter_upwards [cY] with x hx
    have lim := ((S (Fin 2)).ginibre (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst (fun q => ok q.2) id
      _ _ (fun _ => x.1) x.1 tendsto_id (fun n => twoSplits_tree _) (twoSplits_tendsto ht) tendsto_const_nhds).2
    have good := twoLaw_ae S ok (G := {y | ContinuousAt Y y}) (scaled d H) hx
    have key := law_mean (law_id lim) (product_section (d := d) (v := v) (a := a) (s := s) mY x.1) (product_bound hB x.1)
    refine key (good.mono fun y hy => ?_)
    refine tendsto_finsetProd _ fun i _ => Tendsto.sub_const ?_ _
    have e : Continuous fun (u : Fin 2 × J → ℝ) j => u (i, j) := by fun_prop
    exact (show ContinuousAt Y fun j => y (i, j) from hy i).tendsto.comp (e.tendsto y)

include mY hB in
/-- At infinity the residuals are independent given the score, with mean zero. -/
theorem testOverlap_top : testOverlap d v a s Y ∞ = 0 := by
  have t : scaled d ∞ = ∞ := ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  rw [t]
  let c := testMean d v a s Y x.1
  let μ : Measure (Fin 2 × J → ℝ) := twoLaw d v a s ∞ x.1
  have ind := (S (Fin 2)).independent (twoSplits ∞) (twoSplits_tree ∞) {0} (fun i hi j hj => by
    rw [Set.mem_singleton_iff] at hi hj; simp [twoSplits, hi, Ne.symm hj]) (fun q : Fin 2 × J => a q.2) (fun q => s q.2) Prod.fst
    (fun q => ok q.2) x.1
  have ind' : IndepFun (fun y : Fin 2 × J → ℝ => Y (fun j => y (0, j))-c) (fun y => Y (fun j => y (1, j))-c) μ :=
    ind.comp (φ := fun y : {q : Fin 2 × J // q.1 ∈ ({0} : Set (Fin 2))} → ℝ => Y (fun j => y ⟨(0, j), rfl⟩)-c)
      (ψ := fun y : {q : Fin 2 × J // q.1 ∉ ({0} : Set (Fin 2))} → ℝ => Y (fun j => y ⟨(1, j), by simp⟩)-c)
      ((mY.comp (by fun_prop)).sub_const _) ((mY.comp (by fun_prop)).sub_const _)
  have m (i : Fin 2) : ∫ y, (Y (fun j => y (i, j))-c) ∂μ = 0 := by
    rw [← integral_map (φ := fun (y : Fin 2 × J → ℝ) j => y (i, j)) (f := fun y => Y y-c)
      (Measurable.of_eval fun _ => by fun_prop).aemeasurable
      (mY.sub_const _).aestronglyMeasurable, twoLaw_marginal S ok, integral_sub
        (.of_bound mY.aestronglyMeasurable B (.of_forall hB)) (integrable_const _)]
    simp [c, testMean]
  simp only [Fin.prod_univ_two, Pi.zero_apply]
  exact (ind'.integral_fun_mul_eq_mul_integral ((mY.comp (by fun_prop)).sub_const _).aestronglyMeasurable
    ((mY.comp (by fun_prop)).sub_const _).aestronglyMeasurable).trans (by rw [m 0, zero_mul])

include mY in
/-- At time zero the two copies are equal. -/
theorem testOverlap_zero : testOverlap d v a s Y 0 = testSpread d v a s Y := by
  have t : scaled d 0 = 0 := ENNReal.zero_div
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [t]
  change ∫ y, _ ∂(twoLaw d v a s 0 x.1 : Measure (Fin 2 × J → ℝ)) = _
  rw [twoLaw_zero S ok, integral_map (Measurable.of_eval fun _ => by fun_prop).aemeasurable (product_section mY x.1).aestronglyMeasurable]
  simp only [Fin.prod_univ_two, sq]

end SparseEdge.Prediction
