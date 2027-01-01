module

public import SparseEdge.Prediction.PredictCount

@[expose] public section


/-! # Tests of the windows as tests of statistics

The views of the windows are statistics. If all completions separate at one time, then their limiting law is that of the
views of the limiting windows (`copies_mean`), and for one completion that of the views of independent windows
(`oneLaw_views`). So the mean, the variance, the overlaps and the mixed moments of a test of the views in the prediction theorem are
those of the same test of the statistics (`testMean_views`, `testSpread_views`, `testOverlap_views`, `testMoment_views`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks
  Bulk.EdgeIndependent

local instance : BorelSpace Window := Prod.borelSpace

variable {Γ : Type} [Fintype Γ] {J : Type} {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks} {a : J → Γ} {q : J → View}

/-! ### Measurability -/

omit [Fintype Γ] in
/-- Functions of the first score and of parts of x are measurable. -/
private lemma read_parts {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {f : J → ℝ × E → ℝ} (m : ∀ j, Measurable (f j))
    {e : J → X → E} (he : ∀ j, Measurable (e j)) : Measurable fun x : Score × X => (x.1.1, fun j => f j (x.1.1, e j x.2)) :=
  measurable_fst.fst.prodMk (.of_eval fun j => (m j).comp (measurable_fst.fst.prodMk ((he j).comp measurable_snd)))

omit [Fintype Γ] in
private lemma entry_measurable {E : Type*} [MeasurableSpace E] (r : Γ) : Measurable fun x : Γ → E => x r := measurable_pi_apply r

omit [Fintype Γ] in
private lemma part_measurable {E ι : Type*} [MeasurableSpace E] (r : Γ) (i : ι) : Measurable fun x : Γ → ι → E => x r i :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)

omit [Fintype Γ] in
/-- The views are measurable jointly in the score and the windows. -/
private lemma readAll_joint : Measurable fun x : Score × (Γ → Window) => (x.1.1, readAll d a q x.1.1 x.2) :=
  read_parts (E := Window) (f := fun j x => (q j).read d x.1 x.2) (e := fun j (x : Γ → Window) => x (a j)) (fun j => (q j).measurable d)
    fun j => entry_measurable (E := Window) (a j)

omit [Fintype Γ] in
lemma readAll_section (p : ℝ) : Measurable (readAll d a q p) :=
  .of_eval fun j => ((q j).continuous d p).measurable.comp (measurable_pi_apply (a j))

variable [Countable J] (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (C : Critical d v z D (Fin 1))
  (ok : ∀ j, ViewFits (v (a j)) (q j))
include S C ok

/-! ### The laws -/

omit S C ok [Countable J] in
/-- A family of functions of independent variables is read from independent families, one for each variable. -/
private lemma views_gather {E : Type*} [MeasurableSpace E] {f : Γ → J → E → ℝ} (m : ∀ r j, Measurable (f r j)) (ρ : Γ → Measure E)
    [∀ r, IsProbabilityMeasure (ρ r)] : (Measure.pi ρ).map (fun x j => f (a j) j (x (a j))) =
      (Measure.pi fun r => (ρ r).map fun y j => f r j y).map fun u j => u (a j) j := by
  have m (r) : Measurable fun y j => f r j y := .of_eval (m r)
  have prob (r) := (Measure.isProbabilityMeasure_map_iff (μ := ρ r) (m r).aemeasurable).2 inferInstance
  have mx : Measurable fun (x : Γ → E) r j => f r j (x r) := .of_eval fun r => (m r).comp (measurable_pi_apply r)
  rw [← Measure.pi_map_pi fun r => (m r).aemeasurable, Measure.map_map (by fun_prop) mx]
  rfl

omit S C ok [Countable J] [Fintype Γ] in
/-- A family with one element. -/
private lemma one_map {E : Type*} [MeasurableSpace E] {f : J → E → ℝ} (m : ∀ j, Measurable (f j)) (ρ : Measure E)
    [IsProbabilityMeasure ρ] : (Measure.pi fun _ : Fin 1 => ρ).map (fun y j => f j (y 0)) = ρ.map fun y j => f j y := by
  conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 1 => ρ) 0).map_eq, Measure.map_map (.of_eval m) (measurable_pi_apply 0)]
  rfl

/-- **One completion.** The limiting law of the views of one completion is that of the views of independent windows. -/
theorem oneLaw_views (p : ℝ) : (oneLaw d v a (fun j => .view (q j)) p : Measure (J → ℝ)) =
    (product v D).map (readAll d a q p) := by
  classical
  let Q (r : Γ) (j : J) : View := if a j = r then q j else .trace 1 one_pos
  have self j : Q (a j) j = q j := by simp [Q]
  have fit r j : (Q r j).allowed (symmetry (v r)) := by
    simp only [Q]; split_ifs with h
    · exact h ▸ valid (ok j)
    · trivial
  have m r j : Measurable ((Q r j).read d p) := ((Q r j).continuous d p).measurable
  have one := views_gather (a := a) (f := fun r j (y : Fin 1 → Window) => (Q r j).read d p (y 0))
    (fun r j => (m r j).comp (measurable_pi_apply 0)) fun r => (coupled (symmetry (v r)) D (Fin 1) ∞ : Measure (Fin 1 → Window))
  have two := views_gather (a := a) (f := fun r j => (Q r j).read d p) m
    fun r => (joint (Limit.symmetry_cases (v r)) D : Measure Window)
  have ind r : (coupled (symmetry (v r)) D (Fin 1) ∞ : Measure (Fin 1 → Window)).map (fun y j => (Q r j).read d p (y 0)) =
      (joint (Limit.symmetry_cases (v r)) D : Measure Window).map fun y j => (Q r j).read d p y := by
    exact (C.independent _ (Limit.symmetry_cases (v r)) (Q r) (fun _ => 0) (fit r) p).trans
      (one_map (f := fun j => (Q r j).read d p) (m r) _)
  simp only [self, ind] at one two
  exact ((S (Fin 1)).common _ ∞ (fun _ => rfl) (fun i j h => (h (Subsingleton.elim i j)).elim) a q _ ok p).trans
    (one.trans two.symm)

omit C ok in
/-- **All completions separate at the time t.** The mean of a function of the score and the views of the windows is the
mean over the score and the limiting law of the statistics. -/
theorem copies_mean {ι : Type} [Fintype ι] (k : J → ι) (ok : ∀ j, ViewFits (v (a j)) (q j)) (t : ℝ≥0∞) {f : ℝ × (J → ℝ) → ℝ}
    (mf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f (x.1.1, fun j => (q j).read d x.1.1 (x.2 (a j) (k j))) ∂experimentCopies (ι := ι) d v D t =
      ∫ x, ∫ y, f (x.1, y) ∂(splitLimit d v a (fun j => .view (q j)) k (commonSplits t) x.1 : Measure (J → ℝ)) ∂Limit.pairLaw d := by
  have m := mf.comp (read_parts (E := Window) (f := fun j x => (q j).read d x.1 x.2)
    (e := fun j (x : Γ → ι → Window) => x (a j) (k j)) (fun j => (q j).measurable d) fun j => part_measurable (a j) (k j))
  refine (integral_prod _ (.of_bound m.aestronglyMeasurable C (.of_forall fun _ => hC _))).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(S ι).common (commonSplits t) t (commonSplits_tree t).self (fun i j => commonSplits_ne t) a q k ok x.1]
  have n : Measurable fun (y : Γ → ι → Window) j => (q j).read d x.1 (y (a j) (k j)) := .of_eval fun j =>
    ((q j).continuous d x.1).measurable.comp (part_measurable (E := Window) (a j) (k j))
  exact (integral_map (f := fun y => f (x.1, y)) n.aemeasurable (mf.comp measurable_prodMk_left).aestronglyMeasurable).symm

/-! ### The mean, the variance and the overlaps of a test -/

variable {Y : (J → ℝ) → ℝ} {B : ℝ} (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
include mY

theorem testMean_views : testMean d v a (fun j => .view (q j)) Y = forecast d v D a q Y := funext fun p => by
  rw [testMean, oneLaw_views S C ok, integral_map (readAll_section p).aemeasurable mY.aestronglyMeasurable]
  rfl

include hB

theorem testOverlap_views : testOverlap d v a (fun j => .view (q j)) Y = overlap d v D a q Y := funext fun h => by
  have mQ := testMean_measurable S (a := a) (s := fun j => .view (q j)) ok mY
  have e := copies_mean S (a := fun i : Fin 2 × J => a i.2) (q := fun i => q i.2) Prod.fst (fun i => ok i.2) (scaled d h)
    (f := fun x => ∏ i : Fin 2, (Y (fun j => x.2 (i, j))-testMean d v a (fun j => .view (q j)) Y x.1))
    (product_measurable S ok mY) fun x => product_bound hB x.1 x.2
  rw [← twoSplits_eq, testMean_views S C ok mY] at e
  rw [testOverlap, testMean_views S C ok mY]
  exact e.symm

theorem testSpread_views : testSpread d v a (fun j => .view (q j)) Y = spread d v D a q Y := by
  have mQ := testMean_measurable S (a := a) (s := fun j => .view (q j)) ok mY
  have bQ p := testMean_bound (d := d) (v := v) (a := a) (s := fun j => .view (q j)) hB p
  rw [testMean_views S C ok mY] at mQ bQ
  let f (x : ℝ × (J → ℝ)) : ℝ := (Y x.2-forecast d v D a q Y x.1)^2
  have mf : Measurable f := ((mY.comp measurable_snd).sub (mQ.comp measurable_fst)).pow_const 2
  have e := integral_prod (μ := Limit.pairLaw d) (ν := product v D) (fun x => f (x.1.1, readAll d a q x.1.1 x.2))
    (.of_bound (mf.comp readAll_joint).aestronglyMeasurable ((B+B)^2) (.of_forall fun x => ?_))
  · refine Eq.trans ?_ e.symm
    rw [testSpread, testMean_views S C ok mY]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [oneLaw_views S C ok, integral_map (readAll_section x.1).aemeasurable
      ((mY.sub_const _).pow_const 2).aestronglyMeasurable]
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (hB _) (bQ _))) 2

omit mY hB C ok in
/-- The mixed moments. -/
theorem testMoment_views {K : Type} [Fintype K] {J : K → Type} [∀ k, Countable (J k)] {a : ∀ k, J k → Γ}
    {q : ∀ k, J k → View} {Y : ∀ k, (J k → ℝ) → ℝ} (ok : ∀ k j, ViewFits (v (a k j)) (q k j)) (mY : ∀ k, Measurable (Y k))
    (hB : ∀ k y, |Y k y| ≤ B) : testMoment d v a (fun k j => .view (q k j)) Y = copyMoment d v D a q Y :=
  funext fun h => funext fun e => by
    have m : Measurable fun x : ℝ × ((Σ i : Σ k, Fin (e k), J i.1) → ℝ) => ∏ i : Σ k, Fin (e k), Y i.1 fun j => x.2 ⟨i, j⟩ :=
      Finset.measurable_fun_prod _ fun i _ => (mY i.1).comp (by fun_prop)
    have t := copies_mean S (a := fun i : Σ i : Σ k, Fin (e k), J i.1 => a i.1.1 i.2) (q := fun i => q i.1.1 i.2) Sigma.fst
      (fun i => ok i.1.1 i.2) (scaled d h) m fun x => prod_bound fun i => hB i.1 _
    simp only [Fintype.prod_sigma] at t
    exact t.symm

end SparseEdge.Prediction
