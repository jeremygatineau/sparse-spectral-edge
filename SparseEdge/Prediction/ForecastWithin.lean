module

public import SparseEdge.Prediction.Forecast
public import SparseEdge.Prediction.ViewsDetermine

@[expose] public section


/-! # Tests which are continuous only along attainable readings

A test is a function on ℝ^J, but only its values at readings of graphs and of limiting windows matter. Let E contain all
readings of graphs and, at each score, almost all readings of the limiting windows. If Y is almost surely continuous
within E, then a bounded measurable Y' is equal to Y on E and almost surely continuous (`exists_extension`). So
the prediction theorem for Y' gives it for Y (`forecast_within`, `moments_within`). The set `attainable` has this property. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks
  Bulk.EdgeIndependent

local instance : BorelSpace Window := Prod.borelSpace

/-! ### The extension -/

section extension
variable {X : Type*} [PseudoMetricSpace X] {E : Set X} {Y : X → ℝ} {B : ℝ}

/-- The points of E which are nearly as close to y as the set E. -/
private def close (E : Set X) (k : ℕ) (y : X) : Set X := {e ∈ E | dist e y < 2*infDist y E+1/(k+1)}

/-- The upper limit of the values of Y at points of E close to y. -/
private def upper (E : Set X) (Y : X → ℝ) (y : X) : ℝ := ⨅ k : ℕ, sSup (Y '' close E k y)

private lemma close_nonempty (hE : E.Nonempty) (k : ℕ) (y : X) : (close E k y).Nonempty := by
  have p : (0:ℝ) < 1/(k+1) := by positivity
  obtain ⟨e, he, h⟩ := (infDist_lt_iff hE).1 (lt_add_of_pos_right (infDist y E) p)
  exact ⟨e, he, by rw [dist_comm]; linarith [infDist_nonneg (x := y) (s := E)]⟩

private lemma close_anti {k l : ℕ} (h : k ≤ l) (y : X) : close E l y ⊆ close E k y := fun e he =>
  ⟨he.1, he.2.trans_le (by gcongr)⟩

variable (hB : ∀ y, |Y y| ≤ B)
include hB

private lemma above (k : ℕ) (y : X) : BddAbove (Y '' close E k y) :=
  ⟨B, by rintro _ ⟨e, _, rfl⟩; exact (abs_le.1 (hB e)).2⟩

private lemma below (hE : E.Nonempty) (y : X) : BddBelow (range fun k => sSup (Y '' close E k y)) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨e, he⟩ := close_nonempty hE k y
  exact (abs_le.1 (hB e)).1.trans (le_csSup (above hB k y) (mem_image_of_mem Y he))

private lemma upper_measurable [MeasurableSpace X] [OpensMeasurableSpace X] (hE : E.Nonempty) : Measurable (upper E Y) := by
  refine Measurable.iInf fun k => measurable_of_Ioi fun c => IsOpen.measurableSet ?_
  have e : (fun y => sSup (Y '' close E k y)) ⁻¹' Ioi c =
      ⋃ e ∈ {e ∈ E | c < Y e}, {y | dist e y < 2*infDist y E+1/(k+1)} := by
    ext y
    simp only [mem_preimage, mem_Ioi, lt_csSup_iff (above hB k y) ((close_nonempty hE k y).image Y), mem_iUnion]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, ⟨he.1, h⟩, he.2⟩
    · rintro ⟨e, ⟨he, h⟩, h'⟩; exact ⟨_, ⟨e, ⟨he, h'⟩, rfl⟩, h⟩
  rw [e]
  exact isOpen_biUnion fun e _ => isOpen_lt (by fun_prop) (by fun_prop)

private lemma le_upper {y : X} (hy : y ∈ E) : Y y ≤ upper E Y y :=
  le_ciInf fun k => le_csSup (above hB k y) ⟨y, ⟨hy, by
    rw [dist_self]; have := infDist_nonneg (x := y) (s := E); positivity⟩, rfl⟩

private lemma upper_tendsto {y : X} (hy : y ∈ closure E) (c : ContinuousWithinAt Y E y) :
    Tendsto (upper E Y) (𝓝 y) (𝓝 (Y y)) := by
  have hE : E.Nonempty := closure_nonempty_iff.1 ⟨y, hy⟩
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 c (ε/2) (half_pos he)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
  filter_upwards [ball_mem_nhds y (show 0 < δ/6 by positivity)] with x hx
  have near e (h' : e ∈ close E k x) : |Y e-Y y| < ε/2 := by
    refine h h'.1 ?_
    have a := infDist_le_infDist_add_dist (x := x) (y := y) (s := E)
    rw [(mem_closure_iff_infDist_zero hE).1 hy, zero_add] at a
    have b := h'.2
    have t := dist_triangle e x y
    rw [mem_ball] at hx
    linarith
  have hi : upper E Y x ≤ Y y+ε/2 := (ciInf_le (below hB hE x) k).trans
    (csSup_le ((close_nonempty hE k x).image Y) (by rintro _ ⟨e, h', rfl⟩; linarith [(abs_lt.1 (near e h')).2]))
  have lo : Y y-ε/2 ≤ upper E Y x := le_ciInf fun j => by
    obtain ⟨e, h'⟩ := close_nonempty hE (max j k) x
    refine le_trans ?_ (le_csSup (above hB j x) (mem_image_of_mem Y (close_anti (le_max_left j k) x h')))
    linarith [(abs_lt.1 (near e (close_anti (le_max_right j k) x h'))).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end extension

/-- **Extension.** A bounded measurable function Y can be changed outside an arbitrary set E, so that it becomes
continuous at each point of the closure of E at which Y is continuous within E. -/
theorem exists_extension {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (E : Set X) {Y : X → ℝ} (mY : Measurable Y) {B : ℝ} (hB : ∀ y, |Y y| ≤ B) :
    ∃ Y' : X → ℝ, Measurable Y' ∧ (∀ y, |Y' y| ≤ B) ∧ (∀ y ∈ E, Y' y = Y y) ∧
      ∀ y ∈ closure E, ContinuousWithinAt Y E y → ContinuousAt Y' y := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨Y, mY, hB, by simp, by simp⟩
  have hN y : |(-Y) y| ≤ B := by simpa using hB y
  have B0 (y : X) : 0 ≤ B := (abs_nonneg _).trans (hB y)
  let F y := max (-upper E (-Y) y) (min (upper E Y y) (Y y))
  have hF y (hy : y ∈ E) : F y = Y y := by
    have a := le_upper hB hy
    have b := le_upper hN hy
    simp only [Pi.neg_apply] at b
    simp only [F, min_eq_right a]
    exact max_eq_right (by linarith)
  refine ⟨fun y => max (-B) (min B (F y)), measurable_const.max (measurable_const.min
    ((upper_measurable hN hE).neg.max ((upper_measurable hB hE).min mY))), fun y => abs_le.2 ?_, fun y hy => ?_,
    fun y hy c => ?_⟩
  · have := B0 y
    grind
  · have := abs_le.1 (hB y)
    simp only [hF y hy]
    grind
  · have u := upper_tendsto hB hy c
    have l := (upper_tendsto hN hy c.neg).neg
    simp only [Pi.neg_apply, neg_neg] at l
    have t : Tendsto F (𝓝 y) (𝓝 (Y y)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l (by simpa using l.max u) (fun x => le_max_left _ _) fun x =>
        max_le_max_left _ (min_le_left _ _)
    have t' : Tendsto (fun y => max (-B) (min B (F y))) (𝓝 y) (𝓝 (max (-B) (min B (Y y)))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.min t)
    change Tendsto _ _ (𝓝 (max (-B) (min B (F y))))
    rwa [← tendsto_nhds_unique (t'.mono_left (pure_le_nhds y)) (tendsto_pure_nhds _ y)]

/-! ### Tests which agree at almost all readings -/

section agree
variable {Γ J : Type} [Fintype Γ] [Countable J] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks} {a : J → Γ}
  {s : J → Statistic} {Y Y' : (J → ℝ) → ℝ}

/-- Tests which agree at almost all readings have the same mean, variance and overlaps. -/
theorem test_congr (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (ok : ∀ j, (s j).Fits (v (a j)))
    (e : ∀ p, ∀ᵐ y ∂(oneLaw d v a s p : Measure (J → ℝ)), Y' y = Y y) : testMean d v a s Y' = testMean d v a s Y ∧
      testSpread d v a s Y' = testSpread d v a s Y ∧ testOverlap d v a s Y' = testOverlap d v a s Y := by
  have m : testMean d v a s Y' = testMean d v a s Y := funext fun p => integral_congr_ae (e p)
  refine ⟨m, ?_, funext fun h => ?_⟩
  · simp only [testSpread, m]
    exact integral_congr_ae (.of_forall fun x => integral_congr_ae ((e x.1).mono fun y hy => by simp only [hy]))
  · simp only [testOverlap, m]
    exact integral_congr_ae (.of_forall fun x => integral_congr_ae ((twoLaw_ae S ok (G := {y | Y' y = Y y}) _ (e x.1)).mono
      fun y hy => Finset.prod_congr rfl fun i _ => congrArg (· - _) (hy i)))

/-- The same for the mixed moments. -/
theorem moment_congr (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) {K : Type} [Fintype K] {J : K → Type}
    [∀ k, Countable (J k)] {a : ∀ k, J k → Γ} {s : ∀ k, J k → Statistic} (ok : ∀ k j, (s k j).Fits (v (a k j)))
    {Y Y' : ∀ k, (J k → ℝ) → ℝ} (e : ∀ k p, ∀ᵐ y ∂(oneLaw d v (a k) (s k) p : Measure (J k → ℝ)), Y' k y = Y k y) :
    testMoment d v a s Y' = testMoment d v a s Y := funext fun h => funext fun n => by
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae ?_)
  have all := ae_all_iff.2 fun i : Σ k, Fin (n k) => common_ae S (a := fun q : Σ i : Σ k, Fin (n k), J i.1 => a q.1.1 q.2)
    (s := fun q => s q.1.1 q.2) (k := Sigma.fst) (fun q => ok q.1.1 q.2) (scaled d h) (i := i) (f := fun j => ⟨i, j⟩)
    (fun _ => rfl) (G := {y | Y' i.1 y = Y i.1 y}) (e i.1 x.1)
  exact all.mono fun y hy => Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => hy ⟨k, i⟩

end agree

/-! ### The prediction theorem within a set -/

variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}

section one
variable {J : Type} [Countable J] {a : J → Γ} {q : J → View} {Y Y' : (J → ℝ) → ℝ} {B : ℝ} {E : Set (J → ℝ)}
  (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (C : Critical d v z D (Fin 1))
  (ok : ∀ j, ViewFits (v (a j)) (q j)) (full : ∀ p, ∀ᵐ y ∂product v D, readAll d a q p y ∈ E)
include S C ok full

private lemma extension_agrees (mY : Measurable Y) (mY' : Measurable Y') (h : ∀ y ∈ E, Y' y = Y y) (p : ℝ) :
    ∀ᵐ y ∂(oneLaw d v a (fun j => .view (q j)) p : Measure (J → ℝ)), Y' y = Y y := by
  rw [oneLaw_views S C ok]
  exact (ae_map_iff (readAll_section p).aemeasurable (measurableSet_eq_fun mY' mY)).2 ((full p).mono fun y hy => h _ hy)

/-- Almost sure continuity within E gives almost sure continuity of the extension. -/
private lemma extension_good (cY : ∀ᵐ x ∂experiment d v D, ContinuousWithinAt Y E (readAll d a q x.1.1 x.2))
    (h : ∀ y ∈ closure E, ContinuousWithinAt Y E y → ContinuousAt Y' y) : ∀ᵐ x ∂Limit.pairLaw d,
      ∀ᵐ y ∂(oneLaw d v a (fun j => .view (q j)) x.1 : Measure (J → ℝ)), ContinuousAt Y' y := by
  filter_upwards [Measure.ae_ae_of_ae_prod cY] with x hx
  rw [oneLaw_views S C ok]
  refine (ae_map_iff (readAll_section x.1).aemeasurable (measurableSet_of_continuousAt Y')).2 ?_
  filter_upwards [hx, full x.1] with y hy hy' using h _ (subset_closure hy') hy

variable (hd : 1 < (d:ℝ)) (graphs : ∀ n A, observe d z a q n A ∈ E) (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
  (cY : ∀ᵐ x ∂experiment d v D, ContinuousWithinAt Y E (readAll d a q x.1.1 x.2))
include hd graphs mY hB cY

/-- **The prediction theorem for a test which is almost surely continuous within E**, and the continuity of its mean. The set E contains
all readings of graphs and, at each score, almost all readings of the limiting windows. -/
theorem predicts_within : Predicts d (fun n A => Y (observe d z a q n A)) (forecast d v D a q Y) (spread d v D a q Y)
    (overlap d v D a q Y) ∧ ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt (forecast d v D a q Y) x.1 := by
  obtain ⟨Y', mY', hB', eE, cE⟩ := exists_extension E mY hB
  have good := extension_good S C ok full cY cE
  obtain ⟨e₁, e₂, e₃⟩ := test_congr S (s := fun j => .view (q j)) ok (extension_agrees S C ok full mY mY' eE)
  have P := count_prediction S (s := fun j => .view (q j)) ok hd mY' hB' good
  have c := testMean_continuousAt S (s := fun j => .view (q j)) ok mY' hB' good
  have g : (fun n A => Y' fun j => (Statistic.view (q j)).graph d z (a j) n A) = fun n A => Y (observe d z a q n A) :=
    funext fun n => funext fun A => eE _ (graphs n A)
  rw [e₁, testMean_views S C ok mY] at P c
  rw [e₂, e₃, testSpread_views S C ok mY hB, testOverlap_views S C ok mY hB, g] at P
  exact ⟨P, c⟩

/-- The statement of the prediction theorem for one test. For views at the graph's own center the mean does not depend on the score. -/
theorem forecast_within : Forecast d v z D a q Y := by
  have P := (predicts_within S C ok full hd graphs mY hB cY).1
  refine ⟨P.degree, P.strict, P.infinite, P.norm, P.mean, fun own h hh => ?_⟩
  have e p : forecast d v D a q Y p = forecast d v D a q Y 0 :=
    integral_congr_ae (.of_forall fun x => congrArg Y (funext fun j => own_read (own j) d p 0 _))
  refine (P.infinite ▸ (P.norm h ∞ hh).1).congr fun n => integral_congr_ae (.of_forall fun A => ?_)
  have r := condMean_sub (d := d) (h := h n) (fun A => Y (observe d z a q n A)) (fun _ => forecast d v D a q Y 0) A
  simp only [e, r, condMean_const]

end one

/-- **The mixed moments for tests which are almost surely continuous within sets.** -/
theorem moments_within (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (C : Critical d v z D (Fin 1))
    (hd : 1 < (d:ℝ)) {K : Type} [Fintype K] {J : K → Type} [∀ k, Countable (J k)] {a : ∀ k, J k → Γ} {q : ∀ k, J k → View}
    {Y : ∀ k, (J k → ℝ) → ℝ} (ok : ∀ k j, ViewFits (v (a k j)) (q k j)) {E : ∀ k, Set (J k → ℝ)}
    (graphs : ∀ k n A, observe d z (a k) (q k) n A ∈ E k)
    (full : ∀ k p, ∀ᵐ y ∂product v D, readAll d (a k) (q k) p y ∈ E k) (mY : ∀ k, Measurable (Y k)) {B : ℝ}
    (hB : ∀ k y, |Y k y| ≤ B)
    (cY : ∀ k, ∀ᵐ x ∂experiment d v D, ContinuousWithinAt (Y k) (E k) (readAll d (a k) (q k) x.1.1 x.2)) :
    Moments d v z D a q Y := by
  choose Y' mY' hB' eE cE using fun k => exists_extension (E k) (mY k) (hB k)
  have P := count_moments S hd (s := fun k j => .view (q k j)) ok mY' hB' fun k =>
    extension_good S C (ok k) (full k) (cY k) (cE k)
  have g : (fun k n A => Y' k fun j => (Statistic.view (q k j)).graph d z (a k j) n A) =
      fun k n A => Y k (observe d z (a k) (q k) n A) := funext fun k => funext fun n => funext fun A => eE k _ (graphs k n A)
  rw [g, moment_congr S (s := fun k j => .view (q k j)) ok fun k => extension_agrees S C (ok k) (full k) (mY k) (mY' k) (eE k),
    testMoment_views S ok mY hB] at P
  exact P

/-! ### Attainable readings -/

/-- The readings which can occur: those of a finite graph, and those at any score p of windows which at the nonreal
directions are sets of distinct points with one matrix of overlaps. At a real direction the views do not read overlaps,
and the windows are arbitrary. -/
def attainable {J : Type} (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (a : J → Γ) (q : J → View) : Set (J → ℝ) :=
  {y | (∃ n A, observe d z a q n A = y) ∨
    ∃ (p : ℝ) (x : Γ → Window), (∀ r, (v r).im ≠ 0 → Consistent (x r)) ∧ readAll d a q p x = y}

omit [Fintype Γ] in
lemma attainable_graph {J : Type} (a : J → Γ) (q : J → View) (n : ℕ) (A : Sample n) :
    observe d z a q n A ∈ attainable d v z a q := .inl ⟨n, A, rfl⟩

/-- At every score almost all readings of the limiting windows are attainable. -/
theorem attainable_full {J : Type} (a : J → Γ) (q : J → View) (p : ℝ) :
    ∀ᵐ y ∂product v D, readAll d a q p y ∈ attainable d v z a q := by
  have one (N : Noise) (kind : N = complexNoise ∨ N = realNoise) (h : N = complexNoise) :
      ∀ᵐ x ∂(joint kind D : Measure Window), Consistent x := by
    subst h; exact joint_consistent D
  have all : ∀ᵐ y ∂product v D, ∀ r, (v r).im ≠ 0 → Consistent (y r) := ae_all_iff.2 fun r => by
    by_cases h : (v r).im = 0
    · exact .of_forall fun y h' => (h' h).elim
    · exact ((measurePreserving_eval (fun r => (joint (Limit.symmetry_cases (v r)) D : Measure Window)) r
        ).quasiMeasurePreserving.ae (one _ _ (ite_eq_right h))).mono fun y hy _ => hy
  exact all.mono fun y hy => .inr ⟨p, y, hy, rfl⟩

end SparseEdge.Prediction
