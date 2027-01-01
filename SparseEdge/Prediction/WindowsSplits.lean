module

public import SparseEdge.Prediction.SplitsStatWindows
public import SparseEdge.Prediction.SplitsStatLeaves
public import SparseEdge.Prediction.PathJoint
public import SparseEdge.Prediction.PredictLaw

@[expose] public section


/-! # Completions which separate at one time

The hypothesis is the theorem on successive splits, for all directions. If all split times are equal to t, the limiting
law of the views is that of the windows of correlated Ginibre matrices (`Splits.common`). This gives the convergence of the
Gaussian copies along all sizes and the continuity of the limit in t (`gaussian_limits`), and the convergence of the
completions of the graph retained at h_n ≤ n^(1/16) (`completions_scores`, `completions_early`). At t = ∞ the copies are
independent (`gaussian_independence`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Eigen Limit Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Perron


/-- Convergence in law depends only on the laws. -/
lemma law_transfer {E Ω Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {A B : ℕ → Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : ∀ n, Measure (A n)}
    [∀ n, IsProbabilityMeasure (P n)] {P' : ∀ n, Measure (B n)} [∀ n, IsProbabilityMeasure (P' n)] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {X : ∀ n, A n → E} {X' : ∀ n, B n → E} {Y : Ω → E}
    {Y' : Ω' → E} (T : TendstoInDistribution X atTop Y P Q) (mX : ∀ n, Measurable (X' n)) (mY : Measurable Y')
    (h : ∀ᶠ n in atTop, (P n).map (X n) = (P' n).map (X' n)) (l : Q.map Y = Q'.map Y') :
    TendstoInDistribution X' atTop Y' P' Q' := by
  refine ⟨fun n => (mX n).aemeasurable, mY.aemeasurable, ?_⟩
  have e : (⟨Q'.map Y', (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance⟩ : ProbabilityMeasure E) =
    ⟨Q.map Y, (Measure.isProbabilityMeasure_map_iff T.aemeasurable_limit).2 inferInstance⟩ := Subtype.ext l.symm
  exact e ▸ T.tendsto.congr' (h.mono fun n hn => Subtype.ext hn)

/-- The score of each copy and the views in the limiting experiment. -/
private def copyReading {Γ J ι : Type} (d : ℝ) (a : J → Γ) (q : J → View) (k : J → ι)
    (x : Score × (Γ → ι → Window)) : (ι → Score) × (J → ℝ) :=
  (fun _ => x.1, fun j => (q j).read d x.1.1 (x.2 (a j) (k j)))

private lemma gather_measurable {Γ J ι E : Type*} [MeasurableSpace E] (a : J → Γ) (k : J → ι) (f : J → ℝ × E → ℝ)
    (m : ∀ j, Measurable (f j)) :
    Measurable (fun x : Score × (Γ → ι → E) => ((fun _ => x.1 : ι → Score), fun j => f j (x.1.1, x.2 (a j) (k j)))) :=
  (Measurable.of_eval fun _ => measurable_fst).prodMk (Measurable.of_eval fun j => (m j).comp (measurable_fst.fst.prodMk
    ((measurable_pi_apply (k j)).comp ((measurable_pi_apply (a j)).comp measurable_snd))))

private lemma copyReading_measurable {Γ J ι : Type} (d : ℝ) (a : J → Γ) (q : J → View) (k : J → ι) :
    Measurable (copyReading d a q k) :=
  gather_measurable a k (fun j (x : ℝ × Window) => (q j).read d x.1 x.2) fun j => (q j).measurable d

variable {ι : Type} [Fintype ι] {d : ℝ≥0} {D : Disks} {N : Noise} {J : Type} [Countable J]
  (S : ∀ {Γ : Type} [Fintype Γ] {v : Γ → ℂ} {z : ℕ → Γ → ℂ}, Directions v z → Splits (ι := ι) d v z D)

/-! ### One direction -/

lemma direction_exists (kind : N = complexNoise ∨ N = realNoise) : ∃ r : ℂ, ‖r‖ = 1 ∧ symmetry r = N := by
  rcases kind with rfl | rfl
  · exact ⟨Complex.I, by simp, by simp [symmetry]⟩
  · exact ⟨1, by simp, by simp [symmetry]⟩

lemma fits_direction {r : ℂ} {q : View} (h : q.allowed (symmetry r)) : ViewFits r q := by
  cases q with
  | mark => exact fun e => absurd (congrArg Noise.c ((ite_eq_left e).symm.trans h)) (by decide)
  | _ => trivial

lemma one_direction {r : ℂ} (h : ‖r‖ = 1) : Directions (fun _ : Unit => r) fun _ _ => r :=
  ⟨fun _ => h, fun _ _ e => (e rfl).elim, fun _ _ => h, fun _ => tendsto_const_nhds, fun _ e _ => e⟩

omit [Countable J] in
/-- A product with one factor. -/
private lemma map_single {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → B} (hf : Measurable f) : (Measure.pi fun _ : Unit => μ).map (fun x => f (x ())) = μ.map f := by
  have e := measurePreserving_eval (fun _ : Unit => μ) ()
  exact (Measure.map_map hf e.measurable).symm.trans (congrArg _ e.map_eq)

/-- The views of the windows of one direction are the statistics of the Gaussian matrices. -/
lemma common_views {r : ℂ} {q : J → View} (k : J → ι) (ok : ∀ j, ViewFits r (q j)) (t : ℝ≥0∞) (p : ℝ) {m : ℕ} (hm : 0 < m) :
    (branchNoise (fun _ : Unit => r) ι m).map
        (splitRead d (fun _ => r) (fun _ => ()) (fun j => .view (q j)) k (commonSplits t) p m) =
      (finiteCopies (symmetry r) D ι t m : Measure (ι → Window)).map (shown d p q k) := by
  rw [← windowLaw_common D (commonSplits_tree t) (fun _ _ => commonSplits_ne t) hm, windowLaw_views k ok p hm]
  exact map_single _ (measurable_oneRead ..)

include S

lemma common_coupled {r : ℂ} (h : ‖r‖ = 1) {q : J → View} (k : J → ι) (ok : ∀ j, ViewFits r (q j)) (t : ℝ≥0∞) (p : ℝ) :
    (splitLimit d (fun _ : Unit => r) (fun _ => ()) (fun j => .view (q j)) k (commonSplits t) p : Measure (J → ℝ)) =
      (coupled (symmetry r) D ι t : Measure (ι → Window)).map (shown d p q k) :=
  ((S (one_direction h)).common _ t (fun _ => (commonSplits_tree t).self _) (fun _ _ => commonSplits_ne t) _ q k ok p).trans
    (map_single _ (continuous_shown d p q k).measurable)

/-- **The Gaussian copies** converge along all sizes m → ∞ and times t_n → τ, and the limit is continuous in τ. -/
theorem gaussian_limits (kind : N = complexNoise ∨ N = realNoise) (q : J → View) (k : J → ι) (ok : ∀ j, (q j).allowed N)
    (p : ℝ) {m : ℕ → ℕ} {t : ℕ → ℝ≥0∞} {τ : ℝ≥0∞} (hm : Tendsto m atTop atTop) (ht : Tendsto t atTop (𝓝 τ)) :
    TendstoInDistribution (fun _ => shown d p q k) atTop (shown d p q k)
      (fun n => (finiteCopies N D ι (t n) (m n) : Measure (ι → Window))) (coupled N D ι τ : Measure (ι → Window)) ∧
    TendstoInDistribution (fun _ => shown d p q k) atTop (shown d p q k)
      (fun n => (coupled N D ι (t n) : Measure (ι → Window))) (coupled N D ι τ : Measure (ι → Window)) := by
  obtain ⟨r, hr, rfl⟩ := direction_exists kind
  have ok (j) : ViewFits r (q j) := fits_direction (ok j)
  have c := (continuous_shown (ι := ι) d p q k).measurable
  obtain ⟨a, b⟩ := (S (one_direction hr)).ginibre (fun _ => ()) (fun j => .view (q j)) k ok m _ _ (fun _ => p) p hm
    (fun n => commonSplits_tree (t n)) (commonSplits_tendsto ht) tendsto_const_nhds
  have l := Measure.map_id.trans (common_coupled S hr k ok τ p)
  exact ⟨law_transfer a (fun _ => c) c ((hm.eventually_gt_atTop 0).mono fun n => common_views k ok (t n) p) l,
    law_transfer (law_id b) (fun _ => c) c (.of_forall fun n => Measure.map_id.trans (common_coupled S hr k ok (t n) p)) l⟩

/-- **At t = ∞ the copies are independent**: their views have the law under the product of the laws of one window. -/
theorem gaussian_independence (kind : N = complexNoise ∨ N = realNoise) (q : J → View) (k : J → ι)
    (ok : ∀ j, (q j).allowed N) (p : ℝ) : (coupled N D ι ∞ : Measure (ι → Window)).map (shown d p q k) =
      (Measure.pi fun _ : ι => (joint kind D : Measure Window)).map (shown d p q k) := by
  classical
  have mc := (continuous_shown (ι := ι) d p q k).measurable
  refine tendstoInDistribution_unique _ (gaussian_limits S kind q k ok p tendsto_id tendsto_const_nhds).1
    (family_limit (fun _ => mc) mc fun I _ w F L hF => ?_)
  let Q (r : ι) (i : I) := if k (w i) = r then q (w i) else View.trace 1 one_pos
  have okQ (r i) : (Q r i).allowed N := by
    unfold Q; split
    · exact ok _
    · exact trivial
  have t (r) := canonical kind D d p (Q r) (okQ r)
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (((ProbabilityMeasure.continuous_pi (α := fun _ : ι => I → ℝ)).tendsto _).comp
      (tendsto_pi_nhds.2 fun r => (t r).tendsto))
    (F.compContinuous ⟨fun u : ι → I → ℝ => fun i => u (k (w i)) i, by fun_prop⟩)
  have mr (r) : Measurable (fun x i => (Q r i).read d p x) := (continuous_pi fun i => (Q r i).continuous d p).measurable
  have mo (n r) : Measurable (fun g i => (Q r i).observe d p (pencilAt N n g)) :=
    Measurable.of_eval fun i => observe_meas kind _ _ _ _
  change Tendsto (fun n => ∫ u, _ ∂Measure.pi (fun r => (distLaw N n).map
    (fun g i => (Q r i).observe d p (pencilAt N n g)))) atTop
      (𝓝 (∫ u, _ ∂Measure.pi fun r => (joint kind D : Measure Window).map (fun x i => (Q r i).read d p x))) at l
  rw [pi_mean _ mr] at l
  simp_rw [pi_mean _ (mo _)] at l
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Q, ↓reduceIte] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [id]
  rw [copies_infinite]
  refine Eq.trans ?_ (integral_map (φ := fun (g : ι → space N n) i => sample N D n (g i))
    (Measurable.of_eval fun i => (sample_meas N D n).comp (measurable_pi_apply i)).aemeasurable
    (F.continuous.comp (continuous_shown d p (q ∘ w) (k ∘ w))).aestronglyMeasurable).symm
  exact integral_congr_ae (.of_forall fun g => congrArg F (funext fun i => (sample_eq D d p hn _ _ (ok _)).symm))

/-! ### The completions -/

variable {Γ : Type} [Fintype Γ] {v : Γ → ℂ} {z : ℕ → Γ → ℂ} (dir : Directions v z) (hd : 1 < (d:ℝ)) {a : J → Γ} {q : J → View}
  (k : J → ι)

variable (ok : ∀ j, ViewFits (v (a j)) (q j))
include dir hd ok

/-- The limiting experiment in terms of the path sums and the laws of the views given the score. -/
private lemma copyReading_mean (t : ℝ≥0∞) (f : (ι → Score) × (J → ℝ) →ᵇ ℝ) :
    ∫ x, f (copyReading d a q k x) ∂experimentCopies d v D t = ∫ x, ∫ y, f (fun _ => pathScore d x, y)
      ∂(splitLimit d v a (fun j => .view (q j)) k (commonSplits t) (pathScore d x).1 : Measure (J → ℝ)) ∂pathLaw d := by
  have mR := copyReading_measurable d a q k
  have mf : Measurable fun x => f (copyReading d a q k x) := f.continuous.measurable.comp mR
  rw [experimentCopies, integral_prod _ (.of_bound mf.aestronglyMeasurable ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)),
    ← pathScore_law hd, integral_map pathScore_measurable.aemeasurable
      mf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(S dir).common _ t (fun _ => (commonSplits_tree _).self _) (fun _ _ => commonSplits_ne _) a q k ok]
  exact (integral_map (mR.comp measurable_prodMk_left).snd.aemeasurable
    (f.continuous.comp (by fun_prop : Continuous fun y : J → ℝ => ((fun _ : ι => pathScore d x), y))).aestronglyMeasurable).symm

variable {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hh : Tendsto h atTop (𝓝 H)) (le : ∀ n, h n ≤ ENNReal.ofReal (time n))
include hh le

/-- **The completions with the Perron roots and the numbers of edges**, for h_n → H and h_n ≤ n^(1/16). -/
theorem completions_scores : TendstoInDistribution
    (fun n ω => (fun i : ι => (perron d (completion i ω), graphScore d n (completion i ω)),
      fun j => observe d z a q n (completion (k j) ω) j)) atTop
    (fun x => (fun _ : ι => x.1, fun j => (q j).read d x.1.1 (x.2 (a j) (k j)))) (fun n => copiesLaw d (h n) ι n)
    (experimentCopies d v D (scaled d H)) := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ => Measurable.of_discrete.aemeasurable)
    (copyReading_measurable d a q k).aemeasurable).2 fun f => ?_
  exact copyReading_mean S dir hd k ok _ f ▸ (S dir).common_leaves a (fun j => .view (q j)) k ok hh le
    (f.compContinuous ⟨fun x => (fun i => (x.1 i).1, x.2), by fun_prop⟩)

/-- **The completions from each graph's own radius**, for h_n → H and h_n ≤ n^(1/16). -/
theorem completions_early (own : ∀ j, OwnView (q j)) : TendstoInDistribution
    (fun n ω j => observe d z a q n (completion (k j) ω) j) atTop (fun x j => (q j).read d 0 (x.2 (a j) (k j)))
    (fun n => copiesLaw d (h n) ι n) (experimentCopies d v D (scaled d H)) :=
  ((completions_scores S dir hd k ok hh le).continuous_comp continuous_snd).congr
    (fun _ => .of_forall fun _ => rfl) (.of_forall fun x => funext fun j => own_read (own j) d x.1.1 0 _)

end SparseEdge.Prediction
