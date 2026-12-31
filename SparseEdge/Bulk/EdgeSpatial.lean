module

public import SparseEdge.Bulk.EdgeMixed

@[expose] public section


/-! # Spatial tests may grow arbitrarily in the overlap coordinate -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare EdgeCanonical EdgeIndependent EdgeMarks
open scoped EdgePositive

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {k : ℕ}

def cutoff (m : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨m+1,m+2,by positivity,by linarith⟩

def trim (m : ℕ) (f : TestFn) (x : PairParam) := f x * cutoff m x.2.2

lemma Spatial_trim {f : TestFn} {S : ℝ} (h : Spatial f S) (m : ℕ) : Spatial (trim m f) S :=
  fun x y z hn => h x y z (left_ne_zero_of_mul hn)

lemma compact_trim {f : TestFn} {S : ℝ} (h : Spatial f S) (m : ℕ) : HasCompactSupport (trim m f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) S).prod ((isCompact_closedBall (0:ℂ) S).prod (cutoff m).hasCompactSupport)) ?_
  rintro ⟨x,y,z⟩ hx
  obtain ⟨a,b⟩ := Spatial_trim h m x y z hx
  exact ⟨mem_closedBall_zero_iff.mpr a,mem_closedBall_zero_iff.mpr b,
    subset_tsupport _ (right_ne_zero_of_mul (show f (x,y,z) * cutoff m z ≠ 0 from hx))⟩

lemma untrim (x : EdgePositive.ListSpace) (b : ℂ) (f : TestFn) :
    ∀ᶠ m in atTop, readPair (trim m f) b x = readPair f b x := by
  have e (i j : Fin x.1) : ∀ᶠ m : ℕ in atTop, cutoff m (x.2.2 i j) = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.2.2 i j‖] with m hm
    exact (cutoff m).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hm.trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (e i)] with m hm
  simp [readPair,trim,hm]

set_option maxHeartbeats 850000 in
/-- Removing the entry cutoff commutes with retaining arbitrary joint data.
The limit uses the same spatial disk before and after truncation. -/
theorem remove_cutoff [DecidableEq Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ∀ n, Sample n → E) (B : Ω → E) (score : Ω → ℝ) (L : Ω → Γ → Lists)
    (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i)) (own : I → Bool)
    (my : ∀ (u : I → TestFn), (∀ i, Continuous (u i)) → Measurable fun x =>
      (B x,fun i => translated (S i) (u i) (shift d (own i) (score x)) (L x (r i))))
    (compact : ∀ (u : I → TestFn), (∀ i, Continuous (u i)) → (∀ i, HasCompactSupport (u i)) →
      (∀ i, Spatial (u i) (S i)) →
      TendstoInDistribution (fun n x => (A n x,graphValues d z r u own n x)) atTop
        (fun x => (B x,fun i => translated (S i) (u i) (shift d (own i) (score x)) (L x (r i))))
        (graphLaw d) P) :
    TendstoInDistribution (fun n x => (A n x,graphValues d z r f own n x)) atTop
      (fun x => (B x,fun i => translated (S i) (f i) (shift d (own i) (score x)) (L x (r i))))
      (graphLaw d) P := by
  let X := fun (u : I → TestFn) n (x : Sample n) => (A n x,graphValues d z r u own n x)
  let Y := fun (u : I → TestFn) (x : Ω) =>
    (B x,fun i => translated (S i) (u i) (shift d (own i) (score x)) (L x (r i)))
  let t (m : ℕ) (i : I) := trim m (f i)
  have ct (m i) : Continuous (t m i) := (cf i).mul ((cutoff m).continuous.comp (continuous_snd.comp continuous_snd))
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ => Measurable.of_discrete.aemeasurable) (my f cf).aemeasurable).mpr fun F => ?_
  have l : Tendsto (fun m => ∫ x, F (Y (t m) x) ∂P) atTop
      (𝓝 (∫ x, F (Y f x) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun m => (F.continuous.measurable.comp (my _ (ct m))).aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall fun _ => F.norm_coe_le_norm _) (.of_forall fun x => ?_)
    let p := score x
    have e (i : I) := untrim (L x (r i) (index (S i) (shift d (own i) p))) (shift d (own i) p) (f i)
    refine (tendsto_const_nhds (x := F (Y f x))).congr' ?_
    filter_upwards [eventually_all.mpr e] with m h
    apply congrArg F; apply Prod.ext
    · rfl
    exact funext fun i => (h i).symm
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let q := ε / (8*(‖F‖+1)*(Fintype.card I+1))
  have pq : 0 < q := by unfold q; positivity
  choose B hB using fun i => graph_entries hd hv distinct z hz lim real (r i) (nr i) (S i) pq
  obtain ⟨m,lm,bm⟩ := ((Metric.tendsto_nhds.mp l (ε/3) (by positivity)).and
    (eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (B i))).exists
  have w := compact (t m) (ct m) (fun i => compact_trim (out i) m) (fun i => Spatial_trim (out i) m)
  have u := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ w.forall_aemeasurable
    w.aemeasurable_limit).mp w F
  filter_upwards [Metric.tendsto_nhds.mp u (ε/3) (by positivity),eventually_all.mpr hB,
    eventually_gt_atTop 0] with n hn bn np
  let bad (i : I) := {A : Sample n |
      ∃ x ∈ eigenvalues (normalized d A), ∃ y ∈ eigenvalues (normalized d A),
      (∃ o, ‖position d (z n (r i)) o A x‖ ≤ S i) ∧ (∃ o, ‖position d (z n (r i)) o A y‖ ≤ S i) ∧
      B i < ‖entry d A x y‖}
  have prob : (graphLaw d n).real (⋃ i, bad i) ≤ Fintype.card I * q := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => bn i).trans ?_)
    simp
  have e (A : Sample n) (hA : A ∉ ⋃ i, bad i) : X f n A = X (t m) n A := by
    refine Prod.ext rfl (funext fun i => ?_)
    change graphValues _ _ _ _ _ _ _ _ = graphValues _ _ _ _ _ _ _ _
    rw [graph_values hd z hz r f own np,graph_values hd z hz r (t m) own np]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_))
    unfold t trim
    by_cases h : f i (position d (z n (r i)) (own i) A x,position d (z n (r i)) (own i) A y,entry d A x y) = 0
    · rw [h,zero_mul]
    obtain ⟨a,c⟩ := out i _ _ _ h
    have b : ‖entry d A x y‖ ≤ B i := le_of_not_gt fun gt =>
      hA (mem_iUnion.mpr ⟨i,x,hx,y,hy,⟨_,a⟩,⟨_,c⟩,gt⟩)
    rw [(cutoff m).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      ((b.trans (bm i)).trans (le_add_of_nonneg_right zero_le_one))),mul_one]
  have k := mean_close (P := graphLaw d n) (X := F ∘ X f n) (Y := F ∘ X (t m) n)
    .of_discrete .of_discrete (δ := 0) le_rfl (fun _ => F.norm_coe_le_norm _)
    (fun _ => F.norm_coe_le_norm _) (s := ⋃ i, bad i) fun A ha => by simp [e A ha]
  have j : 8*(‖F‖+1)*(Fintype.card I+1)*q = ε := by unfold q; field_simp
  have c : 2*‖F‖*(graphLaw d n).real (⋃ i, bad i) < ε/3 := by
    refine (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ 2*‖F‖)).trans_lt ?_
    nlinarith [mul_nonneg (show 0 ≤ (Fintype.card I:ℝ)*q by positivity) (norm_nonneg F),
      mul_nonneg (norm_nonneg F) pq.le,show 0 ≤ (Fintype.card I:ℝ)*q by positivity]
  rw [zero_add,← Real.dist_eq] at k
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (k.trans_lt c) hn) lm).trans_eq (by ring))

set_option maxHeartbeats 850000 in
theorem spatial_pairs [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (a : Fin k → Γ) (ha : ∀ j, (v (a j)).im = 0)
    {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
    (D : Disks) (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i)) (own : I → Bool) :
    TendstoInDistribution (fun n A => (graphBase d z a g b n A,graphValues d z r f own n A))
      atTop (result d a g b r f S own) (graphLaw d) (mixed d v D) := by
  exact remove_cutoff hd hv distinct z hz lim real (mixed d v D)
    (graphBase d z a g b) (fun x => pointLimit d a g b x.1) (fun x => x.1.1.1) Prod.snd r nr cf S out own
    (fun u cu => (measurable_extend d r cu S own).comp
      (((measurable_pointLimit (d := d) a tg b).comp measurable_fst).prodMk measurable_snd))
    (fun u cu su hu => compact_pairs hd hv distinct z hz lim real a ha tg b D r nr cu su S hu own)

end SparseEdge.Bulk.EdgeMixed
