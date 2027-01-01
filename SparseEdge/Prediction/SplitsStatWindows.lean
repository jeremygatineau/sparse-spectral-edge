module

public import SparseEdge.Prediction.SplitsStatLimit

@[expose] public section


/-! # Windows, one split time and independent groups

If all statistics are views, the limiting law is the law of the views of one random family of windows (`split_windows`).
If all copies separate at the same time, this family is the one in the theorem on edge removal (`split_common`). A set of
copies at infinite distance from the others is independent of them (`split_independent`): already at each finite size the
two groups are built from disjoint sets of independent Gaussian matrices. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Eigen Limit Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks

local instance : BorelSpace Window := Prod.borelSpace

variable {ι : Type} [Fintype ι] {N : Noise}

/-! ### Windows -/

/-- The law of the windows of all copies at the size m. -/
def windowLaw (N : Noise) (D : Disks) (τ : ι → ι → ℝ≥0∞) (m : ℕ) : ProbabilityMeasure (ι → Window) :=
  ⟨(partsLaw N (Finset ι) m).map fun g i => sample N D m (mixed (splitCoef (correlation m) τ) i g),
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun i =>
      (sample_meas N D m).comp (mixed_measurable _ i)).aemeasurable).2 inferInstance⟩

/-- The windows of the copies converge along a sequence of sizes. -/
lemma windows_subseq (kind : N = complexNoise ∨ N = realNoise) (D : Disks) {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) :
    ∃ μ : ProbabilityMeasure (ι → Window), ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (windowLaw N D τ ∘ u) atTop (𝓝 μ) := by
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (ι → Window)) : Measure (ι → Window)) |
      μ ∈ Set.range (windowLaw N D τ)} := by
    refine tight_pi fun i => (JointEdge.tight kind D).subset ?_
    rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨m, rfl⟩, ?_⟩
    change (distLaw N m).map (sample N D m) = ((partsLaw N (Finset ι) m).map _).map _
    have mw : Measurable fun (g : Finset ι → space N m) i => sample N D m (mixed (splitCoef (correlation m) τ) i g) :=
      Measurable.of_eval fun i => (sample_meas N D m).comp (mixed_measurable _ i)
    rw [Measure.map_map (measurable_pi_apply i) mw, ← (split_copy H m i).map_eq,
      Measure.map_map (sample_meas N D m) (mixed_measurable _ i)]
    rfl
  obtain ⟨μ, _, u, hu, l⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := windowLaw N D τ)
    fun m => subset_closure (Set.mem_range_self m)
  exact ⟨μ, u, hu.tendsto_atTop, l⟩

variable {J : Type} [Countable J] {Γ : Type} [Fintype Γ] {d : ℝ}

/-- The views of the windows are the statistics of the Gaussian copies. -/
lemma windowLaw_views {v : ℂ} {D : Disks} {q : J → View} (k : J → ι) (ok : ∀ j, ViewFits v (q j)) {τ : ι → ι → ℝ≥0∞} (p : ℝ)
    {m : ℕ} (hm : 0 < m) : (windowLaw (symmetry v) D τ m : Measure (ι → Window)).map (shown d p q k) =
      (partsLaw (symmetry v) (Finset ι) m).map (oneRead d v (fun j => .view (q j)) k (splitCoef (correlation m) τ) p m) :=
  (Measure.map_map (continuous_shown d p q k).measurable (Measurable.of_eval fun i =>
    (sample_meas _ D m).comp (mixed_measurable _ i))).trans
      (congrArg (Measure.map · _) (funext fun _ => funext fun j => sample_eq D d p hm _ _ (valid (ok j))))

/-- The views converge to the views of the limiting windows. -/
lemma window_views {v : ℂ} {D : Disks} {q : J → View} (k : J → ι) (ok : ∀ j, ViewFits v (q j)) {τ : ι → ι → ℝ≥0∞}
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {μ : ProbabilityMeasure (ι → Window)}
    (l : Tendsto (windowLaw (symmetry v) D τ ∘ u) atTop (𝓝 μ)) (p : ℝ) :
    TendstoInDistribution (fun n => oneRead d v (fun j => .view (q j)) k (splitCoef (correlation (u n)) τ) p (u n)) atTop
      (shown d p q k) (fun n => partsLaw (symmetry v) (Finset ι) (u n)) (μ : Measure (ι → Window)) := by
  have c := continuous_shown d p q k
  refine ⟨fun n => (measurable_oneRead d v _ k _ p (u n)).aemeasurable, c.measurable.aemeasurable, ?_⟩
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ l c).congr' ((hu.eventually_gt_atTop 0).mono
    fun n hn => Subtype.ext (windowLaw_views k ok p hn))

variable {v : Γ → ℂ} {a : J → Γ} {k : J → ι} (hd : 1 < d) (D : Disks) (same : ∀ r, SplitCanonical (symmetry (v r)) ι)
include hd D same

/-- **The limiting law of views** is the law of the views of any limit of the windows along a sequence of sizes. -/
theorem split_views {q : J → View} (ok : ∀ j, ViewFits (v (a j)) (q j)) {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ)
    {μ : Γ → ProbabilityMeasure (ι → Window)} (h : ∀ r, ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (windowLaw (symmetry (v r)) D τ ∘ u) atTop (𝓝 (μ r))) (p : ℝ) :
    (splitLimit d v a (fun j => .view (q j)) k τ p : Measure (J → ℝ)) =
      (Measure.pi fun r => (μ r : Measure (ι → Window))).map fun x j => (q j).read d p (x (a j) (k j)) := by
  classical
  obtain ⟨ν, e, l⟩ := split_product (a := a) (s := fun j => .view (q j)) (k := k) hd D same ok H p
  let Q (r : Γ) (j : J) : View := if a j = r then q j else .trace 1 one_pos
  have eQ (r) : onlyAt a (fun j => .view (q j)) r = fun j => .view (Q r j) := by
    funext j; unfold onlyAt; simp only [Q]; split_ifs <;> rfl
  have okQ (r j) : ViewFits (v r) (Q r j) := by
    simp only [Q]; split_ifs with h
    · exact h ▸ ok j
    · trivial
  have eν (r) : (ν r : Measure (J → ℝ)) = (μ r : Measure (ι → Window)).map (shown d p (Q r) k) := by
    obtain ⟨u, hu, w⟩ := h r
    have x := l r u (fun _ => τ) (fun _ => p) hu (fun _ => H) tendsto_const_nhds tendsto_const_nhds
    rw [eQ] at x
    simpa using tendstoInDistribution_unique _ x (window_views (d := d) k (okQ r) hu w p)
  have mQ (r) := (continuous_shown d p (Q r) k).measurable
  have pQ (r) : IsProbabilityMeasure ((μ r : Measure (ι → Window)).map (shown d p (Q r) k)) :=
    (Measure.isProbabilityMeasure_map_iff (mQ r).aemeasurable).2 inferInstance
  rw [e]
  change (Measure.pi fun r => (ν r : Measure (J → ℝ))).map _ = _
  simp_rw [eν]
  have mg : Measurable fun (y : Γ → J → ℝ) j => y (a j) j := by fun_prop
  have mw : Measurable fun (x : Γ → ι → Window) r => shown d p (Q r) k (x r) :=
    Measurable.of_eval fun r => (mQ r).comp (measurable_pi_apply r)
  rw [← Measure.pi_map_pi fun r => (mQ r).aemeasurable, Measure.map_map mg mw]
  congr 1
  funext x j; simp [shown, Q]

/-- **All views are read from one family of windows**, which does not depend on the views and the score. -/
theorem split_windows {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) : ∃ μ : Γ → ProbabilityMeasure (ι → Window),
    ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι), (∀ j, ViewFits (v (a j)) (q j)) → ∀ p : ℝ,
      (splitLimit d v a (fun j => .view (q j)) k τ p : Measure (J → ℝ)) =
        (Measure.pi fun r => (μ r : Measure (ι → Window))).map fun x j => (q j).read d p (x (a j) (k j)) := by
  choose μ h using fun r => windows_subseq (Limit.symmetry_cases (v r)) D H
  exact ⟨μ, fun a q k ok p => split_views hd D same ok H h p⟩

omit hd same in
/-- For one split time the windows have the law of the copies with a common part. -/
lemma windowLaw_common {τ : ι → ι → ℝ≥0∞} {t : ℝ≥0∞} (H : SplitTimes τ) (off : ∀ i j, i ≠ j → τ i j = t) {m : ℕ}
    (hm : 0 < m) : windowLaw N D τ m = finiteCopies N D ι t m := by
  classical
  have c := correlation_mem m t
  have h0 : correlation m 0 = 1 := by
    have : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    simp [correlation, this.ne']
  have r : rowCorr (splitCoef (correlation m) τ) = rowCorr (sharedRow (correlation m t)) := by
    funext i j
    rw [rowCorr_correlation H, sharedRow_corr c.1 c.2]
    by_cases e : i = j
    · subst e; simp [H.self, h0]
    · simp [off i j e, e]
  have e := congrArg (Measure.map fun (x : ι → space N m) i => sample N D m (x i)) (mixed_law (N := N) (m := m) r)
  have ms : Measurable fun (x : ι → space N m) i => sample N D m (x i) :=
    Measurable.of_eval fun i => (sample_meas N D m).comp (measurable_pi_apply i)
  rw [Measure.map_map ms (Measurable.of_eval fun i => mixed_measurable _ i),
    Measure.map_map ms (Measurable.of_eval fun i => mixed_measurable _ i)] at e
  refine Subtype.ext (e.trans ?_)
  exact congrArg (Measure.map · _) (funext fun g => funext fun i => by simp [windows, copy_mixed])

/-- **If all copies separate at one time t**, the windows are those of the theorem on edge removal. -/
theorem split_common {τ : ι → ι → ℝ≥0∞} {t : ℝ≥0∞} (self : ∀ i, τ i i = 0) (off : ∀ i j, i ≠ j → τ i j = t)
    {q : J → View} (ok : ∀ j, ViewFits (v (a j)) (q j)) (p : ℝ) :
    (splitLimit d v a (fun j => .view (q j)) k τ p : Measure (J → ℝ)) =
      (Measure.pi fun r => (coupled (symmetry (v r)) D ι t : Measure (ι → Window))).map
        fun x j => (q j).read d p (x (a j) (k j)) := by
  have H : SplitTimes τ := by
    refine ⟨self, fun i j => ?_, fun i j l => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · rw [off i j e, off j i (Ne.symm e)]
    · by_cases e : i = j
      · subst e; simp [self]
      · by_cases f : i = l
        · subst f; simp
        · rw [off i j e, off i l f]; exact le_max_left _ _
  refine split_views hd D same ok H (fun r => ?_) p
  obtain ⟨u, hu, l⟩ := coupled_spec (ι := ι) (Limit.symmetry_cases (v r)) D t
  refine ⟨u, hu.tendsto_atTop, l.congr' ?_⟩
  filter_upwards [hu.tendsto_atTop.eventually_gt_atTop 0] with n hn
  exact (windowLaw_common D H off hn).symm

/-! ### Independent groups -/

omit hd D same in
omit [Fintype ι] in
/-- Two groups of copies built from disjoint sets of Gaussian matrices are independent. -/
lemma mixed_indep {K : Type*} [Fintype K] {m : ℕ} {a : ι → K → ℝ} {S : Set ι} (U : Finset K)
    (h₁ : ∀ i ∈ S, ∀ A ∉ U, a i A = 0) (h₂ : ∀ i ∉ S, ∀ A ∈ U, a i A = 0) :
    IndepFun (fun g (i : {i // i ∈ S}) => mixed (N := N) (m := m) a i g) (fun g (i : {i // i ∉ S}) => mixed a i g)
      (partsLaw N K m) := by
  classical
  have ind := (iIndepFun_pi (μ := fun _ : K => distLaw N m) (X := fun _ => id) fun _ => aemeasurable_id).indepFun_finset
    U Uᶜ disjoint_compl_right fun A => measurable_pi_apply A
  have sum (V : Finset K) (i : ι) (h : ∀ A ∉ V, a i A = 0) (g : K → space N m) :
      mixed a i g = ∑ A : V, a i A • g A := by
    rw [mixed, Finset.sum_coe_sort V fun A => a i A • g A]
    exact (Finset.sum_subset (Finset.subset_univ V) fun A _ hA => by rw [h A hA, zero_smul]).symm
  have c := ind.comp (φ := fun (g : U → space N m) (i : {i // i ∈ S}) => ∑ A : U, a i A • g A)
    (ψ := fun (g : (Uᶜ : Finset K) → space N m) (i : {i // i ∉ S}) => ∑ A : (Uᶜ : Finset K), a i A • g A)
    (by fun_prop) (by fun_prop)
  convert! c using 1
  · funext g i; exact sum U i (h₁ i i.2) g
  · funext g i; exact sum Uᶜ i (fun A hA => h₂ i i.2 A (by simpa using hA)) g

omit [Countable J] hd D same in
/-- In one direction the two groups are independent at each size. -/
lemma reads_indep {v : ℂ} (s : J → Statistic) {τ : ι → ι → ℝ≥0∞} {S : Set ι} (far : ∀ i ∈ S, ∀ j ∉ S, τ i j = ∞) (p : ℝ) (m : ℕ) :
    IndepFun (fun g (j : {j // k j ∈ S}) => oneRead d v s k (splitCoef (correlation m) τ) p m g j)
      (fun g (j : {j // k j ∉ S}) => oneRead d v s k (splitCoef (correlation m) τ) p m g j)
      (partsLaw (symmetry v) (Finset ι) m) := by
  classical
  have i := mixed_indep (N := symmetry v) (m := m) (a := splitCoef (correlation m) τ) (S := S)
    (Finset.univ.filter fun A : Finset ι => (A : Set ι) ⊆ S) (fun i hi A hA => ?_) fun i hi A hA => ?_
  · let f (T : Set ι) (x : {i // i ∈ T} → space (symmetry v) m) (j : {j // k j ∈ T}) : ℝ := (s j).ginibre d v p m (x ⟨k j, j.2⟩)
    have mf (T) : Measurable (f T) :=
      Measurable.of_eval fun j => (measurable_statistic d v p m (s j)).comp (measurable_pi_apply (⟨k j, j.2⟩ : {i // i ∈ T}))
    have c := i.comp (mf S) (mf Sᶜ)
    exact c
  · unfold splitCoef; split_ifs with iA
    · obtain ⟨j, jA, jS⟩ := Set.not_subset.1 (by simpa using hA)
      have w : within τ A = ∞ := top_unique ((far i hi j jS).ge.trans (le_within iA jA))
      rw [w]
      refine Real.sqrt_eq_zero_of_nonpos ?_
      have := (correlation_mem m (outside τ A)).1
      rw [correlation_top]; linarith
    · rfl
  · unfold splitCoef; rw [ite_eq_right fun iA : i ∈ A => hi ((by simpa using hA : (A : Set ι) ⊆ S) iA)]

/-- **A set of copies at infinite distance from the others is independent of them.** -/
theorem split_independent {τ : ι → ι → ℝ≥0∞} (H : SplitTimes τ) {S : Set ι} (far : ∀ i ∈ S, ∀ j ∉ S, τ i j = ∞)
    {s : J → Statistic} (ok : ∀ j, (s j).Fits (v (a j))) (p : ℝ) :
    IndepFun (fun (y : J → ℝ) (j : {j // k j ∈ S}) => y j) (fun (y : J → ℝ) (j : {j // k j ∉ S}) => y j)
      (splitLimit d v a s k τ p : Measure (J → ℝ)) := by
  classical
  obtain ⟨μ, e, l⟩ := split_product (a := a) (s := s) (k := k) hd D same ok H p
  have one (r) : IndepFun (fun (y : J → ℝ) (j : {j // k j ∈ S}) => y j) (fun (y : J → ℝ) (j : {j // k j ∉ S}) => y j)
      (μ r : Measure (J → ℝ)) := by
    exact limit_indep (l r id (fun _ => τ) (fun _ => p) tendsto_id (fun _ => H) tendsto_const_nhds tendsto_const_nhds)
      (f := fun (y : J → ℝ) (j : {j // k j ∈ S}) => y j) (g := fun (y : J → ℝ) (j : {j // k j ∉ S}) => y j)
      (by fun_prop) (by fun_prop) fun m => reads_indep (onlyAt a s r) far p m
  let pick (T : Set ι) (y : Γ → {j // k j ∈ T} → ℝ) (j : {j // k j ∈ T}) : ℝ := y (a j) j
  have mp (T) : Measurable (pick T) :=
    Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (a j))
  have all := (indep_pi (μ := fun r => (μ r : Measure (J → ℝ))) (fun _ => by fun_prop) (fun _ => by fun_prop) one).comp
    (mp S) (mp Sᶜ)
  have mg : Measurable fun (y : Γ → J → ℝ) j => y (a j) j := by fun_prop
  have mf (T : Set ι) : Measurable fun (y : J → ℝ) (j : {j // k j ∈ T}) => y j := by fun_prop
  rw [e]
  refine (indepFun_iff_map_prod_eq_prod_map_map (mf S).aemeasurable (mf Sᶜ).aemeasurable).2 ?_
  have h := (indepFun_iff_map_prod_eq_prod_map_map ((mf S).comp mg).aemeasurable ((mf Sᶜ).comp mg).aemeasurable).1 all
  rw [← Measure.map_map (mf S) mg, ← Measure.map_map (mf Sᶜ) mg] at h
  exact (Measure.map_map ((mf S).prodMk (mf Sᶜ)) mg).trans h

end SparseEdge.Prediction
