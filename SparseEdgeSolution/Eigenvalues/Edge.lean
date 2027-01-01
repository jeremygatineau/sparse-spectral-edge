module

public import SparseEdgeSolution.Eigenvalues.Annulus

@[expose] public section

/-!
# The limiting lists

`circularLaw D` is the limit law of the lists of the edge eigenvalues of complex Gaussian matrices on the disks
`D`. Almost surely the lists are consistent (`consistent_ae`), they are infinite (`infinite_ae`) and the distances
of their points from any given point are different (`untied_ae`). The last fact also holds for each finite matrix.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeCanonical Bulk.EdgeMarks Eigen Assembly Limit MicroLaw
open scoped Real ENNReal

/-! ### Different distances -/

/-- A smooth function which is one where `|‖z + b‖² - c| ≤ s` and zero where this is at least `2 s`. -/
def ring (b : ℂ) (c : ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : ℝ :=
  (⟨s, 2 * s, hs, by linarith⟩ : ContDiffBump c) (‖z + b‖ ^ 2)

section Ring
variable (b : ℂ) (c : ℝ) {s : ℝ} (hs : 0 < s)

lemma ring_nonneg (z : ℂ) : 0 ≤ ring b c hs z := ContDiffBump.nonneg _
lemma ring_le (z : ℂ) : ring b c hs z ≤ 1 := ContDiffBump.le_one _

lemma ring_one {z : ℂ} (h : |‖z + b‖ ^ 2 - c| ≤ s) : ring b c hs z = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by rwa [mem_closedBall, Real.dist_eq])

lemma ring_support {z : ℂ} (h : ring b c hs z ≠ 0) : |‖z + b‖ ^ 2 - c| < 2 * s := by
  by_contra k
  exact h (ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq]; exact not_lt.1 k))

lemma ring_test : Test (ring b c hs) := by
  have r (z : ℂ) (h : ring b c hs z ≠ 0) : ‖z‖ ≤ (|c| + 2 * s + 1) + ‖b‖ := by
    have h1 := ring_support b c hs h
    have h2 : ‖z + b‖ ^ 2 ≤ |c| + 2 * s := by linarith [le_abs_self (‖z + b‖ ^ 2 - c), le_abs_self c]
    exact norm_le_of_add (by nlinarith [sq_nonneg (‖z + b‖ - 1), norm_nonneg (z + b)])
  refine ⟨(ContDiffBump.contDiff _).comp ((contDiff_id.add contDiff_const).norm_sq ℝ), ?_⟩
  exact HasCompactSupport.intro (isCompact_closedBall 0 _) fun z hz => by
    by_contra h; exact hz (mem_closedBall_zero_iff.2 (r z h))

lemma ring_bound (m : ℕ) (hm : 0 < m) :
    EdgeCanonical.law m {g | statistic (ring b c hs) (EdgeCanonical.window m g).roots ∈ Ioi 1} ≤
      ENNReal.ofReal (64 * s ^ 2) := by
  rw [law_statistic hm (ring_test b c hs) measurableSet_Ioi]
  have s2 : 0 < 2 * s := by linarith
  have shift (z : ℂ) : z - √m + b = z + (b - √m) := by ring_nf
  let h (z : ℂ) := ring (b - √m) c s2 z
  have e (t : ℝ) (ht : 0 < t) (z : ℂ) : ring b c ht (z - √m) = ring (b - √m) c ht z := by
    simp only [ring, shift]
  have t := ring_test (b - √m) c s2
  refine (pair_bound m (f := fun z => ring b c hs (z - √m)) (b := h)
    ((ring_test b c hs).smooth.continuous.comp (by fun_prop)) (fun z => ring_le b c hs _) t.smooth.continuous t.compact
    (fun z => ring_nonneg _ c s2 z) fun z hz => ring_one _ c s2 ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [← shift]; exact (ring_support b c hs hz).le
  have area : ∫ z, h z ≤ 8 * π * s := by
    let S := {z : ℂ | |‖z - (√m - b)‖ ^ 2 - c| ≤ 4 * s}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have fin : volume S ≠ ∞ := by
      refine measure_ne_top_of_subset (fun z hz => ?_) (measure_closedBall_lt_top (x := (√m - b : ℂ)) (r := |c| + 4 * s + 1)).ne
      have h1 : |‖z - (√m - b)‖ ^ 2 - c| ≤ 4 * s := hz
      rw [mem_closedBall, dist_eq_norm]
      nlinarith [le_abs_self (‖z - (√m - b)‖ ^ 2 - c), le_abs_self c, sq_nonneg (‖z - (√m - b)‖ - 1)]
    have := integral_mono (t.smooth.continuous.integrable_of_hasCompactSupport t.compact)
      ((integrable_indicator_iff (f := (1 : ℂ → ℝ)) hS).2 (integrableOn_const (C := (1 : ℝ)) fin)) fun z =>
        show h z ≤ S.indicator 1 z by
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]; exact ring_le _ c s2 z
        · rw [indicator_of_notMem hz]
          refine le_of_eq (by_contra fun k => hz ?_)
          have := ring_support _ c s2 k
          change |‖z - (√m - b)‖ ^ 2 - c| ≤ 4 * s
          rw [show z - (√m - b) = z + (b - √m) by ring_nf]; linarith
    refine this.trans ?_
    rw [integral_indicator_one hS]
    exact (annulus_area _ c (by linarith)).trans_eq (by ring_nf)
  have p : (∫ z, h z) / π ≤ 8 * s := by rw [div_le_iff₀ Real.pi_pos]; linarith
  have p0 : 0 ≤ (∫ z, h z) / π := div_nonneg (integral_nonneg fun z => ring_nonneg _ c s2 z) Real.pi_pos.le
  calc _ ≤ (8 * s) ^ 2 := pow_le_pow_left₀ p0 p 2
    _ = _ := by ring_nf

end Ring

/-- Two points of the list are in one of the annuli of width `1/n` in a disk. -/
def Crowded (b : ℂ) (S n : ℕ) : Set ListSpace :=
  {x | ∃ k ∈ Finset.range (S * (n + 1) + 1), 1 < ∑ i, ring b (k / (n + 1 : ℝ)) (Nat.one_div_pos_of_nat (n := n)) (x.2.1 i)}

lemma crowded_open (b : ℂ) (S n : ℕ) : IsOpen (Crowded b S n) := by
  have : Crowded b S n = ⋃ k ∈ Finset.range (S * (n + 1) + 1), {x : ListSpace |
      1 < ∑ i, ring b (k / (n + 1 : ℝ)) (Nat.one_div_pos_of_nat (n := n)) (x.2.1 i)} := by
    ext x; simp [Crowded]
  rw [this]
  refine isOpen_biUnion fun k _ => isOpen_lt continuous_const (continuous_sigma fun j => ?_)
  have c := (ring_test b (k / (n + 1 : ℝ)) (Nat.one_div_pos_of_nat (n := n))).smooth.continuous
  change Continuous fun a : (Fin j → ℂ) × (Fin j → Fin j → ℂ) =>
    ∑ i, ring b (k / (n + 1 : ℝ)) (Nat.one_div_pos_of_nat (n := n)) (a.1 i)
  exact continuous_finsetSum _ fun i _ => c.comp ((continuous_apply i).comp continuous_fst)

/-- The common bound gives different distances. -/
lemma untied_of_bound {μ : Measure ListSpace} {b : ℂ}
    (h : ∀ S n : ℕ, μ (Crowded b S n) ≤ ENNReal.ofReal ((S * (n + 1) + 1) * (64 * (1 / (n + 1 : ℝ)) ^ 2))) :
    ∀ᵐ x ∂μ, Untied b x := by
  have lim (S : ℕ) : Tendsto (fun n : ℕ => ENNReal.ofReal ((S * (n + 1) + 1) * (64 * (1 / (n + 1 : ℝ)) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (squeeze_zero (g := fun n : ℕ => 64 * (S + 1) * (1 / (n + 1 : ℝ)))
      (fun n => by positivity) (fun n => ?_) ?_)
    · have : (S * (n + 1) + 1 : ℝ) ≤ (S + 1) * (n + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc _ ≤ ((S + 1) * (n + 1 : ℝ)) * (64 * (1 / (n + 1 : ℝ)) ^ 2) := by gcongr
        _ = _ := by field_simp
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (64 * (S + 1 : ℝ))
  have null (S : ℕ) : μ (⋂ n, Crowded b S n) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto (lim S) (.of_forall fun n => (measure_mono (iInter_subset _ n)).trans (h S n)))
  have : ∀ᵐ x ∂μ, ∀ S : ℕ, x ∉ ⋂ n, Crowded b S n := ae_all_iff.2 fun S => measure_eq_zero_iff_ae_notMem.1 (null S)
  filter_upwards [this] with x hx p q hpq
  by_contra ne
  obtain ⟨S, hS⟩ := exists_nat_ge (‖x.2.1 p + b‖ ^ 2)
  refine hx S (mem_iInter.2 fun n => ?_)
  obtain ⟨t, ht⟩ : ∃ t, t = ‖x.2.1 p + b‖ ^ 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ sq_nonneg _
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have near (i) (hi : ‖x.2.1 i + b‖ = ‖x.2.1 p + b‖) :
      ring b ((⌊t * (n + 1)⌋₊ : ℕ) / (n + 1 : ℝ)) (Nat.one_div_pos_of_nat (n := n)) (x.2.1 i) = 1 := by
    refine ring_one _ _ _ ?_
    rw [hi, ← ht]
    have h1 := Nat.floor_le (mul_nonneg t0 n0.le)
    have h2 := Nat.lt_floor_add_one (t * (n + 1 : ℝ))
    rw [show t - (⌊t * (n + 1)⌋₊ : ℕ) / (n + 1 : ℝ) = (t * (n + 1) - (⌊t * (n + 1)⌋₊ : ℕ)) / (n + 1) by field_simp,
      abs_div, abs_of_pos n0, abs_of_nonneg (by linarith)]
    gcongr; linarith
  refine ⟨⌊t * (n + 1)⌋₊, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.floor_le_of_le ?_)), ?_⟩
  · push_cast; rw [ht]; gcongr
  · have := Finset.add_le_sum (fun i _ => ring_nonneg b ((⌊t * (n + 1)⌋₊ : ℕ) / (n + 1 : ℝ))
      (Nat.one_div_pos_of_nat (n := n)) (x.2.1 i)) (Finset.mem_univ p) (Finset.mem_univ q) ne
    rw [near p rfl, near q hpq.symm] at this
    linarith

lemma crowded_bound {m : ℕ} (hm : 0 < m) (R : ℝ) (b : ℂ) (S n : ℕ) :
    (EdgeLists.diskLaw R m : Measure ListSpace) (Crowded b S n) ≤
      ENNReal.ofReal ((S * (n + 1) + 1) * (64 * (1 / (n + 1 : ℝ)) ^ 2)) := by
  change (EdgeCanonical.law m).map (fun g => EdgeLists.read R (EdgeCanonical.window m g)) _ ≤ _
  rw [Measure.map_apply (EdgeLists.measurable_read R m) (crowded_open b S n).measurableSet]
  have hs : 0 < 1 / (n + 1 : ℝ) := Nat.one_div_pos_of_nat
  calc _ ≤ EdgeCanonical.law m (⋃ k ∈ Finset.range (S * (n + 1) + 1),
        {g | statistic (ring b (k / (n + 1 : ℝ)) hs) (EdgeCanonical.window m g).roots ∈ Ioi 1}) := by
        refine measure_mono fun g ⟨k, hk, lt⟩ => mem_iUnion₂.2 ⟨k, hk, ?_⟩
        exact lt.trans_le (sum_read_le R _ fun z => ring_nonneg _ _ _ z)
    _ ≤ ∑ k ∈ Finset.range (S * (n + 1) + 1), ENNReal.ofReal (64 * (1 / (n + 1 : ℝ)) ^ 2) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ring_bound b _ hs m hm)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast; rfl

/-- In a finite Gaussian matrix the distances of the eigenvalues from a given point are different. -/
theorem untied_finite {m : ℕ} (hm : 0 < m) (R : ℝ) (b : ℂ) :
    ∀ᵐ g ∂EdgeCanonical.law m, Untied b (EdgeLists.read R (EdgeCanonical.window m g)) := by
  have h := untied_of_bound (crowded_bound hm R b)
  exact ae_of_ae_map (EdgeLists.measurable_read R m).aemeasurable h

variable (D : Disks)

/-- The laws of the lists on one disk converge along a sequence of sizes. -/
lemma exists_sizes : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (EdgeLists.joint D.R ∘ s) atTop (𝓝 (circularLaw D)) := by
  obtain ⟨s, hs, h⟩ := EdgeLists.chosen_subseq D.R D.pos D.clear
  exact ⟨s, hs.tendsto_atTop, h⟩

/-- An open event of the lists has at most the probability which it has for large finite matrices. -/
lemma open_bound {U : Set Lists} (hU : IsOpen U) {ε : ℝ≥0∞}
    (h : ∀ᶠ m in atTop, EdgeCanonical.law m {g | EdgeLists.lists D.R m g ∈ U} ≤ ε) :
    (circularLaw D : Measure Lists) U ≤ ε := by
  obtain ⟨s, hs, t⟩ := exists_sizes D
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto t hU).trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro c hc
  obtain ⟨n, h1, h2⟩ := (hc.and (hs.eventually h)).exists
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  exact Measure.map_apply (EdgeLists.measurable_lists D.R (s n)) hU.measurableSet

/-- **The distances from a given point are different.** -/
theorem untied_ae (b : ℂ) : ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ R, Untied b (x R) := by
  refine ae_all_iff.2 fun R => ?_
  suffices h : ∀ᵐ y ∂(circularLaw D : Measure Lists).map (fun x => x R), Untied b y from
    ae_of_ae_map (measurable_pi_apply R).aemeasurable h
  refine untied_of_bound fun S n => ?_
  rw [Measure.map_apply (measurable_pi_apply R) (crowded_open b S n).measurableSet]
  refine open_bound D ((crowded_open b S n).preimage (continuous_apply R)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine le_trans (le_of_eq ?_) (crowded_bound hm (D.R R) b S n)
  exact (Measure.map_apply (EdgeLists.measurable_read (D.R R) m) (crowded_open b S n).measurableSet).symm

/-! ### Consistency -/

lemma extends_closed (r : ℝ) : IsClosed {p : ListSpace × ListSpace | Extends r p.1 p.2} := by
  rw [← isOpen_compl_iff]
  have e : {p : ListSpace × ListSpace | Extends r p.1 p.2}ᶜ =
      ⋃ k : ℕ, ⋃ l : ℕ, Prod.map (put k) (put l) ''
        ((fun y => (put k y.1, put l y.2)) ⁻¹' {p : ListSpace × ListSpace | Extends r p.1 p.2}ᶜ) := by
    ext ⟨⟨k, a⟩, ⟨l, b⟩⟩
    refine ⟨fun h => mem_iUnion₂.2 ⟨k, l, (a, b), h, rfl⟩, fun h => ?_⟩
    obtain ⟨k', l', y, hy, e⟩ := mem_iUnion₂.1 h
    rw [← e]; exact hy
  rw [e]
  refine isOpen_iUnion fun k => isOpen_iUnion fun l => ((put_embedding k).prodMap (put_embedding l)).isOpenMap _ ?_
  rw [preimage_compl, isOpen_compl_iff]
  have : (fun y : ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) × ((Fin l → ℂ) × (Fin l → Fin l → ℂ)) => (put k y.1, put l y.2)) ⁻¹'
      {p : ListSpace × ListSpace | Extends r p.1 p.2} =
      ⋃ e : {e : Fin k → Fin l // Function.Injective e}, {y | (∀ p, y.1.1 p = y.2.1 (e.1 p)) ∧
        (∀ p q, y.1.2 p q = y.2.2 (e.1 p) (e.1 q)) ∧ ∀ q, q ∉ range e.1 → r ≤ ‖y.2.1 q‖} := by
    ext y
    simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨e, h, h'⟩ => ⟨e, h, h'⟩, fun ⟨e, h, h'⟩ => ⟨e, h, h'⟩⟩
  rw [this]
  refine isClosed_iUnion_of_finite fun e => ?_
  simp only [ofPred_and, ofPred_forall]
  refine .inter (isClosed_iInter fun p => isClosed_eq (by fun_prop) (by fun_prop)) (.inter
    (isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)))

lemma extends_read {r s : ℝ} (h : r ≤ s) (A : WindowPencil) :
    Extends r (EdgeLists.read r A) (EdgeLists.read s A) := by
  classical
  let u := (EdgeLists.read s A).2.1
  have hs : A.inside s = Finset.univ.val.map u := WindowPencil.diskList_eq s A
  let T : Finset (Fin (EdgeLists.read s A).1) := {i | ‖u i‖ ≤ r}
  let f : Fin T.card ≃ T := T.equivFin.symm
  have hr : A.inside r = Finset.univ.val.map fun i => u (f i) := by
    have a : A.inside r = (A.inside s).filter fun z => ‖z‖ ≤ r := by
      change A.roots.filter _ = (A.roots.filter _).filter _
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ => ⟨fun k => ⟨k, k.trans h⟩, fun k => k.1⟩
    have b : (Finset.univ.val.map fun i => u (f i)) = T.val.map u := by
      have := congrArg (Multiset.map u) (congrArg Finset.val (Finset.attach_map_val (s := T)))
      rw [← this, Finset.map_val, Multiset.map_map]
      have c : (Finset.univ : Finset T).val = (Finset.univ : Finset (Fin T.card)).val.map f :=
        congrArg Finset.val (Finset.map_univ_equiv f).symm
      rw [← Finset.univ_eq_attach, c, Multiset.map_map]; rfl
    rw [a, b, hs, Multiset.filter_map]; rfl
  obtain ⟨e, he⟩ := EdgeLists.reorder hr
  rw [he]
  refine ⟨fun i => f (e i), fun i j k => e.injective (f.injective (Subtype.ext k)), fun p => rfl, fun p q => rfl,
    fun q hq => ?_⟩
  by_contra c
  refine hq ⟨e.symm (f.symm ⟨q, by simpa [T] using (not_le.1 c).le⟩), by simp⟩

/-- **The lists on different disks are consistent.** -/
theorem consistent_ae : ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i j, D.R i ≤ D.R j → Extends (D.R i) (x i) (x j) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases h : D.R i ≤ D.R j
  · have t : Continuous fun x : Lists => (x i, x j) := (continuous_apply i).prodMk (continuous_apply j)
    have c : IsOpen {x : Lists | ¬Extends (D.R i) (x i) (x j)} := (extends_closed (D.R i)).isOpen_compl.preimage t
    have := open_bound D c (ε := 0) (.of_forall fun m => by
      have : {g | EdgeLists.lists D.R m g ∈ {x : Lists | ¬Extends (D.R i) (x i) (x j)}} = ∅ :=
        eq_empty_of_forall_notMem fun g hg => hg (extends_read h _)
      rw [this, measure_empty])
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 this)] with x hx _ using not_not.1 hx
  · simp [h]

/-- The disks can be chosen in increasing order. -/
lemma exists_disks : ∃ D : Disks, Monotone D.R := by
  obtain ⟨D⟩ := disks_exist
  let k : ℕ → ℕ := fun j => Nat.rec 0 (fun _ a => max (a + 1) ⌈D.R a⌉₊) j
  have ks (j : ℕ) : k (j + 1) = max (k j + 1) ⌈D.R (k j)⌉₊ := rfl
  have kj (j : ℕ) : j ≤ k j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [ks]; omega
  refine ⟨⟨fun j => D.R (k j), fun j => (Nat.cast_le.2 (kj j)).trans_lt (D.margin _), fun j => D.clear _⟩,
    monotone_nat_of_le_succ fun j => ?_⟩
  have : (⌈D.R (k j)⌉₊ : ℝ) ≤ k (j + 1) := Nat.cast_le.2 (by rw [ks]; exact le_max_right _ _)
  exact ((Nat.le_ceil _).trans this).trans (D.margin _).le

/-! ### Infinite lists -/

/-- The density of the edge eigenvalues in the left half-plane is at least `1/(2 π)`. -/
lemma density_lower {z : ℂ} (hz : z.re ≤ 0) : 1 / (2 * π) ≤ (Further.edgeDensity 1 z).toReal := by
  have e : (1 : ℝ) ≤ Further.erfc (√2 * z.re / √1) := by
    have m : √2 * z.re / √1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hz) (Real.sqrt_nonneg _)
    have h0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
      simpa using integral_gaussian_Ioi 1
    have i : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by simpa using integrable_exp_neg_mul_sq one_pos
    have := setIntegral_mono_set i.integrableOn (.of_forall fun t => (Real.exp_pos _).le)
      (.of_forall fun t ht => Ioi_subset_Ioi m ht)
    rw [h0] at this
    have p : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    calc (1 : ℝ) = 2 / √π * (√π / 2) := by field_simp
      _ ≤ _ := by unfold Further.erfc; gcongr
  rw [Further.edgeDensity, ENNReal.toReal_ofReal (by positivity)]
  exact le_mul_of_one_le_right (by positivity) e

/-- A smooth function with values in `[0, 1]` which is one on a large disk in the left half-plane. -/
def plateau {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump (-(2 * ρ : ℝ) : ℂ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩

lemma plateau_test {ρ : ℝ} (hρ : 0 < ρ) : Test (plateau hρ) := ⟨(plateau hρ).contDiff, (plateau hρ).hasCompactSupport⟩

lemma plateau_goal {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ 2 / 2 ≤ Further.Edge.goal (plateau hρ) := by
  let B := closedBall (-(2 * ρ : ℝ) : ℂ) ρ
  have i : Integrable fun z => plateau hρ z * (Further.edgeDensity 1 z).toReal := by
    refine ((plateau hρ).continuous.integrable_of_hasCompactSupport (plateau hρ).hasCompactSupport).mul_bdd
      (c := 1 / π) Further.Edge.measurable_density.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact Further.Edge.density_bound z
  have v : volume.real B = ρ ^ 2 * π := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le]; rfl
  calc ρ ^ 2 / 2 = ∫ z, B.indicator (fun _ => 1 / (2 * π)) z := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, v, smul_eq_mul]
        field_simp
    _ ≤ _ := integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)) i fun z => by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        change _ ≤ plateau hρ z * _
        rw [(plateau hρ).one_of_mem_closedBall hz, one_mul]
        refine density_lower ?_
        have h1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz)
        have h2 := (abs_le.1 h1).2
        simp at h2
        linarith
      · rw [indicator_of_notMem hz]
        exact mul_nonneg (plateau hρ).nonneg ENNReal.toReal_nonneg

/-- With large probability a large finite matrix has many eigenvalues on a large disk. -/
lemma few_finite {ρ : ℝ} (hρ : 0 < ρ) {K : ℕ} (hK : 8 * K ≤ ρ ^ 2) : ∀ᶠ m in atTop,
    EdgeCanonical.law m {g | statistic (plateau hρ) (EdgeCanonical.window m g).roots ∈ Iio (K : ℝ)} ≤
      ENNReal.ofReal (16 / ρ ^ 2) := by
  have tf := plateau_test hρ
  have r0 : 0 < ρ ^ 2 := by positivity
  filter_upwards [eventually_gt_atTop 0, (Further.Edge.mean_limit tf).eventually_const_lt
    (show ρ ^ 2 / 4 < _ from lt_of_lt_of_le (by linarith) (plateau_goal hρ))] with m hm lower
  rw [law_statistic hm tf measurableSet_Iio]
  let f := Further.Edge.shift (plateau hρ) m
  have ts : Test f := Further.Edge.shifted tf m
  have f0 (z) : 0 ≤ f z := (plateau hρ).nonneg
  have f1 (z) : f z ≤ 1 := (plateau hρ).le_one
  have ts2 : Test fun z => f z ^ 2 := ⟨ts.smooth.pow 2, by
    simp only [sq]; exact ts.compact.mul_right⟩
  obtain ⟨V, iV⟩ := variance_bound m ts.smooth.continuous f0 (Further.Edge.int_rho ts m) (Further.Edge.int_rho ts2 m)
  obtain ⟨M, hM⟩ : ∃ M, M = EdgePositive.mean m f := ⟨_, rfl⟩
  have M0 : ρ ^ 2 / 4 < M := hM ▸ lower
  have V' : ∫ z, ((∑ i, f (z i)) - M) ^ 2 ∂ensemble m ≤ M := by
    rw [hM]
    refine V.trans (integral_mono (Further.Edge.int_rho ts2 m) (Further.Edge.int_rho ts m) fun z => ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith [f0 z, f1 z]) (rho_nonneg m z)
  have c := mul_meas_ge_le_integral_of_nonneg (μ := ensemble m) (f := fun z => ((∑ i, f (z i)) - M) ^ 2)
    (.of_forall fun z => sq_nonneg _) (hM ▸ iV) ((M / 2) ^ 2)
  have p : (ensemble m).real {z | (M / 2) ^ 2 ≤ ((∑ i, f (z i)) - M) ^ 2} ≤ 16 / ρ ^ 2 := by
    have M1 : 0 < M := by linarith
    have : (M / 2) ^ 2 * (ensemble m).real {z | (M / 2) ^ 2 ≤ ((∑ i, f (z i)) - M) ^ 2} ≤ M := c.trans V'
    rw [le_div_iff₀ r0]
    have h := measureReal_nonneg (μ := ensemble m) (s := {z | (M / 2) ^ 2 ≤ ((∑ i, f (z i)) - M) ^ 2})
    have k : M * (ensemble m).real {z | (M / 2) ^ 2 ≤ ((∑ i, f (z i)) - M) ^ 2} ≤ 4 := by
      by_contra bad
      nlinarith
    nlinarith
  refine (measure_mono fun z hz => ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal p))
  have hz : ∑ i, f (z i) < K := hz
  change (M / 2) ^ 2 ≤ ((∑ i, f (z i)) - M) ^ 2
  have : ∑ i, f (z i) ≤ M / 2 := by linarith
  nlinarith

/-- **The lists have no bounded number of points.** -/
theorem infinite_ae : ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ K : ℕ, ∃ R, K ≤ (x R).1 := by
  refine ae_all_iff.2 fun K => ?_
  have key (n : ℕ) (hn : 8 * K ≤ (n + 1 : ℝ) ^ 2) :
      (circularLaw D : Measure Lists) {x | ∀ R, (x R).1 < K} ≤ ENNReal.ofReal (16 / (n + 1 : ℝ) ^ 2) := by
    have hρ : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨R, hR⟩ := exists_nat_ge (4 * (n + 1 : ℝ))
    let U : Set ListSpace := {x | ∑ i, plateau hρ (x.2.1 i) < K}
    have oU : IsOpen U := isOpen_lt (continuous_sigma fun j => by
      change Continuous fun a : (Fin j → ℂ) × (Fin j → Fin j → ℂ) => ∑ i, plateau hρ (a.1 i)
      exact continuous_finsetSum _ fun i _ => (plateau hρ).continuous.comp ((continuous_apply i).comp continuous_fst))
      continuous_const
    have sub : {x : Lists | ∀ R, (x R).1 < K} ⊆ (fun x : Lists => x R) ⁻¹' U := fun x hx => by
      change ∑ i, plateau hρ ((x R).2.1 i) < K
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (plateau hρ).le_one) ?_
      simpa using hx R
    refine (measure_mono sub).trans (open_bound D (oU.preimage (continuous_apply R)) ?_)
    filter_upwards [few_finite hρ hn] with m hm
    refine le_trans (measure_mono fun g hg => ?_) hm
    have hg : ∑ i, plateau hρ ((EdgeLists.read (D.R R) (EdgeCanonical.window m g)).2.1 i) < K := hg
    rwa [sum_read_eq _ fun z hz => ?_] at hg
    have h1 : dist z (-(2 * (n + 1) : ℝ) : ℂ) < 2 * (n + 1) := lt_of_not_ge fun k => hz ((plateau hρ).zero_of_le_dist k)
    have h2 := norm_le_of_mem_closedBall (mem_closedBall.2 h1.le)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [D.margin R]
  have null : (circularLaw D : Measure Lists) {x | ∀ R, (x R).1 < K} = 0 := by
    have big : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have t := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop big)
    rw [ENNReal.ofReal_zero] at t
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto t ((big.eventually_ge_atTop (8 * K : ℝ)).mono fun n hn => key n hn))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with x hx
  simpa using hx

end SparseEdge.EigenvalueLimits
