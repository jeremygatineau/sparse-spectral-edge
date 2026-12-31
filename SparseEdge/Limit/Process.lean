module

public import SparseEdge.Assembly.Edge
public import SparseEdge.Limit.Space
public import SparseEdge.Limit.Statistics

@[expose] public section


/-! # The Ginibre edge process

The points √m (λ_j(G/√m) - 1) of standard Gaussian matrices, real or circular, converge in law as m → ∞ along all sizes
(`exists_process`). The laws of the stored configurations are tight, since the numbers of points in the annuli are tight
(`laws_tight`). A limit Q along an ultrafilter exists by the theorem of Prokhorov, and because the laws of the
statistics form Cauchy sequences, their limits are those under Q for the whole sequence. The law Q for the noise N is
`edgeLaw N`, and the point process is `points` on this probability space (`edge_process`, `edge_limit`). It is unique:
any two limits have the same laws of statistics (`process_unique`). -/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process Eigen Assembly

variable {N : Noise}

/-! ### Tightness -/

lemma number_le_card (S : Set ℂ) (Y : Multiset ℂ) : number S Y ≤ Y.card := by
  classical
  rw [number, codes, Multiset.length_sort, Multiset.card_map]; exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma points_card {m : ℕ} (g : Fin m × Fin m × Fin N.c → ℝ) : (ginibrePoints N g).card ≤ m := by
  rw [ginibrePoints, Multiset.card_map, eigenvalues]
  exact (Polynomial.card_roots' _).trans_eq (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

/-- The number of points in an annulus is tight, uniformly in all sizes. -/
lemma number_tight (hN : N = complexNoise ∨ N = realNoise) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ, ∀ m,
    (std (Fin m × Fin m × Fin N.c)).real {g | C < number (annulus n) (ginibrePoints N g)} ≤ ε := by
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau ((n:ℝ)+1)
  obtain ⟨C, hC⟩ := statistics_tight hN tχ ε hε
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 hC
  refine ⟨max ⌈C⌉₊ m₀, fun m => ?_⟩
  rcases le_total m₀ m with h | h
  · refine (measureReal_mono fun g hg => ?_).trans (hm m h)
    have hg : max ⌈C⌉₊ m₀ < number (annulus n) (ginibrePoints N g) := hg
    have a : C < number (annulus n) (ginibrePoints N g) :=
      (Nat.ceil_le.1 (le_max_left ⌈C⌉₊ m₀)).trans_lt (by exact_mod_cast hg)
    rw [number_eq] at a
    refine (a.trans_le (statistic_le (fun x => ?_) _)).trans_le (le_abs_self _)
    by_cases hx : x ∈ annulus n
    · rw [indicator_of_mem hx, χ1 x hx.2.le, Pi.one_apply]
    · rw [indicator_of_notMem hx]; exact χ0 x
  · have : {g : Fin m × Fin m × Fin N.c → ℝ | max ⌈C⌉₊ m₀ < number (annulus n) (ginibrePoints N g)} = ∅ :=
      eq_empty_of_forall_notMem fun g hg => (lt_of_lt_of_le (hg : _ < _)
        ((number_le_card _ _).trans ((points_card g).trans h))).not_ge (le_max_right _ _)
    rw [this, measureReal_empty]; exact hε.le

/-- The configuration of the edge points of a matrix is measurable. -/
lemma measurable_edge (N : Noise) (m : ℕ) :
    Measurable fun g : Fin m × Fin m × Fin N.c → ℝ => store (ginibrePoints N g) :=
  measurable_store fun _ tf => measurable_ginibre N tf

/-- The law of the configuration of the edge points. -/
def edgeLaws (N : Noise) (m : ℕ) : ProbabilityMeasure Configuration :=
  ⟨(std (Fin m × Fin m × Fin N.c)).map fun g => store (ginibrePoints N g), inferInstance⟩

/-- **The laws are tight.** -/
theorem laws_tight (hN : N = complexNoise ∨ N = realNoise) :
    IsTightMeasureSet {((μ : ProbabilityMeasure Configuration) : Measure Configuration) | μ ∈ range (edgeLaws N)} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose C hC using fun n => number_tight hN n (show (0:ℝ) < δ n from δ0 n)
  refine ⟨_, compact_box C, ?_⟩
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  have e : ((edgeLaws N m : ProbabilityMeasure Configuration) : Measure Configuration)
      {x : Configuration | ∀ n, (x n).1 ≤ C n ∧ ∀ j, ‖((x n).2 j : ℂ)‖ ≤ n+1}ᶜ =
      std (Fin m × Fin m × Fin N.c) ((fun g => store (ginibrePoints N g)) ⁻¹'
        {x : Configuration | ∀ n, (x n).1 ≤ C n ∧ ∀ j, ‖((x n).2 j : ℂ)‖ ≤ n+1}ᶜ) :=
    Measure.map_apply (measurable_edge N m) (compact_box C).isClosed.measurableSet.compl
  rw [e]
  refine ((measure_mono (t := ⋃ n, {g | C n < number (annulus n) (ginibrePoints N g)}) fun g hg => ?_).trans
    (measure_iUnion_le _)).trans ((tsum_le_tsum fun n => ?_).trans hδ.le)
  · by_contra c
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at c
    exact hg fun n => ⟨c n, fun j => (pick_mem (center_mem n) j _).2.le⟩
  · have := ENNReal.ofReal_le_ofReal (hC n m)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal] at this

/-! ### The limit -/

/-- **The edge points of Gaussian matrices converge in law to a point process**, along all sizes, for real and for
circular noise. -/
theorem exists_process (hN : N = complexNoise ∨ N = realNoise) : ∃ Q : ProbabilityMeasure Configuration,
    ∀ (k : ℕ) (f : Fin k → ℂ → ℝ), (∀ i, Test (f i)) →
      TendstoInDistribution (fun m (g : Fin m × Fin m × Fin N.c → ℝ) i => statistic (f i) (ginibrePoints N g)) atTop
        (fun x i => ∫ z, f i z ∂points x) (fun _ => std _) (Q : Measure Configuration) := by
  obtain ⟨Q, -, hQ⟩ := (isCompact_closure_of_isTightMeasureSet (laws_tight hN)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map (edgeLaws N)) (le_principal_iff.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩ :
      edgeLaws N ⁻¹' closure (range (edgeLaws N)) ∈ hyperfilter ℕ))
  have hQ : Tendsto (edgeLaws N) (hyperfilter ℕ) (𝓝 Q) := hQ
  refine ⟨Q, fun k f tf => ?_⟩
  have cont (i) : Continuous fun x : Configuration => ∫ z, f i z ∂points x := by
    obtain ⟨R, hR⟩ := (tf i).compact.isBounded.subset_closedBall 0
    obtain ⟨K, K1⟩ := exists_nat_gt R
    simp only [integral_points (tf i).smooth.continuous (tf i).compact fun z (h : (K:ℝ) ≤ ‖z‖) =>
      image_eq_zero_of_notMem_tsupport fun c => (mem_closedBall_zero_iff.1 (hR c)).not_gt (K1.trans_le h)]
    exact continuous_pairing (tf i).smooth.continuous K
  have cont : Continuous fun (x : Configuration) i => ∫ z, f i z ∂points x := continuous_pi cont
  have mX (m : ℕ) : Measurable fun (g : Fin m × Fin m × Fin N.c → ℝ) i => statistic (f i) (ginibrePoints N g) :=
    Measurable.of_eval fun i => measurable_ginibre N (tf i)
  refine ⟨fun m => (mX m).aemeasurable, cont.measurable.aemeasurable, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F₀ ⟨C, hC⟩ ⟨L, hL⟩
  let F : (Fin k → ℝ) →ᵇ ℝ := ⟨⟨F₀, hL.continuous⟩, C, hC⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (statistics_cauchy hN tf F hL)
  have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ (F.compContinuous ⟨_, cont⟩)
  have e (m : ℕ) : ∫ x, F.compContinuous ⟨_, cont⟩ x ∂(edgeLaws N m : Measure Configuration) =
      ∫ g, F (fun i => statistic (f i) (ginibrePoints N g)) ∂std (Fin m × Fin m × Fin N.c) := by
    refine (integral_map (measurable_edge N m).aemeasurable
      (F.compContinuous ⟨_, cont⟩).continuous.aestronglyMeasurable).trans ?_
    refine integral_congr_ae (.of_forall fun g => congrArg F (funext fun i => ?_))
    exact integral_store (tf i).smooth.continuous (tf i).compact _
  simp only [e] at q
  have eq := tendsto_nhds_unique q (hl.mono_left Nat.hyperfilter_le_atTop)
  have i1 := integral_map (μ := (Q : Measure Configuration)) cont.measurable.aemeasurable
    F.continuous.aestronglyMeasurable
  have goal : Tendsto (fun m : ℕ => ∫ g, F (fun i => statistic (f i) (ginibrePoints N g))
    ∂std (Fin m × Fin m × Fin N.c)) atTop (𝓝 (∫ y, F y ∂(Q : Measure Configuration).map
      fun x i => ∫ z, f i z ∂points x)) := by rw [i1]; exact eq ▸ hl
  refine goal.congr fun m => ?_
  exact (integral_map (mX m).aemeasurable F.continuous.aestronglyMeasurable).symm

open scoped Classical in
/-- **The law of the Ginibre edge process** for real or circular noise, on the space of configurations. -/
def edgeLaw (N : Noise) : ProbabilityMeasure Configuration :=
  if h : N = complexNoise ∨ N = realNoise then (exists_process h).choose else edgeLaws N 0

/-- **The Ginibre edge process** `points` under the law `edgeLaw N` is the limit in law of the points
√m (λ_j(G/√m) - 1), along all sizes m. -/
theorem edge_process (hN : N = complexNoise ∨ N = realNoise) {k : ℕ} {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) :
    TendstoInDistribution (fun m (g : Fin m × Fin m × Fin N.c → ℝ) i => statistic (f i) (ginibrePoints N g)) atTop
      (fun x i => ∫ z, f i z ∂points x) (fun _ => std _) (edgeLaw N : Measure Configuration) := by
  rw [edgeLaw, dite_eq_left hN]
  exact (exists_process hN).choose_spec k f tf

/-- **The edge limit exists** for the Ginibre edge process. -/
theorem edge_limit (hN : N = complexNoise ∨ N = realNoise) : EdgeLimit N (edgeLaw N : Measure Configuration) points :=
  fun _ _ tf => by
    have h := edge_process hN tf
    have two : Tendsto (fun M : ℕ => 2*M) atTop atTop := tendsto_id.const_mul_atTop' two_pos
    exact ⟨fun M => h.forall_aemeasurable (2*M), h.aemeasurable_limit, h.tendsto.comp two⟩

/-- **The limit process is unique**: two random measures which are edge limits have the same joint laws of the
integrals of test functions. -/
theorem process_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {E : Ω → Measure ℂ} {E' : Ω' → Measure ℂ}
    (h : EdgeLimit N P E) (h' : EdgeLimit N P' E') {k : ℕ} {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) :
    P.map (fun ω i => ∫ x, f i x ∂E ω) = P'.map fun ω i => ∫ x, f i x ∂E' ω :=
  congrArg (fun μ : ProbabilityMeasure (Fin k → ℝ) => (μ : Measure (Fin k → ℝ)))
    (tendsto_nhds_unique (h k f tf).tendsto (h' k f tf).tendsto)

end SparseEdge.Limit
