module

public import SparseEdgeSolution.NoiseSensitivity.Views

@[expose] public section


/-! # The critical laws -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Bulk.EdgeMixed (space distLaw)
open SparseEdge.Prediction (Consistent coupled finiteCopies sharedLaw Shared copy correlation)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace
instance : PolishSpace Limit.Configuration := by
  have (n : ℕ) : PolishSpace (ℕ × (ℕ → Limit.Outside n)) := inferInstance
  unfold Limit.Configuration
  exact { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
instance : PolishSpace Lists := inferInstance
instance : PolishSpace Stored := inferInstance

/-! ### Families of windows as families of numbers -/

/-- All readings of a family of windows. -/
def trace {I : Type} (w : I → Window) (q : I × ℕ × Bool) : ℝ :=
  bif q.2.2 then (readings (w q.1) q.2.1).2 else (readings (w q.1) q.2.1).1

lemma trace_gather {I : Type} {w : I → Window} {y : I × ℕ × Bool → ℝ}
    (h : ∀ i, gather (fun q => y (i, q)) = readings (w i)) : y = trace w := by
  funext ⟨i, j, b⟩
  have := congrFun (h i) j
  cases b
  · exact congrArg Prod.fst this
  · exact congrArg Prod.snd this

lemma embedding_trace (I : Type) : IsEmbedding (trace (I := I)) := by
  let e (y : I → ℕ → ℝ × ℝ) (q : I × ℕ × Bool) : ℝ := bif q.2.2 then (y q.1 q.2.1).2 else (y q.1 q.2.1).1
  have he : Continuous e := continuous_pi fun ⟨i, j, b⟩ => by cases b <;> (simp only [e, Bool.cond_true, Bool.cond_false]; fun_prop)
  have left : Function.LeftInverse (fun (y : I × ℕ × Bool → ℝ) i j => (y (i, j, false), y (i, j, true))) e :=
    fun y => by funext i j; simp [e]
  exact (left.isEmbedding (by fun_prop) he).comp (.piMap fun _ => embedding)

/-! ### Convergence in law -/

section law
variable {Ω : ℕ → Type*} {Ω' X E : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] {P : ∀ n, Measure (Ω n)}
  {Q : Measure Ω'} [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
  [TopologicalSpace X] [mX : MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [mE : MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace.PseudoMetrizableSpace E] in
lemma comap_eq {e : X → E} (he : IsInducing e) : mX = MeasurableSpace.comap e mE := by
  rw [BorelSpace.measurable_eq (α := E), BorelSpace.measurable_eq (α := X)]
  exact (congrArg (@borel X) he.eq_induced).trans borel_comap

omit [TopologicalSpace.PseudoMetrizableSpace E] in
/-- A measurable function factors through an inducing map. -/
lemma exists_factor {e : X → E} (he : IsInducing e) {f : X → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∃ g : E → ℝ, Measurable g ∧ (∀ y, |g y| ≤ B ∨ B < 0) ∧ ∀ x, g (e x) = f x := by
  have m : @Measurable X ℝ (MeasurableSpace.comap e mE) _ f := comap_eq he ▸ mf
  obtain ⟨g, mg, rfl⟩ := m.exists_eq_measurable_comp
  refine ⟨fun y => max (-B) (min B (g y)), by fun_prop, fun y => ?_, fun x => ?_⟩
  · by_cases h : B < 0
    · exact .inr h
    · left; rw [abs_le]; grind
  · have := abs_le.1 (hB x)
    simp only [Function.comp_apply] at this
    grind

/-- Convergence in law of the images under an inducing map gives convergence of the means of bounded tests which are
almost surely continuous within a set of full measure. -/
theorem law_within {e : X → E} (he : IsInducing e) {Z : ∀ n, Ω n → E} {Z' : Ω' → E} {W : ∀ n, Ω n → X} {W' : Ω' → X}
    (h : TendstoInDistribution Z atTop Z' P Q) (hZ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, Z n ω = e (W n ω))
    (hZ' : ∀ᵐ ω ∂Q, Z' ω = e (W' ω)) {f : X → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (S : Set X)
    (hS : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, W n ω ∈ S)
    (hS' : ∀ᵐ ω ∂Q, W' ω ∈ S ∧ ContinuousWithinAt f S (W' ω)) :
    Tendsto (fun n => ∫ ω, f (W n ω) ∂P n) atTop (𝓝 (∫ ω, f (W' ω) ∂Q)) := by
  obtain ⟨g, mg, gB, ge⟩ := exists_factor he mf hB
  have hne : Nonempty Ω' := Q.nonempty_of_neZero
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (W' hne.some))
  obtain ⟨g', mg', gB', ge', c⟩ := Prediction.exists_extension (e '' S) mg fun y => (gB y).resolve_right B0.not_gt
  have t := Prediction.law_mean h mg' gB' (by
    filter_upwards [hZ', hS'] with ω a b
    rw [a]
    refine c _ (subset_closure (mem_image_of_mem e b.1)) ?_
    have := b.2.tendsto
    rw [ContinuousWithinAt, ← he.map_nhdsWithin_eq, tendsto_map'_iff, ge]
    exact this.congr fun x => (ge x).symm)
  have right : ∫ ω, g' (Z' ω) ∂Q = ∫ ω, f (W' ω) ∂Q := integral_congr_ae (by
    filter_upwards [hZ', hS'] with ω a b
    rw [a, ge' _ (mem_image_of_mem e b.1), ge])
  rw [right] at t
  refine t.congr' ?_
  filter_upwards [hZ, hS] with n a b
  refine integral_congr_ae ?_
  filter_upwards [a, b] with ω a b
  rw [a, ge' _ (mem_image_of_mem e b), ge]

/-- The same for bounded continuous functions. -/
theorem law_continuous {e : X → E} (he : IsInducing e) {Z : ∀ n, Ω n → E} {Z' : Ω' → E} {W : ∀ n, Ω n → X} {W' : Ω' → X}
    (h : TendstoInDistribution Z atTop Z' P Q) (hZ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, Z n ω = e (W n ω))
    (hZ' : ∀ᵐ ω ∂Q, Z' ω = e (W' ω)) (F : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (W n ω) ∂P n) atTop (𝓝 (∫ ω, F (W' ω) ∂Q)) :=
  law_within he h hZ hZ' F.continuous.measurable (B := ‖F‖) (fun x => F.norm_coe_le_norm x) univ
    (.of_forall fun _ => .of_forall fun _ => mem_univ _)
    (.of_forall fun _ => ⟨mem_univ _, F.continuous.continuousAt.continuousWithinAt⟩)

omit [TopologicalSpace.PseudoMetrizableSpace E] in
lemma measurable_inducing {Y : Type*} [MeasurableSpace Y] {e : X → E} (he : IsInducing e) {f : Y → X}
    (h : Measurable fun y => e (f y)) : Measurable f := by
  rw [comap_eq he]
  exact measurable_comap_iff.2 h

omit [TopologicalSpace.PseudoMetrizableSpace E] in
/-- Measures with the same image under an inducing map are equal. -/
lemma map_injective {e : X → E} (he : IsInducing e) {μ ν : Measure X} (h : μ.map e = ν.map e) : μ = ν := by
  refine Measure.ext fun s hs => ?_
  rw [comap_eq he] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have me := he.continuous.measurable
  rw [← Measure.map_apply me ht, h, Measure.map_apply me ht]

end law

/-! ### Windows of stored windows -/

lemma toWindow_measurable {Ω : Type*} [MeasurableSpace Ω] (K : Field) {μ : Measure Ω} {f : Ω → Stored} (mf : Measurable f)
    (h : ∀ᵐ x ∂μ, Good K (f x)) : AEMeasurable (fun x => toWindow K (f x)) μ := by
  classical
  obtain ⟨t, sub, mt, nt⟩ := exists_measurable_superset_of_null (show μ {x | ¬ Good K (f x)} = 0 from h)
  refine ⟨t.piecewise (fun _ => empty) fun x => toWindow K (f x), measurable_inducing inducing ?_, ?_⟩
  · have e : (fun y => readings (t.piecewise (fun _ => empty) (fun x => toWindow K (f x)) y)) =
        t.piecewise (fun _ => readings empty) fun x => gather (fun q => (view K .effective q).read (0 : ℝ≥0) 0 (f x)) := by
      funext y
      by_cases hy : y ∈ t
      · simp [hy]
      · rw [piecewise_eq_of_notMem _ _ _ hy, piecewise_eq_of_notMem _ _ _ hy,
          gather_read (not_not.1 fun c => hy (sub c))]
        rfl
    rw [e]
    refine Measurable.piecewise mt measurable_const (continuous_gather.measurable.comp ?_)
    exact measurable_pi_iff.2 fun q => ((view K .effective q).continuous _ _).measurable.comp mf
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 nt] with x hx
    rw [piecewise_eq_of_notMem _ _ _ hx]

lemma toWindow_continuousOn (K : Field) : ContinuousOn (toWindow K) {x | Good K x} := by
  refine inducing.continuousOn_iff.2 ?_
  have c : Continuous fun x : Stored => gather (fun q => (view K .effective q).read (0 : ℝ≥0) 0 x) :=
    continuous_gather.comp (continuous_pi fun q => (view K .effective q).continuous _ _)
  exact c.continuousOn.congr fun x hx => (gather_read hx 0 .effective 0).symm

/-- A property of all images holds almost everywhere under the image law, if the map is continuous on a set of full
measure in a Polish space. -/
lemma ae_image {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {T : X → Y} {G : Set X} (c : ContinuousOn T G) {μ : Measure X}
    [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ G) (mT : AEMeasurable T μ) {p : Y → Prop} (hp : ∀ x ∈ G, p (T x)) :
    ∀ᵐ y ∂μ.map T, p y := by
  obtain ⟨t, sub, mt, nt⟩ := exists_measurable_superset_of_null (show μ Gᶜ = 0 from h)
  have (n : ℕ) : ∃ K ⊆ tᶜ, IsCompact K ∧ μ (tᶜ \ K) < ENNReal.ofReal (1 / (n + 1)) :=
    mt.compl.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp; positivity)
  choose K sK cK hK using this
  have G' n : K n ⊆ G := (sK n).trans (compl_subset_comm.1 sub)
  have mI : MeasurableSet (⋃ n, T '' K n) := .iUnion fun n => ((cK n).image_of_continuousOn (c.mono (G' n))).measurableSet
  have null : μ (⋃ n, K n)ᶜ = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ fun n => ?_)
      zero_le
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · calc μ (⋃ n, K n)ᶜ ≤ μ (t ∪ tᶜ \ K n) := measure_mono fun x hx => by
            by_cases hx' : x ∈ t
            · exact .inl hx'
            · exact .inr ⟨hx', fun k => hx (mem_iUnion.2 ⟨n, k⟩)⟩
        _ ≤ μ t + μ (tᶜ \ K n) := measure_union_le _ _
        _ ≤ _ := by rw [nt, zero_add]; exact (hK n).le
  have a : ∀ᵐ y ∂μ.map T, y ∈ ⋃ n, T '' K n := (ae_map_iff mT mI).2 (by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ ⋃ n, K n from null] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n, mem_image_of_mem T hn⟩)
  filter_upwards [a] with y hy
  obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hy
  exact hp x (G' n hx)

/-! ### The critical laws of the library -/

lemma Field.kind : ∀ K : Field, K.noise = complexNoise ∨ K.noise = realNoise
  | .real => .inr rfl
  | .complex => .inl rfl

lemma view_allowed (K : Field) (C : Circle) (q : ℕ × Bool) : (view K C q).allowed K.noise := by
  obtain ⟨j, b⟩ := q
  cases b <;> cases K <;> trivial

section critical
variable (K : Field) (D : Disks) (ι : Type) [Fintype ι] (τ : ℝ≥0∞)

lemma coupled_good : ∀ᵐ x ∂(coupled K.noise D ι τ : Measure (ι → Stored)), ∀ i, Good K (x i) := by
  cases K
  · exact .of_forall fun _ _ => trivial
  · exact Prediction.coupled_consistent D τ

lemma joint_good : ∀ᵐ x ∂(joint K.kind D : Measure Stored), Good K x := by
  cases K
  · exact .of_forall fun _ => trivial
  · exact Prediction.joint_consistent D

/-- The windows of a family of stored windows. -/
def pull (x : ι → Stored) (i : ι) : Window := toWindow K (x i)

variable {K ι} in
lemma pull_measurable {μ : Measure (ι → Stored)} (h : ∀ᵐ x ∂μ, ∀ i, Good K (x i)) : AEMeasurable (pull K ι) μ :=
  aemeasurable_pi_iff.2 fun i => toWindow_measurable K (measurable_pi_apply i) (h.mono fun _ k => k i)

/-- The critical law, as the image of the law of the library. -/
def critLaw : ProbabilityMeasure (ι → Window) :=
  ⟨(coupled K.noise D ι τ : Measure (ι → Stored)).map (pull K ι),
    (Measure.isProbabilityMeasure_map_iff (pull_measurable (coupled_good K D ι τ))).2 inferInstance⟩

/-- The Gaussian variables in the arrangement of the library. -/
def rearrange {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) : space K.noise m :=
  fun x => if (x.2.2 : ℕ) = 0 then (g (x.1, x.2.1)).1 else (g (x.1, x.2.1)).2

lemma measurable_rearrange (m : ℕ) : Measurable (rearrange K (m := m)) := by
  refine Measurable.of_eval fun x => ?_
  unfold rearrange
  split_ifs <;> fun_prop

lemma map_rearrange (m : ℕ) : (Measure.pi fun _ : Fin m × Fin m => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (rearrange K) = distLaw K.noise m := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_rearrange K m) (.univ_pi hs)]
  let t (x : Fin m × Fin m) : Set (ℝ × ℝ) := match K with
    | .real => s (x.1, x.2, (0 : Fin 1)) ×ˢ Set.univ
    | .complex => s (x.1, x.2, (0 : Fin 2)) ×ˢ s (x.1, x.2, (1 : Fin 2))
  have e : rearrange K ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Prod.forall, rearrange]
    cases K
    · exact forall_congr' fun i => forall_congr' fun j =>
        (Fin.forall_fin_one (p := fun a : Fin 1 => (if (a : ℕ) = 0 then (g (i, j)).1 else (g (i, j)).2) ∈ s (i, j, a))).trans
          (by simp [t])
    · exact forall_congr' fun i => forall_congr' fun j =>
        (Fin.forall_fin_two (p := fun a : Fin 2 => (if (a : ℕ) = 0 then (g (i, j)).1 else (g (i, j)).2) ∈ s (i, j, a))).trans
          (by simp [t])
  rw [e, Measure.pi_pi]
  simp only [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  cases K
  · exact (Measure.prod_prod _ _).trans (by
      rw [measure_univ, mul_one]
      exact (Fin.prod_univ_one fun a : Fin 1 => gaussianReal 0 1 (s (i, j, a))).symm)
  · exact (Measure.prod_prod _ _).trans (Fin.prod_univ_two fun a : Fin 2 => gaussianReal 0 1 (s (i, j, a))).symm

lemma mat_rearrange {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) :
    K.noise.mat (rearrange K g) = Matrix.of fun i j => K.entry (g (i, j)) := by
  ext i j
  cases K
  · change ∑ a : Fin 1, (_ : ℂ) = ((g (i, j)).1 : ℂ)
    rw [Fin.sum_univ_one]
    exact mul_one _
  · refine (Fin.sum_univ_two fun a : Fin 2 => ((rearrange .complex g (i, j, a) : ℝ) : ℂ) * complexNoise.e a).trans ?_
    change ((g (i, j)).1 : ℂ) * ((√2)⁻¹ : ℝ) + ((g (i, j)).2 : ℂ) * (((√2)⁻¹ : ℝ) * Complex.I) =
      ((g (i, j)).1 + (g (i, j)).2 * Complex.I) / √2
    push_cast; ring

instance (m : ℕ) : IsProbabilityMeasure (gaussians ι m) := by unfold gaussians; infer_instance

/-- The Gaussian variables of all copies, with the opposite sign. -/
def turn {m : ℕ} (g : Gaussians ι m) : Shared K.noise ι m := fun i => -rearrange K (g i)

lemma turn_preserving (m : ℕ) : MeasurePreserving (turn K ι (m := m)) (gaussians ι m) (sharedLaw K.noise ι m) := by
  exact measurePreserving_pi (fun _ => Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => distLaw K.noise m) (f := fun _ g => -rearrange K g) fun i =>
      (std_neg _).comp ⟨measurable_rearrange K m, map_rearrange K m⟩

omit [Fintype ι] in
lemma ginibre_turn {m : ℕ} (ρ : unitInterval) (g : Gaussians ι m) (i : ι) :
    K.noise.mat (-copy (ρ : ℝ) i (turn K ι g)) = ginibre K ρ g i := by
  have e : -copy (ρ : ℝ) i (turn K ι g) = √ρ • rearrange K (g none) + √(1 - ρ) • rearrange K (g (some i)) := by
    simp only [copy, turn, smul_neg]; abel
  have l (a b : ℝ) (x y : space K.noise m) : K.noise.mat (a • x + b • y) = (a : ℂ) • K.noise.mat x + (b : ℂ) • K.noise.mat y := by
    ext j k
    simp only [Noise.mat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  rw [e, l, mat_rearrange, mat_rearrange]
  rfl

variable {K D ι τ}

lemma critical_one {ρ : ℕ → unitInterval} (h : Critical ρ τ) (ht : τ ≠ ∞) : Tendsto (fun m => (ρ m : ℝ)) atTop (𝓝 1) := by
  have r : Tendsto (fun m : ℕ => ENNReal.ofReal √(m : ℝ)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have q := ENNReal.Tendsto.div h (.inr ENNReal.top_ne_zero) r (.inr ht)
  rw [ENNReal.div_top] at q
  have q' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp q
  have e : Tendsto (fun m => 1 - (ρ m : ℝ)) atTop (𝓝 0) := q'.congr' (by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have m0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have := sub_nonneg.2 (ρ m).2.2
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_div_of_pos m0, ENNReal.toReal_ofReal (by positivity)]
    field_simp)
  simpa using e.const_sub 1

/-- A critical sequence of correlations is a sequence of correlations at converging times. -/
lemma exists_time {ρ : ℕ → unitInterval} (h : Critical ρ τ) :
    ∃ t : ℕ → ℝ≥0∞, Tendsto t atTop (𝓝 τ) ∧ ∀ m, 0 < m → correlation m (t m) = ρ m := by
  let s (m : ℕ) : ℝ := √(m : ℝ) * (1 - (ρ m : ℝ))
  have hs : Tendsto (fun m => ENNReal.ofReal (s m)) atTop (𝓝 τ) := h
  refine ⟨fun m => ENNReal.ofReal (s m) / ENNReal.ofReal (ρ m), ?_, fun m hm => ?_⟩
  · by_cases ht : τ = ∞
    · subst ht
      refine tendsto_nhds_top_mono hs (.of_forall fun m => ?_)
      simpa using ENNReal.div_le_div_left (ENNReal.ofReal_le_one.2 (ρ m).2.2) (ENNReal.ofReal (s m))
    · have : Tendsto (fun m => ENNReal.ofReal (ρ m)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal (critical_one h ht)
      simpa using ENNReal.Tendsto.div hs (.inr one_ne_zero) this (.inl ENNReal.one_ne_top)
  · have m0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    beta_reduce
    rcases (ρ m).2.1.eq_or_lt with e | l
    · have : ENNReal.ofReal (s m) / ENNReal.ofReal (ρ m) = ∞ := by
        rw [← e, ENNReal.ofReal_zero, ENNReal.div_zero]
        simpa [s, ← e] using hm
      rw [this, correlation, ite_eq_left rfl, e]
    · have e : ENNReal.ofReal (s m) / ENNReal.ofReal (ρ m) = ENNReal.ofReal (s m / ρ m) := (ENNReal.ofReal_div_of_pos l).symm
      have s0 : 0 ≤ s m := mul_nonneg m0.le (sub_nonneg.2 (ρ m).2.2)
      rw [e, correlation, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg s0 l.le)]
      simp only [s]
      field_simp
      ring

lemma distribution_pull {Ω Ω₁ : ℕ → Type*} {Ω' E : Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω₁ n)]
    [MeasurableSpace Ω'] {P : ∀ n, Measure (Ω n)} {P₁ : ∀ n, Measure (Ω₁ n)} {Q : Measure Ω'} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (P₁ n)] [IsProbabilityMeasure Q] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' P Q) (mZ : ∀ n, Measurable (Z n))
    {φ : ∀ n, Ω₁ n → Ω n} (mφ : ∀ n, Measurable (φ n)) (e : ∀ n, (P₁ n).map (φ n) = P n) :
    TendstoInDistribution (fun n => Z n ∘ φ n) atTop Z' P₁ Q := by
  refine ⟨fun n => ((mZ n).comp (mφ n)).aemeasurable, h.aemeasurable_limit, h.tendsto.congr fun n => Subtype.ext ?_⟩
  change (P n).map (Z n) = (P₁ n).map (Z n ∘ φ n)
  rw [← Measure.map_map (mZ n) (mφ n), e]

theorem laws (D : Disks) (ι : Type) [Fintype ι] : Prediction.Critical 2 (Empty.elim : Empty → ℂ) (fun _ => Empty.elim) D ι :=
  Prediction.critical_completions (by norm_num) ⟨nofun, nofun, nofun, nofun, nofun⟩ D ι

variable (K D ι τ) in
/-- **The critical laws exist.** -/
theorem critLaw_critical : IsCriticalLaw K τ (critLaw K D ι τ) := by
  intro ρ hρ F
  obtain ⟨t, ht, ct⟩ := exists_time hρ
  let q (j : ι × ℕ × Bool) : View := view K .effective j.2
  have T := ((laws D ι).gaussian K.noise K.kind q Prod.fst (fun j => view_allowed K .effective j.2) 0 id t τ tendsto_id ht).1
  let φ (m : ℕ) (g : Gaussians ι m) : ι → Stored := Prediction.windows K.noise D m (correlation m (t m)) (turn K ι g)
  have mφ m : Measurable (φ m) := (Prediction.measurable_windows D _).comp (turn_preserving K ι m).measurable
  have U := distribution_pull T (P₁ := fun m => gaussians ι m) (φ := φ)
    (fun m => measurable_pi_iff.2 fun j =>
      ((q j).continuous _ _).measurable.comp (measurable_pi_apply (X := fun _ : ι => Stored) j.1)) mφ
    fun m => by
      change (gaussians ι m).map (Prediction.windows K.noise D m (correlation m (t m)) ∘ turn K ι) =
        (sharedLaw K.noise ι m).map (Prediction.windows K.noise D m (correlation m (t m)))
      rw [← Measure.map_map (Prediction.measurable_windows D _) (turn_preserving K ι m).measurable,
        (turn_preserving K ι m).map_eq]
  have res := law_continuous (embedding_trace ι).isInducing U (W := fun m g i => ginibreWindow K (ginibre K (ρ m) g i))
    (W' := pull K ι) ?_ ?_ F
  · refine res.trans (le_of_eq (congrArg 𝓝 ?_))
    exact (integral_map (pull_measurable (coupled_good K D ι τ)) F.continuous.measurable.aestronglyMeasurable).symm
  · filter_upwards [eventually_gt_atTop 0] with m hm
    refine .of_forall fun g => trace_gather fun i => ?_
    refine Eq.trans (congrArg gather (funext fun q => ?_)) ((gather_observe K 2 0 hm (copy (correlation m (t m)) i (turn K ι g))).trans ?_)
    · exact sample_eq D _ 0 hm _ _ (view_allowed K .effective q)
    · rw [ct m hm, ginibre_turn]
  · filter_upwards [coupled_good K D ι τ] with x hx
    exact trace_gather fun i => gather_read (hx i) 2 .effective 0

end critical

end SparseEdge.NoiseSensitivity
