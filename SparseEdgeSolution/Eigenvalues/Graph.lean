module

public import SparseEdgeSolution.Eigenvalues.EdgeLaw

@[expose] public section

/-!
# The windows of the graph

The library gives the joint limit of the sums over pairs of eigenvalues near `√(λ/d) u`, with their overlaps.
A window with another centre on the same ray is a shift of these eigenvalues by a function of the Perron eigenvalue.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Bulk.JointEdge Limit Limit.WindowPencil MicroLaw Eigen Assembly
open scoped ComplexConjugate Matrix BoundedContinuousFunction NNReal
set_option synthInstance.maxSize 1024

variable {d : ℝ≥0} {n : ℕ}

/-! ### The objects of the statements and of the library -/

lemma scaled_eq (d : ℝ≥0) (A : Graph n) : scaled d A = normalized d A := by
  ext i j
  simp only [scaled, adjacency, normalized, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  push_cast
  split_ifs <;> simp [div_eq_mul_inv]

lemma perronRoot_eq (A : Graph n) : perronRoot A = Perron.perronRoot A := by
  rw [perronRoot, Perron.perronRoot]
  congr 2
  ext i j
  simp only [adjacency, Walks.adjacency, Perron.cx, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma fluctuations_eq (d : ℝ≥0) (A : Graph n) :
    fluctuations d A = (Perron.perron d A, graphScore d n A) := by
  rw [fluctuations, Perron.perron, perronRoot_eq]
  congr 1
  rcases n.eq_zero_or_pos with rfl | h
  · simp [graphScore, MicroLaw.score]
  · rw [graphScore, MicroLaw.score]
    have : (n : ℝ) ≠ 0 := by positivity
    congr 2
    field_simp

lemma gaussianPair_eq (hd : 1 < d) : gaussianPair d = pairLaw d := by
  have : (0 : ℝ) < d := by exact_mod_cast zero_lt_one.trans hd
  unfold gaussianPair pairLaw MicroLaw.gaussPair
  congr 1
  funext g
  rw [div_pow, one_pow, Real.sq_sqrt this.le, one_div_mul_eq_div]

lemma graphLaw_eq (d : ℝ≥0) (n : ℕ) : graphLaw d n = Assembly.graphLaw d n := rfl

instance (d : ℝ≥0) (n : ℕ) : IsProbabilityMeasure (graphLaw d n) := by rw [graphLaw_eq]; infer_instance

/-- The eigenvalues in the coordinate of the library with their overlaps. The enumeration does not matter. -/
def graphList (d : ℝ≥0) (u w : ℂ) (A : Graph n) : ListSpace :=
  put n (fun j => position d u true A (nearest (scaled d A) w j),
    fun j k => EdgeMarks.entry d A (nearest (scaled d A) w j) (nearest (scaled d A) w k))

/-- **The window of the graph orders its list.** -/
theorem graph_orders (d : ℝ≥0) {u : ℂ} (hu : ‖u‖ = 1) (s ρ : ℝ) (A : Graph n) :
    Orders (s, ((√(n / edgeConst d) * (√(perronRoot A / d) - ρ) : ℝ) : ℂ))
      (window (scaled d A) √(n / edgeConst d) √(edgeConst d * n) (s * u) (ρ * u))
      fun _ => graphList d u (ρ * u) A := by
  have uu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have pos (x : ℂ) : position d u true A x + ((√(n / edgeConst d) * (√(perronRoot A / d) - ρ) : ℝ) : ℂ) =
      √(n / edgeConst d) * (conj u * (x - ρ * u)) := by
    simp only [position, ite_true, perronRoot_eq, edgeConst]
    push_cast
    linear_combination (-(√(n / (d / (d - 1)) : ℝ) : ℂ) * √(Perron.perronRoot A / d) + √(n / (d / (d - 1)) : ℝ) * ρ) * uu
  refine window_orders (position d u true A) (Real.sqrt_nonneg (n / edgeConst d)) (fun x => ?_) (fun x => ?_)
    fun R => ⟨id, Function.injective_id, fun p => rfl, fun p q => ?_, fun i _ => ⟨i, rfl⟩⟩
  · rw [pos]; simp only [map_mul, Complex.conj_ofReal]; ring
  · rw [pos, norm_mul, norm_mul, Complex.norm_conj, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · change EdgeMarks.entry d A _ _ = _
    rw [EdgeMarks.entry, overlap_eq, ← scaled_eq]; rfl

variable {Γ : Type*} [Fintype Γ]

omit [Fintype Γ] in
/-- The readings of the graph are the pair sums of the library. -/
lemma readPair_graph (hd : 1 < (d : ℝ)) {I : Type*} (u : ℕ → Γ → ℂ) (hu : ∀ n r, ‖u n r‖ = 1) (r : I → Γ)
    (f : I → TestFn) (hn : 0 < n) (A : Graph n) (w : I → ℂ) (i : I) :
    readPair (f i) 0 (graphList d (u n (r i)) (w i) A) =
      EdgeCompare.graphValues d u r f (fun _ => true) n A i := by
  rw [EdgeMarks.graph_values hd u hu r f _ hn, eigenvalues, ← scaled_eq, (nearest_spec (scaled d A) (w i)).1]
  simp only [statistic, Multiset.map_map]
  simp only [readPair, graphList, put, add_zero]
  rfl

/-- The limiting data: the Gaussian pair and independent families of lists. -/
abbrev limitData (d : ℝ≥0) (Γ : Type*) [Fintype Γ] : Measure ((ℝ × ℝ) × (Γ → Lists)) :=
  (pairLaw d).prod (Measure.pi fun _ : Γ => (circularLaw disks : Measure Lists))

/-- The Gaussian pair and the lists of the library have this law. -/
lemma limitData_preserving (d : ℝ≥0) {v : Γ → ℂ} (nonreal : ∀ r, (v r).im ≠ 0) :
    MeasurePreserving (fun x : Source Γ => (x.1, fun r => (x.2 r).2.2)) (experiment d v disks) (limitData d Γ) := by
  have one (r : Γ) : MeasurePreserving (fun w : JointEdge.Window => w.2.2)
      (joint (Limit.symmetry_cases (v r)) disks : Measure JointEdge.Window) (circularLaw disks : Measure Lists) := by
    refine ⟨by fun_prop, ?_⟩
    have b : MicroLaw.Closing.symmetry (v r) = complexNoise := by simp [MicroLaw.Closing.symmetry, nonreal r]
    have e := (show ∀ {N : Noise} (h : N = complexNoise ∨ N = realNoise), N = complexNoise →
      (joint h disks).map (fun x => x.2.2) = circularLaw disks from
        by rintro N h rfl; exact joint_marks disks) (Limit.symmetry_cases (v r)) b
    rw [← e, ProbabilityMeasure.toMeasure_map]
  exact (MeasurePreserving.id _).prod (measurePreserving_pi _ _ one)

/-- The limit can be read on another probability space. -/
lemma transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ n, Ω n → E} {T : A → B} {Y : B → E} (h : TendstoInDistribution X atTop (Y ∘ T) P μ)
    (hT : MeasurePreserving T μ ν) (hY : Measurable Y) : TendstoInDistribution X atTop Y P ν := by
  refine ⟨h.forall_aemeasurable, hY.aemeasurable, h.tendsto.trans (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))⟩
  change μ.map (Y ∘ T) = ν.map Y
  rw [← hT.map_eq, Measure.map_map hY hT.measurable]

variable [DecidableEq Γ]

/-- The readings of the graph converge jointly with the fluctuations. -/
lemma graph_readings (hd : 1 < (d : ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) (nonreal : ∀ r, (v r).im ≠ 0)
    {u : ℕ → Γ → ℂ} (hu : ∀ n r, ‖u n r‖ = 1) (lim : ∀ r, Tendsto (fun n => u n r) atTop (𝓝 (v r)))
    (w : ∀ n, Graph n → Γ → ℂ) {I : Type} [Fintype I] (k : I → Key Γ) :
    TendstoInDistribution (fun n (A : Graph n) => (fluctuations d A,
        fun i => value (fun r _ => graphList d (u n r) (w n A r) A) (k i))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Lists) => (x.1, fun i => value x.2 (k i))) (graphLaw d) (limitData d Γ) := by
  let r (i : I) : Γ := (Fintype.equivFin Γ).symm (k i).1
  have h := JointEdge.spatial hd hv distinct u hu lim (fun r h => absurd h (nonreal r)) disks (J := Fin 0)
    Fin.elim0 Fin.elim0 (fun i => i.elim0) r (fun i => nonreal _) (f := fun i => (k i).2.2.1)
    (fun i => (k i).2.2.2.1) (fun i => ((k i).2.1 : ℝ)) (fun i => (k i).2.2.2.2) (fun _ => true)
  have h' := h.continuous_comp (g := fun y => (y.1.1.1.1, fun i => Real.arctan (y.2 i)))
    (by have := Real.continuous_arctan; fun_prop)
  have m : Measurable fun x : (ℝ × ℝ) × (Γ → Lists) => (x.1, fun i => value x.2 (k i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      (((continuous_apply _).comp continuous_value).measurable).comp measurable_snd)
  have t := transfer (Y := fun x : (ℝ × ℝ) × (Γ → Lists) => (x.1, fun i => value x.2 (k i)))
    (h'.congr (fun _ => .rfl) (.of_forall fun x => ?_)) (limitData_preserving d nonreal) m
  · refine ⟨fun n => Measurable.of_discrete.aemeasurable, t.aemeasurable_limit, t.tendsto.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Subtype.ext (congrArg (fun X => Measure.map X (graphLaw d n)) ?_)
    funext A
    refine Prod.ext (fluctuations_eq d A).symm (funext fun i => congrArg Real.arctan ?_)
    exact (readPair_graph hd u hu r (fun i => (k i).2.2.1) hn A (fun i => w n A (r i)) i).symm
  · refine Prod.ext rfl (funext fun i => congrArg Real.arctan ?_)
    simp [extra, translated, shift, index, r]

/-! ### The limit theorem with parameters -/

section
variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [DecidableEq Γ] in
/-- Almost surely the limiting lists have ordered windows, also when the shift depends on the Gaussian pair. -/
lemma order_ae_pair (d : ℝ≥0) {κ : ℝ × ℝ → ℝ × ℂ} (mκ : Measurable κ) (pos : ∀ g, 0 < (κ g).1) (r : Γ) :
    ∀ᵐ x ∂limitData d Γ, Strict (κ x.1) (order (κ x.1) (x.2 r)) (x.2 r) := by
  have q : QuasiMeasurePreserving (fun x : (ℝ × ℝ) × (Γ → Lists) => x.2 r) (limitData d Γ)
      (circularLaw disks : Measure Lists) :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Γ => (circularLaw disks : Measure Lists)) r).comp
      Measure.quasiMeasurePreserving_snd
  have un : ∀ᵐ x ∂limitData d Γ, ∀ R : ℕ, Untied (κ x.1).2 (x.2 r R) := by
    refine ae_all_iff.2 fun R => ?_
    have m : MeasurableSet {x : (ℝ × ℝ) × (Γ → Lists) | Untied (κ x.1).2 (x.2 r R)} :=
      (measurableSet_untied R).preimage ((mκ.comp measurable_fst).prodMk ((measurable_pi_apply r).comp measurable_snd))
    refine (Measure.ae_prod_iff_ae_ae m).2 (.of_forall fun g => ?_)
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Γ => (circularLaw disks : Measure Lists)) r).ae
      ((untied_ae disks (κ g).2).mono fun x h => h R)
  filter_upwards [un, q.ae (consistent_ae disks), q.ae (infinite_ae disks)] with x u c i
  obtain ⟨w, y, o, st, _⟩ := exists_ordered disks.margin (fun i j h => c i j (disks_mono h)) u i (pos x.1)
  rw [o.order_eq u]
  exact ⟨u, y, o, st⟩

omit [Fintype Γ] [DecidableEq Γ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
lemma continuous_slice {κ : Γ → (ℝ × ℝ) × Θ → ℝ × ℂ} {θ₀ : Θ} (cont : ∀ r g, ContinuousAt (κ r) (g, θ₀)) (r : Γ) :
    Continuous fun g : ℝ × ℝ => κ r (g, θ₀) :=
  continuous_iff_continuousAt.2 fun g => ContinuousAt.comp (f := fun g : ℝ × ℝ => (g, θ₀)) (cont r g) (by fun_prop)

omit [Fintype Γ] [DecidableEq Γ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
lemma measurable_windows {κ : Γ → (ℝ × ℝ) × Θ → ℝ × ℂ} {θ₀ : Θ} (cont : ∀ r g, ContinuousAt (κ r) (g, θ₀)) :
    Measurable fun x : (ℝ × ℝ) × (Γ → Lists) => fun r => order (κ r (x.1, θ₀)) (x.2 r) :=
    measurable_pi_iff.2 fun r => by
      have m : Measurable fun x : (ℝ × ℝ) × (Γ → Lists) => (κ r (x.1, θ₀), x.2 r) :=
        ((continuous_slice cont r).measurable.comp measurable_fst).prodMk ((measurable_pi_apply r).comp measurable_snd)
      have h := measurable_order.comp m
      simpa only [Function.comp_def] using h

set_option maxHeartbeats 1000000 in
/-- The convergence in law of parameters and windows. -/
lemma windows_graph (hd : 1 < (d : ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) (nonreal : ∀ r, (v r).im ≠ 0)
    {u : ℕ → Γ → ℂ} (hu : ∀ n r, ‖u n r‖ = 1) (lim : ∀ r, Tendsto (fun n => u n r) atTop (𝓝 (v r)))
    (w : ∀ n, Graph n → Γ → ℂ) (W : ∀ n, Graph n → Γ → Window) {θ : ℕ → Θ} {θ₀ : Θ} (hθ : Tendsto θ atTop (𝓝 θ₀))
    (κ : Γ → (ℝ × ℝ) × Θ → ℝ × ℂ) (cont : ∀ r g, ContinuousAt (κ r) (g, θ₀)) (pos : ∀ r g, 0 < (κ r (g, θ₀)).1)
    (ord : ∀ n A r, Orders (κ r (fluctuations d A, θ n)) (W n A r) fun _ => graphList d (u n r) (w n A r) A) :
    TendstoInDistribution (fun n (A : Graph n) => ((fluctuations d A, θ n), W n A)) atTop
      (fun x : (ℝ × ℝ) × (Γ → Lists) => ((x.1, θ₀), fun r => order (κ r (x.1, θ₀)) (x.2 r))) (graphLaw d)
      (limitData d Γ) := by
  have fin (I : Type) [Fintype I] (k : I → Key Γ) : TendstoInDistribution
      (fun n (A : Graph n) => ((fluctuations d A, θ n), fun i => value (fun r _ => graphList d (u n r) (w n A r) A) (k i)))
      atTop (fun x : (ℝ × ℝ) × (Γ → Lists) => ((x.1, θ₀), fun i => value x.2 (k i))) (graphLaw d) (limitData d Γ) :=
    (with_parameter (graph_readings hd hv distinct nonreal hu lim w k) hθ).continuous_comp
      (g := fun y : ((ℝ × ℝ) × (I → ℝ)) × Θ => ((y.1.1, y.2), y.1.2)) (by fun_prop)
  have good : ∀ᵐ x ∂limitData d Γ, ∀ r, ContinuousAt (κ r) (x.1, θ₀) ∧
      Strict (κ r (x.1, θ₀)) (order (κ r (x.1, θ₀)) (x.2 r)) (x.2 r) :=
    ae_all_iff.2 fun r => (order_ae_pair d (continuous_slice cont r).measurable (pos r) r).mono fun x h => ⟨cont r x.1, h⟩
  have m₀ : Measurable fun x : (ℝ × ℝ) × (Γ → Lists) => (x.1, θ₀) := measurable_fst.prodMk measurable_const
  exact windows_limit κ (x := fun n A r _ => graphList d (u n r) (w n A r) A) (x₀ := fun x => x.2)
      (fun n => .of_discrete) (fun n => .of_discrete) m₀ (measurable_windows cont) (fun n => .of_forall fun A => ord n A) good fin
end

end SparseEdge.EigenvalueLimits
