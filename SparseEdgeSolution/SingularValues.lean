module

public import SparseEdgeSolution.SingularValues.Definitions
public import SparseEdge.Limit.ExactFirst
public import SparseEdge.Limit.PathMain
public import SparseEdge.Radius.Mixture

@[expose] public section

/-!
# Proof of the statements in `SparseEdgeChallenge.SingularValues`

The definitions are in `SparseEdgeSolution.SingularValues.Definitions`. The library `SparseEdge` proves the
limit theorems for its own space of configurations. The lemmas marked as bridges carry them over.
-/

noncomputable section
namespace SparseEdge.SingularValueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate

/-! ### Configurations and the clouds of the library

The library stores a configuration through the weights `(1 + x_j²)⁻¹` in decreasing order. The map
`toConfiguration` returns to the points. It is continuous, so convergence in law carries over. -/

section Bridge
open SingularValues (singularValues gramEigenvalues)
open MicroLaw.Process (Cloud cloud ordered)
open MicroLaw.Process renaming comp → unitWeight

/-- The point with weight `x`. -/
def point (x : ℝ) : ℝ≥0∞ := ((ENNReal.ofReal x)⁻¹ - 1) ^ (1 / 2 : ℝ)

/-- The points and the total weight of a cloud. -/
def toConfiguration (w : Cloud) : Configuration := (fun j => point (w.pt j), w.mass)

lemma continuous_point : Continuous point :=
  (ENNReal.continuous_rpow_const (y := 1 / 2)).comp ((ENNReal.continuous_sub_right 1).comp
    (continuous_inv.comp ENNReal.continuous_ofReal))

lemma continuous_toConfiguration : Continuous toConfiguration :=
  (continuous_pi fun j => continuous_point.comp (Cloud.continuous_pt j)).prodMk Cloud.continuous_mass

lemma point_antitone {x y : ℝ} (h : x ≤ y) : point y ≤ point x := by
  unfold point; gcongr

lemma point_zero : point 0 = ∞ := by simp [point]

lemma point_comp {s : ℝ} (hs : 0 ≤ s) : point (unitWeight s) = ENNReal.ofReal s := by
  rw [point, unitWeight, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ zero_le_one, add_sub_cancel_left,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg s) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs]

lemma weight_ofReal {s : ℝ} (hs : 0 ≤ s) : weight (ENNReal.ofReal s) = unitWeight s := by
  rw [weight, unitWeight, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sq_nonneg s), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

lemma weight_point {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : weight (point x) = x := by
  rcases h0.eq_or_lt with rfl | h
  · simp [point_zero, weight]
  · have a : 0 ≤ x⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ h).2 h1)
    have e : unitWeight √(x⁻¹ - 1) = x := by rw [unitWeight, Real.sq_sqrt a]; simp
    conv_lhs => rw [← e]
    rw [point_comp (Real.sqrt_nonneg _), weight_ofReal (Real.sqrt_nonneg _), e]

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)

/-- The two enumerations of the singular values differ by a permutation. -/
lemma exists_singularValues :
    ∃ e : Fin n ≃ Fin n, ∀ i, singularValues Q i = (toEuclideanLin Q).singularValues (e i) := by
  have h : LinearMap.adjoint (toEuclideanLin Q) ∘ₗ toEuclideanLin Q = toEuclideanLin (Qᴴ * Q) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same 2 Qᴴ Q).symm
  have key (S T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (e : S = T)
      (hS : S.IsSymmetric) (hT : T.IsSymmetric) {k : ℕ}
      (hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = k) (i : Fin k) :
      hS.eigenvalues hk i = hT.eigenvalues hk i := by subst e; rfl
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n)), fun i => ?_⟩
  rw [LinearMap.singularValues_of_lt _ (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n))
    (i := (((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n))) i : Fin n))
    ((Fin.is_lt _).trans_eq (Fintype.card_fin n).symm)]
  rw [singularValues, gramEigenvalues, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀]
  congr 1
  exact (key _ _ h _ _ _ _).symm

/-- The ordered weights are those of the singular values in increasing order. -/
lemma ordered_singularValues {j : ℕ} (hj : j < n) :
    ordered (fun i => unitWeight (singularValues Q i)) j =
      unitWeight ((toEuclideanLin Q).singularValues (n - 1 - j)) := by
  obtain ⟨e, he⟩ := exists_singularValues Q
  let v : Fin n → ℝ := fun i => -unitWeight (singularValues Q i)
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans e.symm
  have hτ (i : Fin n) : v (τ i) = -unitWeight ((toEuclideanLin Q).singularValues (n - 1 - i)) := by
    simp only [v, τ, he, Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 3; omega
  have mono : Monotone (v ∘ τ) := fun a b h => by
    simp only [Function.comp_apply, hτ, neg_le_neg_iff, unitWeight]
    have le := (toEuclideanLin Q).singularValues_antitone (show n - 1 - (b : ℕ) ≤ n - 1 - a by
      have : (a : ℕ) ≤ b := h
      omega)
    have nn := (toEuclideanLin Q).singularValues_nonneg (n - 1 - a)
    exact inv_anti₀ (by positivity) (by gcongr)
  have := congrFun (Tuple.unique_monotone (Tuple.monotone_sort v) mono) ⟨j, hj⟩
  simp only [Function.comp_apply, hτ] at this
  rw [ordered, dite_eq_left hj]
  exact neg_injective this

/-- **The cloud of a matrix is its configuration.** -/
theorem toConfiguration_cloud : toConfiguration (cloud Q) = configuration Q := by
  have p (j : ℕ) : point ((cloud Q).pt j) =
      if j < n then ENNReal.ofReal ((toEuclideanLin Q).singularValues (n - 1 - j)) else ∞ := by
    rw [cloud, MicroLaw.Process.config_pt]
    split_ifs with h
    · rw [ordered_singularValues Q h, point_comp ((toEuclideanLin Q).singularValues_nonneg _)]
    · rw [MicroLaw.Process.ordered_zero _ (not_lt.1 h), point_zero]
  refine Prod.ext (funext p) ?_
  change (cloud Q).mass = ∑ j ∈ Finset.range n, _
  simp only [← p, weight_point (Cloud.pt_nonneg _ _) (Cloud.pt_le _ _)]
  rw [cloud, MicroLaw.Process.config_mass]
  refine (MicroLaw.Process.ordered_tsum (fun i => unitWeight (singularValues Q i)) (f := id) rfl).symm.trans ?_
  exact tsum_eq_sum fun j hj => MicroLaw.Process.ordered_zero _ (by simpa using hj)

end Bridge

/-! ### Gaussian matrices -/

section Ginibre
open MicroLaw.Process (Cloud cloud ginibre ginibreLaw ginibreEdge gaussLaw_loss gaussLaw_nonempty gaussLaw_pos)
open MicroLaw (Noise realNoise complexNoise std)

/-- The noise of the library for each type of matrix. -/
def Field.noise : Field → Noise
  | .real => realNoise
  | .complex => complexNoise

/-- The Gaussian coordinates in the arrangement of the library. -/
def rearrange (K : Field) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) : Fin m × Fin m × Fin K.noise.c → ℝ :=
  fun x => if (x.2.2 : ℕ) = 0 then (g (x.1, x.2.1)).1 else (g (x.1, x.2.1)).2

lemma measurable_rearrange (K : Field) (m : ℕ) : Measurable (rearrange K (m := m)) := by
  refine Measurable.of_eval fun x => ?_
  unfold rearrange
  split_ifs <;> fun_prop

instance (m : ℕ) : IsProbabilityMeasure (gaussians m) := by unfold gaussians; infer_instance

lemma gaussians_rearrange (K : Field) (m : ℕ) : (gaussians m).map (rearrange K) = std _ := by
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
  rw [e, gaussians, Measure.pi_pi]
  simp only [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  cases K
  · exact (Measure.prod_prod _ _).trans (by
      rw [measure_univ, mul_one]
      exact (Fin.prod_univ_one fun a : Fin 1 => gaussianReal 0 1 (s (i, j, a))).symm)
  · exact (Measure.prod_prod _ _).trans (Fin.prod_univ_two fun a : Fin 2 => gaussianReal 0 1 (s (i, j, a))).symm

lemma ginibre_rearrange (K : Field) (ζ : ℂ) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) :
    ginibre K.noise ζ m (rearrange K g) = ginibreMatrix K ζ g := by
  have e : K.noise.mat (rearrange K g) = Matrix.of fun i j => K.entry (g (i, j)) := by
    ext i j
    cases K
    · change ∑ a : Fin 1, (_ : ℂ) = ((g (i, j)).1 : ℂ)
      rw [Fin.sum_univ_one]
      exact mul_one _
    · refine (Fin.sum_univ_two fun a : Fin 2 => ((rearrange .complex g (i, j, a) : ℝ) : ℂ) * complexNoise.e a).trans ?_
      change ((g (i, j)).1 : ℂ) * ((√2)⁻¹ : ℝ) + ((g (i, j)).2 : ℂ) * (((√2)⁻¹ : ℝ) * Complex.I) =
        ((g (i, j)).1 + (g (i, j)).2 * Complex.I) / √2
      push_cast; ring
  rw [ginibre, ginibreMatrix, e]

/-- The edge law of the library as a law on configurations. -/
def edgeLaw (K : Field) (p : ℝ) : ProbabilityMeasure Configuration :=
  (ginibreEdge K.noise p).map toConfiguration

lemma integral_edgeLaw (K : Field) (p : ℝ) (F : Configuration →ᵇ ℝ) :
    ∫ x, F x ∂(edgeLaw K p : Measure Configuration) =
      ∫ w, F (toConfiguration w) ∂(ginibreEdge K.noise p : Measure Cloud) :=
  integral_map continuous_toConfiguration.measurable.aemeasurable F.continuous.aestronglyMeasurable

lemma isEdgeLaw_edgeLaw (K : Field) (p : ℝ) : IsEdgeLaw K p (edgeLaw K p) := by
  intro ζ real lim F
  have t := MicroLaw.Process.ginibre_edge (N := K.noise) (p := p) (ζ := ζ)
    (by cases K; exacts [.inr ⟨rfl, real rfl⟩, .inl rfl]) lim
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t)
    (F.compContinuous ⟨_, continuous_toConfiguration⟩)
  rw [integral_edgeLaw]
  refine h.congr fun m => ?_
  have c : Continuous fun w => F (toConfiguration w) := F.continuous.comp continuous_toConfiguration
  refine (integral_map (MicroLaw.Process.ginibre_measurable _ _ _).aemeasurable c.aestronglyMeasurable).trans ?_
  rw [← gaussians_rearrange K m]
  refine (integral_map (measurable_rearrange K m).aemeasurable
    (c.measurable.comp (MicroLaw.Process.ginibre_measurable _ _ _)).aestronglyMeasurable).trans ?_
  exact integral_congr_ae (.of_forall fun g => congrArg F
    ((congrArg (fun Q => toConfiguration (cloud Q)) (ginibre_rearrange K _ g)).trans (toConfiguration_cloud _)))

/-- For every parameter there is a sequence of real shifts. -/
lemma exists_shifts (p : ℝ) : ∃ ζ : ℕ → ℂ, (∀ m, (ζ m).im = 0) ∧
    Tendsto (fun m : ℕ => √m * (‖ζ m‖ ^ 2 - 1)) atTop (𝓝 (-p)) := by
  refine ⟨fun m => (√(1 - p / √m) : ℝ), fun m => Complex.ofReal_im _, ?_⟩
  have s : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.eventually_gt_atTop 0, s.eventually_ge_atTop p] with m h0 h1
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 ((div_le_one h0).2 h1))]
  field_simp; ring

lemma IsEdgeLaw.eq {K : Field} {p : ℝ} {μ : ProbabilityMeasure Configuration} (h : IsEdgeLaw K p μ) :
    μ = edgeLaw K p := by
  obtain ⟨ζ, real, lim⟩ := exists_shifts p
  refine Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure Configuration))
    (ν := (edgeLaw K p : Measure Configuration)) fun F => ?_)
  exact tendsto_nhds_unique (h ζ (fun _ => real) lim F) (isEdgeLaw_edgeLaw K p ζ (fun _ => real) lim F)

end Ginibre

/-- **The Ginibre edge laws exist and are unique**, for real and complex matrices and all real `p`. -/
theorem edge_law_exists (K : Field) (p : ℝ) : ∃! μ, IsEdgeLaw K p μ := by
  exact ⟨edgeLaw K p, isEdgeLaw_edgeLaw K p, fun _ h => h.eq⟩

/-- **Properties of the Ginibre edge laws.** Almost surely the points are in increasing order, the
smallest one is positive and finite, and the total weight is the sum of the weights of the points.
So no weight is lost at infinity. -/
theorem edge_law_proper {K : Field} {p : ℝ} {μ : ProbabilityMeasure Configuration}
    (h : IsEdgeLaw K p μ) :
    ∀ᵐ x ∂(μ : Measure Configuration), Monotone x.1 ∧ 0 < x.1 0 ∧ x.1 0 < ∞ ∧
      HasSum (fun j => weight (x.1 j)) x.2 := by
  rw [h.eq]
  have k : ∃ ϑ, MicroLaw.Process.Kind K.noise ϑ := by
    cases K; exacts [⟨_, MicroLaw.Process.kind_real⟩, ⟨_, MicroLaw.Process.kind_complex⟩]
  obtain ⟨ϑ, k⟩ := k
  have c (j : ℕ) : Measurable fun x : Configuration => x.1 j := by fun_prop
  have w : Measurable weight := by unfold weight; fun_prop
  have nn (x : ℝ≥0∞) : 0 ≤ weight x := ENNReal.toReal_nonneg
  refine (ae_map_iff continuous_toConfiguration.measurable.aemeasurable ?_).2 ?_
  · simp only [Monotone, hasSum_iff_tendsto_nat_of_nonneg (fun _ => nn _), Set.ofPred_and, Set.ofPred_forall]
    refine .inter (.iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_le (c i) (c j)) ?_
    refine .inter (measurableSet_lt measurable_const (c 0)) (.inter (measurableSet_lt (c 0) measurable_const) ?_)
    exact measurableSet_tendsto_fun (fun n => Finset.measurable_fun_sum _ fun j _ => w.comp (c j)) measurable_snd
  filter_upwards [MicroLaw.Process.gaussLaw_loss k one_pos p, MicroLaw.Process.gaussLaw_nonempty k one_pos p,
    MicroLaw.Process.gaussLaw_pos k one_pos p] with x h0 h1 h2
  have e : (toConfiguration x).1 0 = point (x.pt 0) := rfl
  have s : weight (point (x.pt 0)) = x.pt 0 := weight_point (x.pt_nonneg _) (x.pt_le _)
  refine ⟨fun i j hij => point_antitone (x.pt_anti hij), ?_, ?_, ?_⟩
  · refine pos_iff_ne_zero.2 fun z => h2.ne ?_
    rw [← s, ← e, z]; simp [weight]
  · refine lt_top_iff_ne_top.2 fun z => h1.ne' ?_
    rw [← s, ← e, z]; simp [weight]
  · change HasSum (fun j => weight (point (x.pt j))) x.mass
    simp only [weight_point (x.pt_nonneg _) (x.pt_le _)]
    rw [sub_eq_zero.1 h0]
    exact x.pt_summable.hasSum

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ}
  {𝓖 : Field → ℝ → ProbabilityMeasure Configuration}

/-! ### Limits of the graph -/

section Graph
open MicroLaw.Process (Cloud cloud ginibreEdge sparseLaw)
open MicroLaw.Closing (symmetry)
open Limit.PathRound (Marks clouds clouds_continuous)

/-- Integrals against the joint law of a pair whose second coordinate is drawn from `k x`. -/
lemma integral_bind_pair {X Y Z : Type*} [MeasurableSpace X] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)] (f : X → Y → Z) (hf : ∀ x, Measurable (f x))
    (m : Measurable fun x => (κ x).map (f x)) (F : Z →ᵇ ℝ) :
    ∫ z, F z ∂(μ.bind fun x => (κ x).map (f x)) = ∫ x, ∫ y, F (f x y) ∂κ x ∂μ := by
  let K : Kernel X Z := ⟨_, m⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure ((κ x).map (f x)))⟩
  have e : (μ.bind fun x => (κ x).map (f x)) = (K ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]; rfl
  have i : Integrable F ((K ∘ₖ Kernel.const Unit μ) ()) :=
    Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖ (.of_forall F.norm_coe_le_norm)
  rw [e, Kernel.integral_comp i, Kernel.const_apply]
  exact integral_congr_ae (.of_forall fun x =>
    integral_map (hf x).aemeasurable F.continuous.measurable.aestronglyMeasurable)

variable {Γ : Type*} [Fintype Γ]

lemma noise_fieldAt (v : ℂ) : (fieldAt v).noise = symmetry v := by
  unfold fieldAt symmetry; split_ifs <;> rfl

/-- The product of the edge laws comes from the product law of the library. -/
lemma pi_edgeLaw (v : Γ → ℂ) (p : Γ → ℝ) :
    (Measure.pi fun r => (edgeLaw (fieldAt (v r)) (p r) : Measure Configuration)) =
      (Measure.pi fun r => (ginibreEdge (symmetry (v r)) (p r) : Measure Cloud)).map
        fun x r => toConfiguration (x r) := by
  rw [Measure.pi_map_pi fun _ => continuous_toConfiguration.measurable.aemeasurable]
  simp only [edgeLaw, noise_fieldAt, ProbabilityMeasure.toMeasure_map]

omit [Fintype Γ] in
lemma continuous_configurations : Continuous fun (x : Γ → Cloud) r => toConfiguration (x r) :=
  continuous_pi fun r => continuous_toConfiguration.comp (continuous_apply r)

lemma integral_pi {E : Type*} [TopologicalSpace E] (v : Γ → ℂ) (p : Γ → ℝ) (F : (E × (Γ → Configuration)) →ᵇ ℝ)
    (e : E) : ∫ x, F (e, x) ∂(Measure.pi fun r => (edgeLaw (fieldAt (v r)) (p r) : Measure Configuration)) =
      ∫ x, F (e, fun r => toConfiguration (x r))
        ∂(Measure.pi fun r => (ginibreEdge (symmetry (v r)) (p r) : Measure Cloud)) := by
  rw [pi_edgeLaw]
  exact integral_map continuous_configurations.measurable.aemeasurable
    (F.continuous.comp (by fun_prop : Continuous fun x : Γ → Configuration => (e, x))).aestronglyMeasurable

lemma IsEdgeFamily.eq {𝓖 : Field → ℝ → ProbabilityMeasure Configuration} (h : IsEdgeFamily 𝓖) : 𝓖 = edgeLaw :=
  funext fun K => funext fun p => (h K p).eq

lemma toConfiguration_edgeMatrix (d : ℝ≥0) (z : ℂ) {n : ℕ} (A : Graph n) :
    toConfiguration (cloud (MicroLaw.Closing.edgeMatrix d z A)) = configuration (edgeMatrix d z A) := by
  rw [toConfiguration_cloud]
  congr 1
  rw [MicroLaw.Closing.edgeMatrix, edgeMatrix]
  congr 1
  ext i j
  simp only [SingularValues.shifted, adjacency, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  push_cast
  ring

lemma edgeFluctuation_eq {d : ℝ≥0} (hd : 1 < d) {n : ℕ} (A : Graph n) :
    MicroLaw.score d (d / n) A = edgeFluctuation d A := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [MicroLaw.score, edgeFluctuation]
  · rw [MicroLaw.score, edgeFluctuation]
    congr 2
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp

/-- Convergence of integrals over the graph from convergence in law of a statistic. -/
lemma integral_graph {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {d : ℝ≥0}
    {X : ∀ n, Graph n → E} {ν : ProbabilityMeasure E}
    (h : Tendsto (fun n => sparseLaw d n (X n)) atTop (𝓝 ν)) (G : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, G (X n A) ∂graphLaw d n) atTop (𝓝 (∫ x, G x ∂(ν : Measure E))) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h G).congr fun n => ?_
  refine (integral_map Measurable.of_discrete.aemeasurable G.continuous.measurable.aestronglyMeasurable).trans ?_
  rw [Real.toNNReal_coe]; rfl

lemma gaussianPair_eq {d : ℝ≥0} (hd : 1 < d) :
    gaussianPair d = MicroLaw.gaussPair (1 / ((d : ℝ) - 1)) (1 / √(d : ℝ)) := by
  have : (0 : ℝ) < d := by exact_mod_cast zero_lt_one.trans hd
  unfold gaussianPair MicroLaw.gaussPair
  congr 1
  funext g
  rw [div_pow, one_pow, Real.sq_sqrt this.le, one_div_mul_eq_div]

omit [Fintype Γ] in
lemma measurable_firsts : Measurable fun (x : Γ → Cloud) r => (x r).first :=
  Measurable.of_eval fun r => ((((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt).comp
    (measurable_pi_apply r)

/-- Integrals against the limit law of the library with the marks of the walks. -/
lemma integral_limit [DecidableEq Γ] (d : ℝ) (v : Γ → ℂ) (Δ : Γ → ℝ) (μ : ProbabilityMeasure Marks)
    (G : (Marks × (Γ → Cloud)) →ᵇ ℝ) :
    ∫ y, G y ∂(Limit.PathRound.limit d v Δ μ : Measure (Marks × (Γ → Cloud))) =
      ∫ x, ∫ c, G (x, c) ∂(Measure.pi fun r =>
        (ginibreEdge (symmetry (v r)) ((x.1.1 - Δ r) / √(d / (d - 1))) : Measure Cloud))
        ∂(μ : Measure Marks) := by
  let κ (x : Marks) : Measure (Γ → Cloud) := (clouds d v Δ x.1.1 : Measure (Γ → Cloud))
  have e (x : Marks) : (Measure.dirac x).prod (κ x) = (κ x).map (Prod.mk x) := Measure.dirac_prod x
  have m := (Limit.PathRound.conditional d v Δ).measurable
  have a := funext e
  rw [show (Limit.PathRound.conditional d v Δ : Marks → Measure (Marks × (Γ → Cloud))) = _ from a] at m
  change ∫ y, G y ∂((μ : Measure Marks).bind fun x => (Measure.dirac x).prod (κ x)) = _
  rw [a]
  exact integral_bind_pair _ κ Prod.mk (fun x => measurable_prodMk_left) m G

/-- The inner integral depends measurably on the marks. -/
lemma measurable_inner [DecidableEq Γ] (d : ℝ) (v : Γ → ℂ) (Δ : Γ → ℝ) (G : (Marks × (Γ → Cloud)) →ᵇ ℝ) :
    Measurable fun x : Marks => ∫ c, G (x, c) ∂(Measure.pi fun r =>
        (ginibreEdge (symmetry (v r)) ((x.1.1 - Δ r) / √(d / (d - 1))) : Measure Cloud)) := by
  have h := (G.continuous.measurable.stronglyMeasurable.integral_kernel
    (κ := Limit.PathRound.conditional d v Δ)).measurable
  refine Eq.mp (congrArg Measurable (funext fun x => ?_)) h
  change ∫ y, G y ∂(Measure.dirac x).prod (clouds d v Δ x.1.1 : Measure (Γ → Cloud)) = _
  rw [Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable G.continuous.measurable.aestronglyMeasurable

/-- The law of the independent terms, with `P` as their sum. -/
lemma path_sum {d : ℝ≥0} (hd : 1 < (d : ℝ)) :
    (Limit.PathRound.pathLaw hd : Measure Perron.WalkVector).map Prod.snd =
      Measure.infinitePi (fun j : ℕ => gaussianReal 0 ((d⁻¹) ^ (j + 1))) ∧
    ∀ᵐ x ∂(Limit.PathRound.pathLaw hd : Measure Perron.WalkVector), ∑' j, x.2 j = x.1 := by
  have h := Limit.PathRound.pathLaw_spec hd
  obtain ⟨ind, law⟩ := h.increments
  have var (j : ℕ) : ((1 / (d : ℝ)) ^ (j + 1)).toNNReal = (d⁻¹) ^ (j + 1) := by
    rw [one_div, ← NNReal.coe_inv, ← NNReal.coe_pow, Real.toNNReal_coe]
  have nor (j : ℕ) : (Limit.PathRound.pathLaw hd : Measure Perron.WalkVector).map (Perron.WalkLimit.X j) =
      gaussianReal 0 ((d⁻¹) ^ (j + 1)) := by rw [law, ← var]; rfl
  constructor
  · have := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j => (Perron.WalkLimit.continuous_X j).measurable)).1 ind
    simp only [nor] at this
    exact this
  -- The terms are absolutely summable almost surely, since `E |X_j| ≤ d^(-(j+1)/2)`.
  set μ := (Limit.PathRound.pathLaw hd : Measure Perron.WalkVector)
  let r : ℝ := √(1 / d)
  have d0 : (0 : ℝ) < d := zero_lt_one.trans hd
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r1 : r < 1 := (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact (div_lt_one d0).2 hd)
  have rr : r ^ 2 = 1 / d := Real.sq_sqrt (by positivity)
  have mX (j : ℕ) : Measurable fun x : Perron.WalkVector => x.2 j := by fun_prop
  have bound (j : ℕ) : ∫⁻ x, ‖x.2 j‖ₑ ∂μ ≤ ENNReal.ofReal (r ^ (j + 1)) := by
    have m2 := (h.centered j).1
    have sq : ∫ x, x.2 j ^ 2 ∂μ = (r ^ (j + 1)) ^ 2 := by
      have := h.products j j
      simp only [ite_true, ← pow_two] at this
      rw [← pow_mul, mul_comm, pow_mul, rr]
      exact this
    have t0 : 0 < r ^ (j + 1) := by positivity
    refine (ofReal_integral_norm_eq_lintegral_eNorm (m2.integrable one_le_two)).symm.trans_le ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 := ((memLp_two_iff_integrable_sq (mX j).aestronglyMeasurable).1 m2).div_const (2 * r ^ (j + 1))
    refine (integral_mono (m2.integrable one_le_two).norm (i2.add (integrable_const (r ^ (j + 1) / 2)))
      fun x => ?_).trans_eq ?_
    · change |x.2 j| ≤ x.2 j ^ 2 / (2 * r ^ (j + 1)) + r ^ (j + 1) / 2
      have := sq_nonneg (|x.2 j| - r ^ (j + 1))
      rw [← sq_abs (x.2 j)]
      field_simp
      nlinarith
    · simp only [Pi.add_apply]
      rw [integral_add i2 (integrable_const _), integral_div, sq]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp; ring
  have fin : ∫⁻ x, ∑' j, ‖x.2 j‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun j => (mX j).eNorm.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum bound)
    have s : Summable fun j : ℕ => r ^ (j + 1) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one r0.le r1)
    exact s.tsum_ofReal_ne_top
  obtain ⟨φ, mono, t⟩ := h.in_measure.exists_seq_tendsto_ae
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (mX j).eNorm.aemeasurable) fin, t] with x a b
  have s : Summable x.2 := (tsum_eNorm_ne_top_iff_summable_norm.1 a.ne).of_norm
  exact tendsto_nhds_unique (s.hasSum.tendsto_sum_nat.comp mono.tendsto_atTop) b

section Marks
variable [DecidableEq Γ] {E : Type*} [TopologicalSpace E] {π : Marks → E}

/-- The mean over the edge laws of this file, given the marks. -/
def edgeMean (d : ℝ≥0) (v : Γ → ℂ) (Δ : Γ → ℝ) (F : (E × (Γ → Configuration)) →ᵇ ℝ) (e : E) (p : ℝ) : ℝ :=
  ∫ c, F (e, c) ∂(Measure.pi fun r =>
    (edgeLaw (fieldAt (v r)) ((p - Δ r) / √((d : ℝ) / (d - 1))) : Measure Configuration))

/-- A bounded continuous function on the configurations of the library. -/
def pull (cπ : Continuous π) (F : (E × (Γ → Configuration)) →ᵇ ℝ) : (Marks × (Γ → Cloud)) →ᵇ ℝ :=
  F.compContinuous ⟨fun x => (π x.1, fun r => toConfiguration (x.2 r)),
    (cπ.comp continuous_fst).prodMk (continuous_configurations.comp continuous_snd)⟩

omit [DecidableEq Γ] in
lemma edgeMean_eq (d : ℝ≥0) (v : Γ → ℂ) (Δ : Γ → ℝ) (cπ : Continuous π)
    (F : (E × (Γ → Configuration)) →ᵇ ℝ) (x : Marks) :
    edgeMean d v Δ F (π x) x.1.1 = ∫ c, pull cπ F (x, c) ∂(Measure.pi fun r =>
      (ginibreEdge (symmetry (v r)) ((x.1.1 - Δ r) / √((d : ℝ) / (d - 1))) : Measure Cloud)) :=
  integral_pi v _ F _

lemma measurable_edgeMean (d : ℝ≥0) (v : Γ → ℂ) (Δ : Γ → ℝ) (cπ : Continuous π)
    (F : (E × (Γ → Configuration)) →ᵇ ℝ) : Measurable fun x : Marks => edgeMean d v Δ F (π x) x.1.1 := by
  simp only [edgeMean_eq d v Δ cπ F]
  exact measurable_inner d v Δ (pull cπ F)

/-- The limit law at deterministic shifts, for every continuous function of the marks. -/
lemma limit_marks {d : ℝ≥0} (hd : 1 < (d : ℝ)) {v : Γ → ℂ} {z : Γ → ℕ → ℂ} (hz : Shifts v z)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (cπ : Continuous π) (F : (E × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (π (Limit.PathRound.marks d n A),
        fun r => configuration (edgeMatrix d (z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ x, edgeMean d v Δ F (π x) x.1.1
        ∂(Limit.PathRound.markLaw d (Limit.PathRound.pathLaw hd) : Measure Marks))) := by
  have h := Limit.PathRound.path_edge hd z hz.unit hz.tendsto hz.distinct hz.real hΔ
  let G := pull (Γ := Γ) cπ F
  have t := integral_graph h (G.compContinuous ⟨_, continuous_fst⟩)
  have mf : Measurable (Limit.PathRound.firsts (Γ := Γ)) :=
    measurable_id.prodMk (measurable_firsts.comp measurable_snd)
  have e : ∫ x, G x.1 ∂((Limit.PathRound.limit d v Δ (Limit.PathRound.markLaw d
      (Limit.PathRound.pathLaw hd))).map Limit.PathRound.firsts :
        Measure ((Marks × (Γ → Cloud)) × (Γ → ℝ))) =
      ∫ x, edgeMean d v Δ F (π x) x.1.1
        ∂(Limit.PathRound.markLaw d (Limit.PathRound.pathLaw hd) : Measure Marks) := by
    simp only [edgeMean_eq d v Δ cπ F]
    exact (integral_map mf.aemeasurable
      (G.continuous.comp continuous_fst).measurable.aestronglyMeasurable).trans (integral_limit d v Δ _ G)
  refine Tendsto.congr (fun n => ?_) (t.trans_eq (congrArg 𝓝 e))
  refine integral_congr_ae (.of_forall fun A => congrArg F ?_)
  exact Prod.ext rfl (funext fun r => toConfiguration_edgeMatrix d _ A)

end Marks

/-- The first two marks, the Perron root and the number of edges, have the law of the Gaussian pair. -/
lemma integral_firstMarks {d : ℝ≥0} (hd : 1 < (d : ℝ)) {J : ℝ × ℝ → ℝ} (mJ : Measurable J) :
    ∫ x, J x.1 ∂(Limit.PathRound.markLaw d (Limit.PathRound.pathLaw hd) : Measure Marks) =
      ∫ g, J g ∂gaussianPair d := by
  rw [gaussianPair_eq (by exact_mod_cast hd), ← Limit.PathRound.path_pair hd]
  exact (integral_map measurable_fst.aemeasurable mJ.aestronglyMeasurable).symm

lemma measurable_from_first {J : ℝ × ℝ → ℝ} (h : Measurable fun x : Marks => J x.1) : Measurable J :=
  h.comp (measurable_prodMk_right (y := ((fun _ => 0, fun _ => 0) : (ℕ → ℝ) × (ℕ → ℝ))))

/-- The same mean as a function of the first two marks alone. -/
lemma measurable_edgeMean_pair [DecidableEq Γ] (d : ℝ≥0) (v : Γ → ℂ) (Δ : Γ → ℝ)
    (F : ((ℝ × ℝ) × (Γ → Configuration)) →ᵇ ℝ) : Measurable fun g : ℝ × ℝ => edgeMean d v Δ F g g.1 := by
  have h := measurable_edgeMean d v Δ (π := Prod.fst) continuous_fst F
  exact measurable_from_first h

end Graph

/-! ### Failure of universality

The count `∑ (1 + (x_j/κ)²)⁻¹` of a configuration grows like `κ^(4/3) + p κ^(2/3)/3` under the Ginibre edge law with
parameter `p`. The first term excludes a rescaling, and the second one shows the parameter. -/

section Universality
open MicroLaw.Process (Cloud)
open MicroLaw.Process renaming comp → unitWeight
open Radius (excess normalized)

/-- The points of a configuration, multiplied by `a`. -/
def dilate (a : ℝ) (x : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal a * x j

lemma continuous_dilate (a : ℝ) : Continuous (dilate a) :=
  continuous_pi fun j => (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_apply j)

lemma configuration_smul {a : ℝ} (ha : 0 < a) {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (configuration ((a : ℂ) • Q)).1 = dilate a (configuration Q).1 := by
  funext j
  by_cases hj : j < n
  · have inj {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : unitWeight s = unitWeight t) : s = t := by
      have := congrArg point h
      rw [point_comp hs, point_comp ht] at this
      exact (ENNReal.ofReal_eq_ofReal_iff hs ht).1 this
    have nn (R : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) := (toEuclideanLin R).singularValues_nonneg i
    have e : (toEuclideanLin ((a : ℂ) • Q)).singularValues (n - 1 - j) =
        a * (toEuclideanLin Q).singularValues (n - 1 - j) := by
      obtain ⟨σ, hσ⟩ := exists_singularValues Q
      obtain ⟨τ, hτ⟩ := exists_singularValues ((a : ℂ) • Q)
      let f : Fin n → ℝ := fun i => -(toEuclideanLin ((a : ℂ) • Q)).singularValues i
      have mf : Monotone f := fun i k h => neg_le_neg ((toEuclideanLin ((a : ℂ) • Q)).singularValues_antitone h)
      let π : Equiv.Perm (Fin n) := σ.symm.trans τ
      have hπ : f ∘ π = fun i : Fin n => -(a * (toEuclideanLin Q).singularValues i) := by
        funext i
        simp only [f, π, Function.comp_apply, Equiv.trans_apply, ← hτ, SingularValues.singularValues_smul ha, hσ,
          Equiv.apply_symm_apply]
      have m : Monotone (f ∘ π) := by
        rw [hπ]
        exact fun i k h => neg_le_neg (mul_le_mul_of_nonneg_left
          ((toEuclideanLin Q).singularValues_antitone h) ha.le)
      have u := congrFun (Tuple.unique_monotone (σ := π) (τ := 1) m mf) ⟨n - 1 - j, by omega⟩
      rw [hπ] at u
      exact (neg_injective u).symm
    simp only [configuration, dilate, ite_eq_left hj]
    rw [e, ENNReal.ofReal_mul ha.le]
  · simp only [configuration, dilate, ite_eq_right hj]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']

/-- The count of a list of points at width `κ`. -/
def count (x : ℕ → ℝ≥0∞) (κ : ℝ) : ℝ := ∑' j, weight (x j / ENNReal.ofReal κ)

lemma measurable_count (κ : ℝ) : Measurable fun x => count x κ := by
  unfold count weight
  exact Measurable.tsum fun j => by fun_prop

lemma count_dilate {a : ℝ} (ha : 0 < a) (κ : ℝ) (x : ℕ → ℝ≥0∞) :
    count (dilate a x) κ = count x (κ / a) := by
  unfold count dilate
  congr 1; funext j; congr 1
  rw [ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, div_eq_mul_inv, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl (by simp)) (.inl (by simpa using ha)), inv_inv]
  ring

/-- Without loss at infinity the count of the points is the regularized count of the library. -/
lemma count_cloud {w : Cloud} (h : w.loss = 0) {κ : ℝ} (hκ : 0 < κ) :
    count (toConfiguration w).1 κ = w.trace κ := by
  rw [Cloud.trace, Cloud.integral_apply, h, zero_mul, zero_add, count]
  congr 1; funext j
  change weight (point (w.pt j) / ENNReal.ofReal κ) = w.pt j * (κ ^ 2 / (1 - w.pt j + κ ^ 2 * w.pt j))
  have h0 := w.pt_nonneg j
  have h1 := w.pt_le j
  generalize w.pt j = x at *
  rcases h0.eq_or_lt with rfl | l
  · simp [point_zero, weight, ENNReal.top_div]
  · have a : 0 ≤ x⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ l).2 h1)
    have e : unitWeight √(x⁻¹ - 1) = x := by rw [unitWeight, Real.sq_sqrt a]; simp
    have p : point x = ENNReal.ofReal √(x⁻¹ - 1) := by
      conv_lhs => rw [← e]
      exact point_comp (Real.sqrt_nonneg _)
    rw [p, ← ENNReal.ofReal_div_of_pos hκ, weight_ofReal (by positivity), unitWeight, div_pow, Real.sq_sqrt a]
    have : 0 < 1 - x + κ ^ 2 * x := by nlinarith [mul_pos (pow_pos hκ 2) l]
    have : 0 < κ ^ 2 + (x⁻¹ - 1) := by positivity
    field_simp
    ring

/-- The lists of points whose counts show the parameter `p`. -/
def shows (p : ℝ) : Set (ℕ → ℝ≥0∞) := {x | Tendsto (fun n : ℕ => normalized (count x) n) atTop (𝓝 (p / 3))}

lemma measurableSet_shows (p : ℝ) : MeasurableSet (shows p) :=
  Radius.measurableSet_lim (fun n => ((measurable_count n).sub_const _).div_const _) measurable_const

lemma Field.kind (K : Field) : ∃ ϑ, MicroLaw.Process.Kind K.noise ϑ := by
  cases K; exacts [⟨_, MicroLaw.Process.kind_real⟩, ⟨_, MicroLaw.Process.kind_complex⟩]

lemma edgeLaw_shows (K : Field) (p : ℝ) : ∀ᵐ x ∂(edgeLaw K p : Measure Configuration), x.1 ∈ shows p := by
  obtain ⟨ϑ, k⟩ := K.kind
  refine (ae_map_iff continuous_toConfiguration.measurable.aemeasurable
    (measurable_fst (measurableSet_shows p))).2 ?_
  filter_upwards [MicroLaw.Process.gaussLaw_loss k one_pos p, Radius.excess_ae k p] with w h0 h
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, excess, normalized, count_cloud h0 this]

/-- A dilated configuration shows the parameter `p` only if the factor is one and `p` is its own parameter. -/
lemma eq_of_shows {w : Cloud} (h0 : w.loss = 0) {p q a : ℝ} (ha : 0 < a)
    (h : Tendsto (excess w) atTop (𝓝 (q / 3))) (s : dilate a (toConfiguration w).1 ∈ shows p) : q = p := by
  have cnt : ∀ᶠ n : ℕ in atTop, count (dilate a (toConfiguration w).1) n = w.trace (n / a) :=
    (eventually_gt_atTop 0).mono fun n hn => by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [count_dilate ha, count_cloud h0 (by positivity)]
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have one : Tendsto (fun n : ℕ => w.trace (n / a) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 1) := by
    have t := (Tendsto.mul s ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp nat)).const_add 1
    rw [mul_zero, add_zero] at t
    refine t.congr' ?_
    filter_upwards [cnt, eventually_gt_atTop 0] with n c hn
    have k : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add k]; norm_num
    have pos := Real.rpow_pos_of_pos k (2 / 3)
    simp only [normalized, Function.comp_apply, Real.rpow_neg k.le, e, c]
    generalize (n : ℝ) ^ (2 / 3 : ℝ) = r at *
    field_simp
    ring
  have two : Tendsto (fun n : ℕ => w.trace (n / a) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 (1 / a ^ (4 / 3 : ℝ))) := by
    have t := ((Radius.trace_ratio h).comp (nat.atTop_div_const ha)).div_const (a ^ (4 / 3 : ℝ))
    refine t.congr fun n => ?_
    have := Real.rpow_pos_of_pos ha (4 / 3)
    simp only [Function.comp_apply, Real.div_rpow (Nat.cast_nonneg n) ha.le]
    field_simp
  have a1 : a = 1 := by
    have e := tendsto_nhds_unique one two
    have := Real.rpow_pos_of_pos ha (4 / 3)
    have r : a ^ (4 / 3 : ℝ) = 1 := by field_simp at e; exact e
    have := congrArg (· ^ (3 / 4 : ℝ)) r
    simp only [← Real.rpow_mul ha.le, Real.one_rpow] at this
    norm_num at this
    exact this
  subst a1
  have t : Tendsto (fun n : ℕ => normalized w.trace n) atTop (𝓝 (p / 3)) := by
    refine Tendsto.congr' ?_ s
    filter_upwards [cnt] with n c
    simp only [normalized, c, div_one]
  linarith [tendsto_nhds_unique (h.comp nat) t]

end Universality

/-- **Singular values at deterministic shifts.** Let `√n (|z_r|² - 1) → Δ_r`. The fluctuations of the
Perron eigenvalue and of the number of edges and the singular values of `c^(-1/4) n^(3/4) (A/√d - z_r)`, for
all `r`, converge jointly in law. The first two tend to the Gaussian pair `(P, H)`. Given the pair,
the configurations are independent, and the one for `z_r` has the Ginibre edge law with the
parameter `(P - Δ_r)/√c`, where `c = d/(d-1)`. -/
theorem singular_values_deterministic_shift (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : ((ℝ × ℝ) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F ((perronFluctuation d A, edgeFluctuation d A),
        fun r => configuration (edgeMatrix d (z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) ((g.1 - Δ r) / √((d : ℝ) / (d - 1))) :
          Measure Configuration)) ∂gaussianPair d)) := by
  classical
  obtain rfl := h𝓖.eq
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have t := limit_marks hd' hz hΔ (π := Prod.fst) continuous_fst F
  rw [integral_firstMarks hd' (measurable_edgeMean_pair d v Δ F)] at t
  refine Tendsto.congr (fun n => ?_) t
  refine integral_congr_ae (.of_forall fun A => congrArg F ?_)
  exact Prod.ext (Prod.ext rfl (edgeFluctuation_eq hd A)) rfl

/-- **Edge universality fails.** At a point `z` of the unit circle the singular values of
`c^(-1/4) n^(3/4) (A/√d - z)`, multiplied by any constant `a > 0`, do not converge in law to a Ginibre edge
law, real or complex, for any fixed parameter `p`. Here `F` depends on the points alone, without the total
weight. -/
theorem edge_universality_fails (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) {a : ℝ} (ha : 0 < a) {K : Field}
    {p : ℝ} {μ : ProbabilityMeasure Configuration} (h : IsEdgeLaw K p μ) :
    ¬ ∀ F : (ℕ → ℝ≥0∞) →ᵇ ℝ,
      Tendsto (fun n => ∫ A, F (configuration ((a : ℂ) • edgeMatrix d z (n := n) A)).1 ∂graphLaw d n) atTop
        (𝓝 (∫ x, F x.1 ∂(μ : Measure Configuration))) := by
  intro lim
  rw [h.eq] at lim
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  let v : Unit → ℂ := fun _ => z
  have t := (MicroLaw.Closing.random_edge_limit hd' v (fun _ => hz) fun r l h => (h (Subsingleton.elim r l)).elim).1
  let ν : Measure (Unit → MicroLaw.Process.Cloud) := MicroLaw.Closing.randomEdge d v
  let χ : (Unit → MicroLaw.Process.Cloud) → ℕ → ℝ≥0∞ := fun y => dilate a (toConfiguration (y ())).1
  have cχ : Continuous χ :=
    (continuous_dilate a).comp (continuous_fst.comp (continuous_toConfiguration.comp (continuous_apply ())))
  -- The two limits agree as laws of lists of points.
  have e : (edgeLaw K p : Measure Configuration).map Prod.fst = ν.map χ := by
    have : IsProbabilityMeasure ((edgeLaw K p : Measure Configuration).map Prod.fst) :=
      ((edgeLaw K p).map Prod.fst).2
    have : IsProbabilityMeasure (ν.map χ) := ((MicroLaw.Closing.randomEdge d v).map χ).2
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_map measurable_fst.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map cχ.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (lim F) ((integral_graph t (F.compContinuous ⟨χ, cχ⟩)).congr fun n => ?_)
    refine integral_congr_ae (.of_forall fun A => congrArg F ?_)
    change dilate a (toConfiguration _).1 = _
    rw [toConfiguration_edgeMatrix, configuration_smul ha]
  have s : ∀ᵐ y ∂ν, χ y ∈ shows p := by
    refine (ae_map_iff cχ.measurable.aemeasurable (measurableSet_shows p)).1 ?_
    rw [← e]
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_shows p)).2 (edgeLaw_shows K p)
  -- The parameter of the limit of the graph is Gaussian, so it differs from `p` almost surely.
  have q : ∀ᵐ y ∂ν, Radius.param (y ()) ≠ p := by
    have m : Measurable fun y : Unit → MicroLaw.Process.Cloud => Radius.param (y ()) :=
      Radius.measurable_param.comp (measurable_pi_apply ())
    have law := Radius.randomEdge_param hd' v ()
    have d0 : (0 : ℝ) < d := zero_lt_one.trans hd'
    have : NullSingletonClass (gaussianReal 0 (1 / (d : ℝ)).toNNReal) :=
      nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 (by positivity)).ne'
    refine (ae_map_iff m.aemeasurable (measurableSet_singleton p).compl).1 ?_
    rw [law]
    exact Measure.ae_ne _ p
  have loss : ∀ᵐ y ∂ν, (y ()).loss = 0 := by
    obtain ⟨ϑ, k⟩ := (fieldAt z).kind
    refine Radius.randomEdge_ae () (measurableSet_eq_fun MicroLaw.Process.Cloud.measurable_loss measurable_const)
      fun θ => ?_
    have := MicroLaw.Process.gaussLaw_loss k one_pos θ
    rwa [noise_fieldAt] at this
  obtain ⟨y, h1, h2, h3, h4⟩ := (s.and (q.and (loss.and (Radius.randomEdge_excess d v)))).exists
  exact h2 (eq_of_shows h3 ha (h4 ()) h1)

/-- **The walks of each length contribute one independent term.** Jointly with everything in
`singular_values_deterministic_shift`, the fluctuations of the growth rates of the numbers of walks converge.
The limit is described by independent centered Gaussian variables `X_0, X_1, …` with
`Var X_j = d^(-(j+1))`: the growth rate at step `k + 1` tends to `X_0 + … + X_k`, the Perron eigenvalue to the
full sum and the number of edges to `√d X_0`. The configurations depend on the whole sequence only
through the full sum. -/
theorem singular_values_walk_counts (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    {Δ : Γ → ℝ} (hΔ : ∀ r, Tendsto (fun n : ℕ => √n * (‖z r n‖ ^ 2 - 1)) atTop (𝓝 (Δ r)))
    (F : (((ℝ × ℝ) × (ℕ → ℝ)) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F (((perronFluctuation d A, edgeFluctuation d A), walkFluctuation d A),
        fun r => configuration (edgeMatrix d (z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ X, ∫ x, F (((∑' j, X j, √d * X 0), fun k => ∑ j ∈ Finset.range (k + 1), X j), x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) (((∑' j, X j) - Δ r) / √((d : ℝ) / (d - 1))) :
          Measure Configuration))
        ∂(Measure.infinitePi fun j : ℕ => gaussianReal 0 ((d⁻¹) ^ (j + 1))))) := by
  classical
  obtain rfl := h𝓖.eq
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have cπ : Continuous fun x : Limit.PathRound.Marks => (x.1, x.2.2) := by fun_prop
  have t := limit_marks hd' hz hΔ cπ F
  have mJ := measurable_edgeMean d v Δ cπ F
  obtain ⟨law, sum⟩ := path_sum hd'
  let R (X : ℕ → ℝ) : Limit.PathRound.Marks :=
    ((∑' j, X j, √d * X 0), X, fun k => ∑ j ∈ Finset.range (k + 1), X j)
  have mR : Measurable R := by
    have : Measurable fun X : ℕ → ℝ => ∑' j, X j := Measurable.tsum fun j => measurable_pi_apply j
    unfold R; fun_prop
  have e := (integral_map (μ := (Limit.PathRound.pathLaw hd' : Measure Perron.WalkVector))
    (Limit.PathRound.record_continuous d).measurable.aemeasurable mJ.aestronglyMeasurable).trans
    ((integral_congr_ae (sum.mono fun x hx => congrArg
      (fun y : Limit.PathRound.Marks => edgeMean d v Δ F (y.1, y.2.2) y.1.1)
      (show Limit.PathRound.record d x = R x.2 from Prod.ext (Prod.ext hx.symm rfl) rfl))).trans
    (integral_map measurable_snd.aemeasurable (mJ.comp mR).aestronglyMeasurable).symm)
  rw [law] at e
  refine Tendsto.congr (fun n => ?_) (t.trans_eq (congrArg 𝓝 e))
  exact integral_congr_ae (.of_forall fun A =>
    congrArg F (Prod.ext (Prod.ext (Prod.ext rfl (edgeFluctuation_eq hd A)) rfl) rfl))

/-- **Singular values at the effective radius.** For `|z_r| = 1` and the points `√(λ/d) z_r`, where
`λ` is the Perron eigenvalue of the same graph, the limits are independent Ginibre edge laws with parameter
zero, independent of the Gaussian pair. The fluctuation of the Perron eigenvalue is thus the whole random
shift in `singular_values_deterministic_shift`. -/
theorem singular_values_perron_radius (hd : 1 < d) (h𝓖 : IsEdgeFamily 𝓖) (hz : Shifts v z)
    (unit : ∀ r n, ‖z r n‖ = 1) (F : ((ℝ × ℝ) × (Γ → Configuration)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ A, F ((perronFluctuation d A, edgeFluctuation d A),
        fun r => configuration (edgeMatrix d (√(perronRoot A / d) * z r n) A)) ∂graphLaw d n) atTop
      (𝓝 (∫ g, ∫ x, F (g, x)
        ∂(Measure.pi fun r => (𝓖 (fieldAt (v r)) 0 : Measure Configuration)) ∂gaussianPair d)) := by
  classical
  obtain rfl := h𝓖.eq
  have h := (Limit.moving_exact_radius_first (d := d) (by exact_mod_cast hd) hz.unit hz.distinct (fun n r => z r n)
    (fun n r => unit r n) hz.tendsto hz.real).tendsto
  let χ : ((ℝ × ℝ) × (Γ → MicroLaw.Process.Cloud)) → (ℝ × ℝ) × (Γ → Configuration) :=
    fun x => (x.1, fun r => toConfiguration (x.2 r))
  have cχ : Continuous χ := continuous_fst.prodMk (continuous_configurations.comp continuous_snd)
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
    (F.compContinuous ⟨fun x => χ x.1, cχ.comp continuous_fst⟩)
  have mc : Measurable fun x : ((ℝ × ℝ) × (Γ → MicroLaw.Process.Cloud)) × (Γ → ℝ) => F (χ x.1) :=
    (F.continuous.comp (cχ.comp continuous_fst)).measurable
  have mf : Measurable fun x : (ℝ × ℝ) × (Γ → MicroLaw.Process.Cloud) => (x, fun r => (x.2 r).first) :=
    measurable_id.prodMk (measurable_firsts.comp measurable_snd)
  have e : ∫ x, F (χ x.1) ∂((Limit.pairEdge d v).map fun x => (x, fun r => (x.2 r).first)) =
      ∫ g, ∫ c, F (χ (g, c)) ∂(Measure.pi fun r =>
        (MicroLaw.Process.ginibreEdge (MicroLaw.Closing.symmetry (v r)) 0 : Measure MicroLaw.Process.Cloud))
        ∂MicroLaw.gaussPair (1 / ((d : ℝ) - 1)) (1 / √(d : ℝ)) :=
    (integral_map mf.aemeasurable mc.aestronglyMeasurable).trans
      (integral_prod (fun x => F (χ x)) (Integrable.of_bound
        (F.continuous.comp cχ).measurable.aestronglyMeasurable ‖F‖ (.of_forall fun x => F.norm_coe_le_norm _)))
  rw [gaussianPair_eq hd]
  simp only [integral_pi v]
  refine Tendsto.congr (fun n => ?_) (t.trans_eq (congrArg 𝓝 e))
  refine (integral_map Measurable.of_discrete.aemeasurable mc.aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun A => congrArg F ?_)
  exact Prod.ext (Prod.ext rfl (edgeFluctuation_eq hd A)) (funext fun r => toConfiguration_edgeMatrix d _ A)

end SparseEdge.SingularValueLimits
