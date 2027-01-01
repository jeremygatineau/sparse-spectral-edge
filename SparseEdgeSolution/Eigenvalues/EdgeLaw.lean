module

public import SparseEdgeSolution.Eigenvalues.Matrices
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

/-!
# The edge laws of eigenvalues and overlaps

The edge law `edge p` is the law of the ordered points of the limiting lists, moved by `p/2`. The windows of
complex Gaussian matrices converge to it (`isEdgeLaw_edge`).
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Limit Limit.WindowPencil MicroLaw Eigen Assembly
open scoped ComplexConjugate Matrix BoundedContinuousFunction NNReal ComplexOrder
set_option synthInstance.maxSize 1024

/-! ### The Gaussian coordinates of the library -/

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

lemma mat_rearrange (K : Field) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) :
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

/-- The angle of `-ū`. -/
def angle (u : ℂ) : ℝ := -(-conj u).arg

/-- The coordinates of the matrix `-ū G`. -/
def twist (u : ℂ) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) : Fin m × Fin m × Fin complexNoise.c → ℝ :=
  rearrange .complex fun p => ContinuousLinearMap.rotation (angle u) (g p)

lemma twist_preserving (u : ℂ) (m : ℕ) : MeasurePreserving (twist u (m := m)) (gaussians m) (EdgeCanonical.law m) := by
  have rot : MeasurePreserving (ContinuousLinearMap.rotation (angle u) : ℝ × ℝ → ℝ × ℝ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.continuous _).measurable, IsGaussian.map_rotation_eq_self (by simp) _⟩
  exact MeasurePreserving.comp ⟨measurable_rearrange .complex m, gaussians_rearrange .complex m⟩
    (measurePreserving_pi _ _ fun _ : Fin m × Fin m => rot)

lemma mat_twist {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (g : Fin m × Fin m → ℝ × ℝ) :
    ((((√m)⁻¹ : ℝ) : ℂ) • complexNoise.mat (-twist u g)) = conj u • ginibre .complex g := by
  have h : ‖-conj u‖ = 1 := by rw [norm_neg, Complex.norm_conj, hu]
  have re : (-conj u).re = Real.cos (-conj u).arg := by
    have := Complex.norm_mul_cos_arg (-conj u); rw [h, one_mul] at this; exact this.symm
  have im : (-conj u).im = Real.sin (-conj u).arg := by
    have := Complex.norm_mul_sin_arg (-conj u); rw [h, one_mul] at this; exact this.symm
  have e : complexNoise.mat (-twist u g) = conj u • Matrix.of fun i j => Field.complex.entry (g (i, j)) := by
    have n : complexNoise.mat (-twist u g) = -complexNoise.mat (twist u g) := by
      ext i j; simp [Noise.mat]
    rw [n, twist]
    refine (congrArg Neg.neg (mat_rearrange .complex _)).trans ?_
    ext i j
    have r : Field.complex.entry (ContinuousLinearMap.rotation (angle u) (g (i, j))) =
        -conj u * Field.complex.entry (g (i, j)) := by
      rw [ContinuousLinearMap.rotation_apply, ← Complex.re_add_im (-conj u), re, im]
      simp only [Field.entry, angle, Real.cos_neg, Real.sin_neg, smul_eq_mul]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
    simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.smul_apply, r, smul_eq_mul]; ring
  rw [e, ginibre, smul_comm]
  push_cast; rfl

/-- Two families of points with the same sums are equal. -/
lemma eq_of_statistic {X Y : Multiset ℂ} (h : ∀ f : ℂ → ℝ, statistic f X = statistic f Y) : X = Y := by
  classical
  refine Multiset.ext.2 fun z => ?_
  have e (X : Multiset ℂ) : statistic (fun x => if z = x then 1 else 0) X = X.count z := by
    induction X using Multiset.induction with
    | empty => simp [statistic]
    | cons x X ih =>
      simp only [statistic, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at ih ⊢
      rw [ih]; split_ifs <;> push_cast <;> ring
  have := h fun x => if z = x then 1 else 0
  rw [e, e] at this
  exact_mod_cast this

/-- **The window of a Gaussian matrix orders the lists of the library.** -/
theorem ginibre_orders {m : ℕ} (hm : 0 < m) {u ζ : ℂ} (hu : ‖u‖ = 1) (hζ : ζ = ‖ζ‖ * u) (R : ℕ → ℝ) (hR : ∀ j : ℕ, (j : ℝ) < R j)
    (g : Fin m × Fin m → ℝ × ℝ) : Orders (‖ζ‖, ((√m * (1 - ‖ζ‖) : ℝ) : ℂ)) (window (ginibre .complex g) √m √m ζ ζ)
      (EdgeLists.lists R m (twist u g)) := by
  let M := ginibre .complex g
  let A := EdgeCanonical.window m (twist u g)
  have t0 : (√m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hm : (0 : ℝ) < m)).ne'
  have uu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have u0 : conj u ≠ 0 := fun h => by simp [h] at uu
  let φ (x : ℂ) : ℂ := √m * (conj u * x - 1)
  have roots : A.roots = Finset.univ.val.map fun i => φ (nearest M ζ i) := by
    have a : A.roots = ginibrePoints complexNoise (-twist u g) := eq_of_statistic fun f => edge_zeros hm _ f
    have b := eigenvalues_affine u0 0 M
    rw [zero_smul, add_zero] at b
    rw [a, ginibrePoints, mat_twist hu, b, eigenvalues, (nearest_spec M ζ).1, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [φ]
  have mark (x y : ℂ) : A.mark (φ x) (φ y) = overlap M x y / (√m : ℝ) := by
    have h : A.mark (φ x) (φ y) = _ := edge_mark hm complexNoise (twist u g) (φ x) (φ y)
    have k (x : ℂ) : 1 + φ x / √m = conj u * x := by simp only [φ]; field_simp; ring
    rw [h, mat_twist hu, k, k, overlap_eq, overlap_smul M u0]
  have cz : conj ζ = ‖ζ‖ * conj u := by
    conv_lhs => rw [hζ]
    simp
  have uz : conj u * ζ = ‖ζ‖ := by
    conv_lhs => rw [hζ]
    linear_combination (‖ζ‖ : ℂ) * uu
  refine window_orders φ (Real.sqrt_nonneg m) (fun x => ?_) (fun x => ?_) fun r => ?_
  · simp only [φ, cz]; push_cast; linear_combination (-(√m : ℂ) * ‖ζ‖) * uz
  · have : φ x + ((√m * (1 - ‖ζ‖) : ℝ) : ℂ) = √m * (conj u * (x - ζ)) := by
      simp only [φ]; push_cast; linear_combination (√m : ℂ) * uz
    rw [this, norm_mul, norm_mul, Complex.norm_conj, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · obtain ⟨e, h1, h2, h3, h4⟩ := read_points roots (R r)
    exact ⟨e, h1, h2, fun p q => (h3 p q).trans (mark _ _), fun i hi => h4 i (hi.trans (hR r).le)⟩

/-! ### The limit law -/

/-- The disks for the lists. -/
def disks : Disks := exists_disks.choose
lemma disks_mono : Monotone disks.R := exists_disks.choose_spec

/-- **The edge law** with parameter `p`. -/
def edge (p : ℝ) : ProbabilityMeasure Window := (circularLaw disks).map (order (1, ((p / 2 : ℝ) : ℂ)))

/-- The properties of the ordered limiting window. -/
structure Proper (w : Window) : Prop where
  strict : StrictMono fun j => ‖w.1 j‖
  tends : Tendsto (fun j => ‖w.1 j‖) atTop atTop
  positive : ∀ j, 0 < w.2 j j

/-- **Almost surely the limiting lists have an ordered window.** -/
theorem order_ae {κ : ℝ × ℂ} (hκ : 0 < κ.1) : ∀ᵐ x ∂(circularLaw disks : Measure Lists),
    Strict κ (order κ x) x ∧ Proper (order κ x) := by
  filter_upwards [untied_ae disks κ.2, consistent_ae disks, infinite_ae disks, EdgeMarks.strict disks] with x u c i pos
  obtain ⟨w, y, o, st, sw, tw⟩ := exists_ordered disks.margin (fun i j h => c i j (disks_mono h)) u i hκ
  have e := o.order_eq u
  rw [e]
  refine ⟨⟨u, y, o, st⟩, sw, tw, fun j => ?_⟩
  obtain ⟨R, hR⟩ := exists_nat_ge ‖y j‖
  obtain ⟨e, be, pe⟩ := o.list R
  obtain ⟨p, hp, ep⟩ := be.surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < ⊤ ∧ ‖y j‖ ≤ R} from ⟨WithTop.coe_lt_top j, hR⟩)
  have := (pe p hp).2 p hp
  rw [ep] at this
  rw [← this]; exact pos R p

/-! ### Convergence -/

/-- Parameters which converge can be added to a sequence which converges in law. -/
lemma with_parameter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {E Θ : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    {X : ∀ n, Ω n → E} {Y : Ω' → E} (h : TendstoInDistribution X atTop Y P Q) {t : ℕ → Θ} {t₀ : Θ}
    (ht : Tendsto t atTop (𝓝 t₀)) :
    TendstoInDistribution (fun n ω => (X n ω, t n)) atTop (fun ω => (Y ω, t₀)) P Q := by
  have m (n) : AEMeasurable (fun ω => (X n ω, t n)) (P n) := (h.forall_aemeasurable n).prodMk aemeasurable_const
  have m₀ : AEMeasurable (fun ω => (Y ω, t₀)) Q := h.aemeasurable_limit.prodMk aemeasurable_const
  refine ⟨m, m₀, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F ⟨C, hC⟩ ⟨L, hL⟩
  let F' : E →ᵇ ℝ := ⟨⟨fun x => F (x, t₀), hL.continuous.comp (by fun_prop)⟩, C, fun x y => hC _ _⟩
  have a := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto) F'
  simp only [ProbabilityMeasure.coe_mk] at a ⊢
  rw [integral_map h.aemeasurable_limit F'.continuous.aestronglyMeasurable] at a
  rw [integral_map m₀ hL.continuous.aestronglyMeasurable]
  have d : Tendsto (fun n => ∫ ω, F (X n ω, t n) ∂P n - ∫ ω, F (X n ω, t₀) ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => L * dist (t n) t₀) (fun n => ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 ht).const_mul (L : ℝ))
    have b (s : Θ) : Integrable (fun ω => F (X n ω, s)) (P n) := by
      let G : (E × Θ) →ᵇ ℝ := ⟨⟨F, hL.continuous⟩, C, hC⟩
      exact Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable
        ((h.forall_aemeasurable n).prodMk aemeasurable_const)).aestronglyMeasurable ‖G‖ (.of_forall fun ω => G.norm_coe_le_norm _)
    rw [← integral_sub (b _) (b _)]
    refine (norm_integral_le_of_norm_le_const (C := L * dist (t n) t₀) (.of_forall fun ω => ?_)).trans (by simp)
    rw [← dist_eq_norm]
    refine (hL.dist_le_mul _ _).trans_eq ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have := d.add a
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [integral_map (h.forall_aemeasurable n) F'.continuous.aestronglyMeasurable,
    integral_map (m n) hL.continuous.aestronglyMeasurable]
  exact sub_add_cancel _ _

/-- The readings of the finite lists converge in law. -/
lemma readings_limit {I : Type} [Fintype I] (k : I → (Σ R : ℕ, {f : TestFn // Continuous f ∧ Spatial f R})) :
    TendstoInDistribution
      (fun m g i => Real.arctan (readPair (k i).2.1 0 (EdgeLists.lists disks.R m g (k i).1))) atTop
      (fun (x : Lists) i => Real.arctan (readPair (k i).2.1 0 (x (k i).1))) EdgeCanonical.law (circularLaw disks) := by
  let T (i : I) : EdgeCanonical.TestData := {
    R := disks.R (k i).1
    pos := disks.pos _
    clear := disks.clear _
    g := fun l y => Real.arctan (readPair (k i).2.1 0 (put l y))
    cont := fun l => Real.continuous_arctan.comp ((readPair_cont (k i).2.2.1 0).comp (put_embedding l).continuous)
    sym := fun l e u H => by
      let f := (k i).2.1
      change Real.arctan (∑ a, ∑ b, f (u (e a) + 0, u (e b) + 0, H (e a) (e b))) =
        Real.arctan (∑ a, ∑ b, f (u a + 0, u b + 0, H a b))
      congr 1
      refine Eq.trans (Finset.sum_congr rfl fun a _ => Equiv.sum_comp e fun b => f (u (e a) + 0, u b + 0, H (e a) b)) ?_
      exact Equiv.sum_comp e fun a => ∑ b, f (u a + 0, u b + 0, H a b)
    bound := Real.pi / 2
    bd := fun l y => abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩ }
  have h := EdgeCanonical.converge T
  have e : (circularLaw disks).map (EdgeLists.observe T fun i => (k i).1) = EdgeCanonical.limitLaw T :=
    EdgeLists.test_law disks.R disks.pos disks.clear T (fun i => (k i).1) fun _ => rfl
  have mo := (EdgeLists.continuous_observe T fun i => (k i).1).measurable
  refine ⟨h.forall_aemeasurable, mo.aemeasurable, ?_⟩
  refine h.tendsto.trans (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
  have := congrArg (fun μ : ProbabilityMeasure (I → ℝ) => (μ : Measure (I → ℝ))) e
  refine Measure.map_id.trans (this.symm.trans ?_)
  exact ProbabilityMeasure.toMeasure_map ..

/-- **The windows of complex Gaussian matrices converge to the edge law.** -/
theorem isEdgeLaw_edge (p : ℝ) : IsEdgeLaw p (edge p) := by
  intro ζ lim F
  -- the direction of the points
  let u (m : ℕ) : ℂ := if ζ m = 0 then 1 else ζ m / ‖ζ m‖
  have hu (m : ℕ) : ‖u m‖ = 1 := by
    by_cases h : ζ m = 0
    · simp [u, h]
    · simp only [u, h, ite_false, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 h)
  have hζ (m : ℕ) : ζ m = ‖ζ m‖ * u m := by
    by_cases h : ζ m = 0
    · simp [h]
    · simp only [u, h, ite_false]
      have : (‖ζ m‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      field_simp
  -- the parameters converge
  let κ (m : ℕ) : ℝ × ℂ := (‖ζ m‖, ((√m * (1 - ‖ζ m‖) : ℝ) : ℂ))
  have root : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have sq : Tendsto (fun m => ‖ζ m‖ ^ 2) atTop (𝓝 1) := by
    have := (lim.div_atTop root).add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [root.eventually_gt_atTop 0] with m hm
    field_simp; ring
  have one : Tendsto (fun m => ‖ζ m‖) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have shift : Tendsto (fun m : ℕ => √m * (1 - ‖ζ m‖)) atTop (𝓝 (p / 2)) := by
    have := lim.neg.div (one.const_add 1) (by norm_num)
    rw [neg_neg, show (1 : ℝ) + 1 = 2 by norm_num] at this
    refine this.congr fun m => ?_
    have : 1 + ‖ζ m‖ ≠ 0 := by positivity
    change -(√m * (‖ζ m‖ ^ 2 - 1)) / (1 + ‖ζ m‖) = √m * (1 - ‖ζ m‖)
    field_simp; ring
  have hκ : Tendsto κ atTop (𝓝 (1, ((p / 2 : ℝ) : ℂ))) :=
    one.prodMk_nhds ((Complex.continuous_ofReal.tendsto _).comp shift)
  -- sizes from one on
  let κ' (m : ℕ) := κ (m + 1)
  let x (m : ℕ) (g : Fin (m + 1) × Fin (m + 1) → ℝ × ℝ) (_ : Unit) : Lists :=
    EdgeLists.lists disks.R (m + 1) (twist (u (m + 1)) g)
  let w (m : ℕ) (g : Fin (m + 1) × Fin (m + 1) → ℝ × ℝ) (_ : Unit) : Window := order (κ' m) (x m g ())
  have mx (m : ℕ) : Measurable fun g => x m g () :=
    (EdgeLists.measurable_lists disks.R (m + 1)).comp (twist_preserving _ _).measurable
  have main := windows_limit (P := fun m => gaussians (m + 1)) (Q := (circularLaw disks : Measure Lists))
    (fun (_ : Unit) (κ : ℝ × ℂ) => κ) (r := fun m _ => κ' m) (x := x) (w := w) (r₀ := fun _ => (1, ((p / 2 : ℝ) : ℂ)))
    (x₀ := fun L _ => L) (w₀ := fun L _ => order (1, ((p / 2 : ℝ) : ℂ)) L)
    (fun _ => measurable_const) (fun m => measurable_pi_iff.2 fun _ => (measurable_order_fixed _).comp (mx m))
    measurable_const (measurable_pi_iff.2 fun _ => measurable_order_fixed _) ?_ ?_ ?_
  · -- return to the windows of the statement
    have t := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 main.tendsto)
      (F.compContinuous ⟨fun y : (ℝ × ℂ) × (Unit → Window) => y.2 (), by fun_prop⟩)
    simp only [ProbabilityMeasure.coe_mk] at t
    rw [integral_map main.aemeasurable_limit (BoundedContinuousFunction.continuous _).aestronglyMeasurable] at t
    have e : ∫ y, F y ∂(edge p : Measure Window) =
        ∫ L, F (order (1, ((p / 2 : ℝ) : ℂ)) L) ∂(circularLaw disks : Measure Lists) := by
      rw [edge, ProbabilityMeasure.toMeasure_map]
      exact integral_map (measurable_order_fixed _).aemeasurable F.continuous.aestronglyMeasurable
    rw [e]
    refine (tendsto_add_atTop_iff_nat 1).1 (t.congr fun m => ?_)
    rw [integral_map (main.forall_aemeasurable m) (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
    refine integral_congr_ae ?_
    have un : ∀ᵐ g ∂EdgeCanonical.law (m + 1), ∀ R, Untied (κ' m).2 (EdgeLists.lists disks.R (m + 1) g R) :=
      ae_all_iff.2 fun R => untied_finite m.succ_pos (disks.R R) _
    filter_upwards [(twist_preserving (u (m + 1)) (m + 1)).quasiMeasurePreserving.ae un] with g hg
    obtain ⟨N, y, o⟩ := ginibre_orders m.succ_pos (hu (m + 1)) (hζ (m + 1)) disks.R disks.margin g
    exact congrArg F (o.order_eq hg)
  · intro m
    have un : ∀ᵐ g ∂EdgeCanonical.law (m + 1), ∀ R, Untied (κ' m).2 (EdgeLists.lists disks.R (m + 1) g R) :=
      ae_all_iff.2 fun R => untied_finite m.succ_pos (disks.R R) _
    filter_upwards [(twist_preserving (u (m + 1)) (m + 1)).quasiMeasurePreserving.ae un] with g hg _
    obtain ⟨N, y, o⟩ := ginibre_orders m.succ_pos (hu (m + 1)) (hζ (m + 1)) disks.R disks.margin g
    exact ⟨N, y, by simp only [w]; rw [o.order_eq hg]; exact o⟩
  · filter_upwards [order_ae (κ := (1, ((p / 2 : ℝ) : ℂ))) one_pos] with L h _
    exact ⟨continuousAt_id, h.1⟩
  · intro I _ k
    have h := readings_limit fun i => (k i).2
    have h' : TendstoInDistribution (fun (m : ℕ) g i => Real.arctan (readPair (k i).2.2.1 0 (x m g () (k i).2.1))) atTop
        (fun (L : Lists) i => Real.arctan (readPair (k i).2.2.1 0 (L (k i).2.1))) (fun m => gaussians (m + 1))
        (circularLaw disks) := by
      refine ⟨fun m => ((h.forall_aemeasurable (m + 1)).comp_quasiMeasurePreserving
        (twist_preserving (u (m + 1)) (m + 1)).quasiMeasurePreserving), h.aemeasurable_limit, ?_⟩
      refine (h.tendsto.comp (tendsto_add_atTop_nat 1)).congr fun m => Subtype.ext ?_
      have mp := twist_preserving (u (m + 1)) (m + 1)
      have a := h.forall_aemeasurable (m + 1)
      rw [← mp.map_eq] at a
      change (EdgeCanonical.law (m + 1)).map _ = _
      rw [← mp.map_eq]
      exact AEMeasurable.map_map_of_aemeasurable a mp.measurable.aemeasurable
    exact (with_parameter h' (hκ.comp (tendsto_add_atTop_nat 1))).continuous_comp continuous_swap

/-- For every parameter there is a sequence of points. -/
lemma exists_shifts (p : ℝ) : ∃ ζ : ℕ → ℂ, Tendsto (fun m : ℕ => √m * (‖ζ m‖ ^ 2 - 1)) atTop (𝓝 (-p)) := by
  refine ⟨fun m => (√(1 - p / √m) : ℝ), ?_⟩
  have s : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.eventually_gt_atTop 0, s.eventually_ge_atTop p] with m h0 h1
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 ((div_le_one h0).2 h1))]
  field_simp; ring

lemma IsEdgeLaw.eq {p : ℝ} {μ : ProbabilityMeasure Window} (h : IsEdgeLaw p μ) : μ = edge p := by
  obtain ⟨ζ, lim⟩ := exists_shifts p
  refine Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure Window))
    (ν := (edge p : Measure Window)) fun F => ?_)
  exact tendsto_nhds_unique (h ζ lim F) (isEdgeLaw_edge p ζ lim F)

lemma edge_proper (p : ℝ) : ∀ᵐ x ∂(edge p : Measure Window), StrictMono (fun j => ‖x.1 j‖) ∧
    Tendsto (fun j => ‖x.1 j‖) atTop atTop ∧ ∀ j, 0 < (x.2 j j).re ∧ (x.2 j j).im = 0 := by
  rw [edge, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff (measurable_order_fixed _).aemeasurable ?_).2 ?_
  · have m (j : ℕ) : Measurable fun x : Window => ‖x.1 j‖ := by fun_prop
    simp only [StrictMono, Filter.tendsto_atTop, eventually_atTop, ofPred_and, ofPred_forall]
    refine .inter (.iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_lt (m i) (m j)) (.inter ?_ ?_)
    · have e : (⋂ b : ℝ, {x : Window | ∃ a, ∀ j ≥ a, b ≤ ‖x.1 j‖}) = ⋂ b : ℕ, ⋃ a : ℕ, ⋂ j ≥ a, {x : Window | (b : ℝ) ≤ ‖x.1 j‖} := by
        ext x
        simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun h b => h b, fun h b => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge b
        exact (h n).imp fun a ha j hj => hn.trans (ha j hj)
      rw [e]
      exact .iInter fun b => .iUnion fun a => .iInter fun j => .iInter fun _ => measurableSet_le measurable_const (m j)
    · exact .iInter fun j => .inter (measurableSet_lt measurable_const (by fun_prop))
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  · filter_upwards [order_ae (κ := (1, ((p / 2 : ℝ) : ℂ))) one_pos] with L h
    exact ⟨h.2.strict, h.2.tends, fun j => ⟨(Complex.pos_iff.1 (h.2.positive j)).1, (Complex.pos_iff.1 (h.2.positive j)).2.symm⟩⟩

end SparseEdge.EigenvalueLimits
