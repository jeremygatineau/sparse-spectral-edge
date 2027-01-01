module

public import SparseEdge.Giant.JointPerron
public import SparseEdge.Limit.Main

@[expose] public section


/-! # Eigenvalue windows of the giant component

On any fixed disk the point multisets agree with high probability simultaneously
in all directions and at both centers. This transfers the joint limit for tests at
both kinds of center (`Limit.moving_centers_limit`) without any boundary regularity assumption on the limiting point processes. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Perron Assembly Eigen Own Limit MicroLaw MicroLaw.Closing

variable {n : ℕ} {d : ℝ}

/-- The normalized block eigenvalues in full graph coordinates. The random
center, when selected, uses the Perron root of the original graph. -/
def giantCenterPoints (d : ℝ) (z : ℂ) (own : Bool) (A : Sample n) : Multiset ℂ :=
  (eigenvalues (Assembly.normalized d (part A (giant A)))).map fun x =>
    (√(n/(d/(d-1))) : ℝ)*conj z*(x-((if own then √(perronRoot A/d) else 1 : ℝ) : ℂ)*z)

private lemma normalized_eigenvalues (hd : 1 < d) (A : Sample n) :
    eigenvalues (Assembly.normalized d A) =
      (cx (adjacency A)).charpoly.roots.map fun y : ℂ => y / (√d : ℝ) := by
  have pos : 0 < √d := Real.sqrt_pos.mpr (by linarith)
  have h : ((√d : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast pos.ne')
  have e : Assembly.normalized d A = ((√d : ℝ) : ℂ)⁻¹ • cx (adjacency A) + (0:ℂ) • 1 := by
    ext i j : 1
    by_cases hij : A i j <;> simp [Assembly.normalized, cx, adjacency, hij]
  rw [e, eigenvalues_affine h]
  simp only [eigenvalues, add_zero, div_eq_mul_inv, mul_comm]

private lemma filter_image {S T : Multiset ℂ}
    (same : S.filter (fun y => 1 < ‖y‖) = T.filter (fun y => 1 < ‖y‖))
    {R : ℝ} (g : ℂ → ℂ) (far : ∀ y, ‖y‖ ≤ 1 → R < ‖g y‖) :
    (S.map g).filter (fun y => ‖y‖ ≤ R) = (T.map g).filter (fun y => ‖y‖ ≤ R) := by
  have eq (U : Multiset ℂ) :
      ((U.filter (fun y => 1 < ‖y‖)).map g).filter (fun y => ‖y‖ ≤ R) =
        (U.map g).filter (fun y => ‖y‖ ≤ R) := by
    rw [Multiset.filter_map, Multiset.filter_map, Multiset.filter_filter]
    refine congrArg (Multiset.map g) (Multiset.filter_congr fun y _ => ?_)
    exact and_iff_left_of_imp fun h => lt_of_not_ge fun hy => (far y hy).not_ge h
  rw [← eq S, ← eq T, same]

/-- On a fixed disk, both point multisets agree with multiplicity, for both
centers and all unit directions at once, with probability tending to one. -/
theorem giant_windows (hd : 1 < d) (R : ℝ) : ∀ᶠ x in sparse d, ∀ z : ℂ, ‖z‖ = 1 → ∀ b : Bool,
    (giantCenterPoints d z b x.2).filter (fun y => ‖y‖ ≤ R) =
      (centerPoints d z b x.2).filter (fun y => ‖y‖ ≤ R) := by
  have d0 : 0 < d := by linarith
  have sd : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; simpa
  let δ := min 1 (√(√d/d)) - 1/√d
  have hδ : 0 < δ := by
    refine sub_pos.mpr (lt_min ((div_lt_one (by linarith : 0 < √d)).mpr sd) ?_)
    rw [Real.sqrt_div (Real.sqrt_nonneg _), div_lt_div_iff_of_pos_right (by linarith : 0 < √d)]
    rw [Real.lt_sqrt zero_le_one]; simpa
  have c : 0 < d/(d-1) := div_pos d0 (by linarith)
  have grow : Tendsto (fun n : ℕ => √(n/(d/(d-1)))*δ) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const c)).atTop_mul_const hδ
  filter_upwards [perron_above_sqrt hd, tendsto_index.eventually (grow.eventually_gt_atTop R)]
    with ⟨n,A⟩ big size z hz b
  let a := if b then √(perronRoot A/d) else (1:ℝ)
  have ha : min 1 (√(√d/d)) ≤ a := by
    unfold a
    split
    · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right big.le d0.le))
    · exact min_le_left _ _
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  let g (y : ℂ) := (√(n/(d/(d-1))) : ℝ)*conj z*(y/(√d : ℝ)-(a:ℂ)*z)
  have far (y : ℂ) (hy : ‖y‖ ≤ 1) : R < ‖g y‖ := by
    unfold g
    rw [norm_mul, norm_mul, Complex.norm_conj, hz, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine lt_of_lt_of_le size (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg a0, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sub_le_sub ha (div_le_div_of_nonneg_right hy (Real.sqrt_nonneg _))
  have e : centerPoints d z b A = (eigenvalues (Assembly.normalized d A)).map fun x =>
      (√(n/(d/(d-1))) : ℝ)*conj z*(x-(a:ℂ)*z) := by
    cases b <;> simp [centerPoints, ownPoints, graphPoints, a]
  change (giantCenterPoints d z b A).filter _ = (centerPoints d z b A).filter _
  rw [e, giantCenterPoints, normalized_eigenvalues hd, normalized_eigenvalues hd,
    Multiset.map_map, Multiset.map_map]
  exact filter_image (giant_spectrum A).symm g far

private lemma statistic_on_disk {f : ℂ → ℝ} {R : ℝ} (hf : ∀ y ∈ tsupport f, ‖y‖ ≤ R)
    (X : Multiset ℂ) : statistic f (X.filter fun y => ‖y‖ ≤ R) = statistic f X := by
  induction X using Multiset.induction with
  | empty => simp
  | cons x X ih =>
    by_cases hx : ‖x‖ ≤ R
    · simp [statistic] at ih
      simp [statistic, hx, ih]
    · have zero := image_eq_zero_of_notMem_tsupport (f := f) (x := x) (fun h => hx (hf x h))
      simp [statistic] at ih
      simp [statistic, hx, ih, zero]

private lemma law_of_agreement {d : ℝ≥0} {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : ∀ n, Sample n → E} {Z : Ω → E} (h : TendstoInDistribution X atTop Z (graphLaw d) ν)
    (eq : ∀ᶠ x in sparse d, Y x.1 x.2 = X x.1 x.2) :
    TendstoInDistribution Y atTop Z (graphLaw d) ν := by
  have t := eventually_inProbability.1 eq
  simp only [Real.toNNReal_coe] at t
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ => Measurable.of_discrete.aemeasurable) h.aemeasurable_limit).2 fun F => ?_
  have l := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h F
  have diff : Tendsto (fun n => (∫ A, F (Y n A) ∂graphLaw d n) - ∫ A, F (X n A) ∂graphLaw d n)
      atTop (𝓝 0) := by
    have small := t.const_mul (2*‖F‖)
    rw [mul_zero] at small
    refine squeeze_zero_norm (fun n => ?_) small
    rw [Real.norm_eq_abs]
    refine (Eigen.mean_close (P := graphLaw d n) (B := ‖F‖) (δ := 0)
      (X := fun A => F (Y n A)) (Y := fun A => F (X n A)) .of_discrete .of_discrete le_rfl
      (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
      (s := {A | ¬ Y n A = X n A}) (fun A hA => ?_)).trans_eq (zero_add _)
    simp [show Y n A = X n A from not_not.mp hA]
  simpa using diff.add l

/-- A single list of tests may mix centers and
repeat directions. Both full graph statistics and the common limiting
configuration for each direction are retained. -/
theorem giant_moving_centers_limit {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0}
    (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i)) (center : Fin k → Bool) :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A),
        fun i => statistic (f i) (giantCenterPoints d (z n (r i)) (center i) A))) atTop
      (fun x : (ℝ × ℝ) × (Γ → Configuration) =>
        (x.1, fun i => ∫ y, f i (y+(if center i then 0 else x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (edgeProduct v)) := by
  refine law_of_agreement (moving_centers_limit hd hv distinct z hz lim real r f tf center) ?_
  have all : IsCompact (⋃ i, tsupport (f i)) := isCompact_iUnion fun i => (tf i).compact
  obtain ⟨R,hR⟩ := all.isBounded.exists_norm_le
  filter_upwards [giant_windows hd R] with ⟨n,A⟩ eq
  refine Prod.ext rfl (funext fun i => ?_)
  have hi (y) (hy : y ∈ tsupport (f i)) := hR y (Set.mem_iUnion.2 ⟨i,hy⟩)
  exact (statistic_on_disk hi _).symm.trans ((congrArg (statistic (f i)) (eq _ (hz n (r i)) (center i))).trans
    (statistic_on_disk hi _))

end SparseEdge.Giant
