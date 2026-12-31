module

public import SparseEdge.Tools.InProbability
public import SparseEdge.Eigen.Sample
public import Mathlib.Probability.CramerWold
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section


/-! # Convergence in law with varying test functions

Let Y_n converge in law to a law ν, and let φ_n and ψ_n be uniformly bounded functions such that φ_n - ψ_n → 0 uniformly on
bounded sets and the ψ_n are asymptotically equicontinuous on bounded sets. Then E φ_n(Y_n) - ∫ ψ_n dν → 0 (`law_merge`).
On a compact set the ψ_n are close to combinations Σ_j ψ_n(y_j) h_j of finitely many fixed continuous functions h_j
(`exists_hats`).

`law_of_lines` is the theorem of Cramér and Wold for two of the coordinates: a pair of numbers converges in law, jointly
with further variables, if all their linear combinations do. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric
noncomputable section
namespace SparseEdge.Assembly

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Finitely many continuous functions h_j ≥ 0 with sum at most one, equal to one on the ball of radius R, where h_j
vanishes outside of a small ball at y_j. -/
lemma exists_hats (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (t : Finset E) (h : E → E → ℝ), (∀ y ∈ t, y ∈ closedBall (0:E) R) ∧
    (∀ y, Continuous (h y)) ∧ (∀ y x, 0 ≤ h y x) ∧ (∀ x, ∑ y ∈ t, h y x ≤ 1) ∧
    (∀ x ∈ closedBall (0:E) R, ∑ y ∈ t, h y x = 1) ∧ ∀ y x, δ < dist y x → h y x = 0 := by
  obtain ⟨t, ht, ft, cov⟩ := (isCompact_closedBall (0:E) R).finite_cover_balls (half_pos hδ)
  let t := ft.toFinset
  let w (y x : E) : ℝ := max (δ-dist y x) 0
  have w0 (y x) : 0 ≤ w y x := le_max_right _ _
  have cw (y) : Continuous (w y) := by fun_prop
  let D (x : E) : ℝ := max (∑ y ∈ t, w y x) (δ/2)
  have D0 (x) : 0 < D x := lt_max_of_lt_right (half_pos hδ)
  refine ⟨t, fun y x => w y x/D x, fun y hy => ht (ft.mem_toFinset.1 hy), fun y => ?_, fun y x => ?_, fun x => ?_,
    fun x hx => ?_, fun y x h => ?_⟩
  · exact (cw y).div ((continuous_finsetSum _ fun y _ => cw y).max continuous_const) fun x => (D0 x).ne'
  · exact div_nonneg (w0 y x) (D0 x).le
  · rw [← Finset.sum_div]; exact (div_le_one (D0 x)).2 (le_max_left _ _)
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (cov hx)
    have a : δ/2 ≤ ∑ y ∈ t, w y x := by
      refine le_trans (le_max_of_le_left ?_) (Finset.single_le_sum (fun y _ => w0 y x) (ft.mem_toFinset.2 hy))
      rw [mem_ball, dist_comm] at hxy; linarith
    rw [← Finset.sum_div]
    simp only [D, max_eq_left a]
    exact div_self (by linarith)
  · simp only [w, max_eq_right (by linarith : δ-dist y x ≤ 0), zero_div]

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ν : Measure E} [IsProbabilityMeasure ν] {Y : ∀ n, Ω n → E} {φ ψ : ℕ → E → ℝ} {B : ℝ}

/-- **Convergence in law with varying test functions.** -/
theorem law_merge (hY : TendstoInDistribution Y atTop id P ν) (mφ : ∀ n, Measurable fun x => φ n (Y n x))
    (mψ : ∀ n, Measurable (ψ n)) (mY : ∀ n, Measurable (Y n)) (hφ : ∀ n y, |φ n y| ≤ B) (hψ : ∀ n y, |ψ n y| ≤ B)
    (near : ∀ R, ∀ η > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0:E) R, |φ n y-ψ n y| ≤ η)
    (equi : ∀ R, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0:E) R, ∀ y' ∈ closedBall (0:E) R, dist y y' ≤ δ →
      |ψ n y-ψ n y'| ≤ η) :
    Tendsto (fun n => ∫ x, φ n (Y n x) ∂P n-∫ y, ψ n y ∂ν) atTop (𝓝 0) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hφ 0 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε/8
  have η0 : 0 < η := by positivity
  set q := ε/(16*(B+1))
  have q0 : 0 < q := by positivity
  have qB : 2*B*q ≤ η := by
    have : 2*(B+1)*q = η := by simp only [q, η]; field_simp; norm_num
    nlinarith
  obtain ⟨K, hK, tY⟩ := tight_of_law hY q0
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨K', hK', tν⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := ν))) (.ofReal q) (by simpa)
  obtain ⟨R₂, hR₂⟩ := hK'.isBounded.subset_closedBall 0
  set R := max R₁ R₂
  obtain ⟨δ, δ0, hδ⟩ := equi R η η0
  obtain ⟨t, h, ht, ch, h0, h1, h2, h3⟩ := exists_hats (E := E) R δ0
  let g (n : ℕ) (y : E) : ℝ := ∑ x ∈ t, ψ n x*h x y
  have mg (n) : Measurable (g n) := Finset.measurable_fun_sum _ fun x _ => (ch x).measurable.const_mul _
  have hg (n y) : |g n y| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x ∈ t, B*h x y := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (h0 x y)]; exact mul_le_mul_of_nonneg_right (hψ n x) (h0 x y)
      _ = B*∑ x ∈ t, h x y := by rw [Finset.mul_sum]
      _ ≤ B := mul_le_of_le_one_right B0 (h1 y)
  have hle (x y) (hx : x ∈ t) : |h x y| ≤ 1 := by
    rw [abs_of_nonneg (h0 x y)]; exact (Finset.single_le_sum (fun x _ => h0 x y) hx).trans (h1 y)
  -- the combinations have the same limits
  have lim : Tendsto (fun n => ∫ x, g n (Y n x) ∂P n-∫ y, g n y ∂ν) atTop (𝓝 0) := by
    have one (x) (hx : x ∈ t) : Tendsto (fun n => ψ n x*(∫ a, h x (Y n a) ∂P n-∫ y, h x y ∂ν)) atTop (𝓝 0) := by
      have l := law_param (Θ := Unit) (h := fun y : Unit × E => h x y.2) (o := fun _ => ()) (B := 1) hY
        isCompact_univ (by simp) ((ch x).comp continuous_snd) fun y => hle x y.2 hx
      exact bdd_le_mul_tendsto_zero' B (.of_forall fun n => hψ n x) l
    have s := tendsto_finsetSum t one
    rw [Finset.sum_const_zero] at s
    refine s.congr fun n => ?_
    have i1 (x) (hx : x ∈ t) : Integrable (fun a => ψ n x*h x (Y n a)) (P n) :=
      (Integrable.of_bound ((ch x).measurable.comp (mY n)).aestronglyMeasurable 1 (.of_forall fun a => hle x _ hx)).const_mul _
    have i2 (x) (hx : x ∈ t) : Integrable (fun a => ψ n x*h x a) ν :=
      (Integrable.of_bound (ch x).measurable.aestronglyMeasurable 1 (.of_forall fun a => hle x _ hx)).const_mul _
    simp only [g]
    rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_const_mul, mul_sub]
  filter_upwards [near R η η0, hδ, Metric.tendsto_nhds.1 lim η η0] with n n1 n2 n3
  have close (y) (hy : y ∈ closedBall (0:E) R) : |ψ n y-g n y| ≤ η := by
    have e : ψ n y-g n y = ∑ x ∈ t, (ψ n y-ψ n x)*h x y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h2 y hy, mul_one, g]
    rw [e]
    calc _ ≤ ∑ x ∈ t, η*h x y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => by
          rw [abs_mul, abs_of_nonneg (h0 x y)]
          rcases le_or_gt (dist x y) δ with c | c
          · exact mul_le_mul_of_nonneg_right (n2 y hy x (ht x hx) (by rwa [dist_comm])) (h0 x y)
          · rw [h3 x y c, mul_zero, mul_zero])
      _ = η := by rw [← Finset.mul_sum, h2 y hy, mul_one]
  have a := Eigen.mean_close (P := P n) (mφ n) ((mg n).comp (mY n)) (by positivity : 0 ≤ 2*η) (fun x => hφ n _)
    (fun x => hg n _) (s := {x | Y n x ∉ K}) fun x hx => by
      have hx : Y n x ∈ closedBall (0:E) R := closedBall_subset_closedBall (le_max_left _ _) (hR₁ (not_not.1 hx))
      have := abs_sub_le (φ n (Y n x)) (ψ n (Y n x)) (g n (Y n x))
      change |φ n (Y n x)-g n (Y n x)| ≤ _
      linarith [n1 _ hx, close _ hx]
  have b := Eigen.mean_close (P := ν) (mψ n) (mg n) η0.le (hψ n) (hg n) (s := K'ᶜ) fun y hy =>
    close y (closedBall_subset_closedBall (le_max_right _ _) (hR₂ (not_not.1 hy)))
  have p1 := mul_le_mul_of_nonneg_left (tY n) (by positivity : 0 ≤ 2*B)
  have p2 := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal q0.le (tν ν rfl)) (by positivity : 0 ≤ 2*B)
  change 2*B*ν.real K'ᶜ ≤ _ at p2
  rw [Real.dist_eq, sub_zero] at n3 ⊢
  have a := a.trans (add_le_add_right (p1.trans qB) _)
  have b := b.trans (add_le_add_right (p2.trans qB) _)
  have e8 : ε = 8*η := by simp only [η]; ring
  rw [abs_le] at a b
  rw [abs_lt] at n3 ⊢
  simp only [Function.comp_apply] at a
  constructor <;> linarith [a.1, a.2, b.1, b.2, n3.1, n3.2]

/-- A limit in law that depends on the image g of a variable only may be written with the law of this image. -/
lemma limit_of_map {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → E} {Z : T → E} {g : S → T} (hg : Measurable g) (e : μ.map g = ν) (mZ : Measurable Z)
    (h : TendstoInDistribution X atTop (Z ∘ g) P μ) : TendstoInDistribution X atTop Z P ν := by
  refine ⟨h.forall_aemeasurable, mZ.aemeasurable, ?_⟩
  refine Eq.subst (motive := fun x => Tendsto _ atTop (𝓝 x)) (Subtype.ext ?_) h.tendsto
  change μ.map (Z ∘ g) = ν.map Z
  rw [← e, Measure.map_map mZ hg]

/-- **A pair of numbers converges in law**, jointly with a vector Y_n, if all its linear combinations do. -/
theorem law_of_lines {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {k : ℕ}
    {X : ∀ n, Ω n → (ℝ × ℝ) × (Fin k → ℝ)} {X' : Ω' → (ℝ × ℝ) × (Fin k → ℝ)} (mX : ∀ n, Measurable (X n))
    (mX' : Measurable X') (h : ∀ s t : ℝ, TendstoInDistribution
      (fun n ω => (s*(X n ω).1.1+t*(X n ω).1.2, (X n ω).2)) atTop
      (fun ω => (s*(X' ω).1.1+t*(X' ω).1.2, (X' ω).2)) P P') : TendstoInDistribution X atTop X' P P' := by
  let e (x : (ℝ × ℝ) × (Fin k → ℝ)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin k) := WithLp.toLp 2 (Sum.elim ![x.1.1, x.1.2] x.2)
  have me : Measurable e := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => by
    rcases i with i | i
    · fin_cases i <;> simp <;> fun_prop
    · simp only [Sum.elim_inr]; fun_prop)
  have inner (x) (ξ : EuclideanSpace ℝ (Fin 2 ⊕ Fin k)) : inner ℝ (e x) ξ =
      (ξ (.inl 0)*x.1.1+ξ (.inl 1)*x.1.2)+∑ i, ξ (.inr i)*x.2 i := by
    simp [e, PiLp.inner_apply]
  have key : TendstoInDistribution (fun n ω => e (X n ω)) atTop (fun ω => e (X' ω)) P P' := by
    have aX (n) : AEMeasurable (fun ω => e (X n ω)) (P n) := (me.comp (mX n)).aemeasurable
    have aX' : AEMeasurable (fun ω => e (X' ω)) P' := (me.comp mX').aemeasurable
    refine .of_tendsto_charFun aX aX' fun ξ => ?_
    have l := ((h (ξ (.inl 0)) (ξ (.inl 1))).continuous_comp (g := fun y : ℝ × (Fin k → ℝ) => y.1+∑ i, ξ (.inr i)*y.2 i)
      (by fun_prop)).tendsto_charFun 1
    simp only [charFun_map_eq_charFun_map_inner_one aX', fun n => charFun_map_eq_charFun_map_inner_one (aX n), inner]
    exact l
  exact key.continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin k) => ((z (.inl 0), z (.inl 1)), fun i => z (.inr i))) (by fun_prop)

end SparseEdge.Assembly
