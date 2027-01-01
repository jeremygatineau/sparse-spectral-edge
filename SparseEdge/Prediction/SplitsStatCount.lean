module

public import SparseEdge.Prediction.SplitsInterface
public import SparseEdge.Prediction.MixedCanonical
public import SparseEdge.Prediction.WindowsGaussian

@[expose] public section


/-! # Singular value counts at moving shifts

Let R_κ(w) be the count of the Ginibre pencil of size m at the point w and the width κ. If w_m → w and κ_m → κ > 0, then
R_{κ_m}(w_m) - R_κ(w) → 0 in probability (`count_move`). For the points this follows from the comparison of the pairs
(R_κ(w_m), R_κ(w)) and (R_κ(w), R_κ(w)) in `mixed_canonical_close`, and for the widths from |R_a - R_b| ≤ |a²-b²|/b² R_b.

A count of the model of the graph is exactly a count of the Ginibre pencil at a moving point and width (`model_count`). -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open MicroLaw Eigen Limit Assembly Bulk.JointEdge

variable {N : Noise}

/-- The count of the Ginibre pencil of size m at the point w and the width κ. -/
def pointCount (N : Noise) (κ : ℝ) (m : ℕ) (w : ℂ) (g : space N m) : ℝ :=
  Resolvent.reg κ (pencil (edgeMatrix N m g) (edgeSlope m) w)

variable (kind : N = complexNoise ∨ N = realNoise)
include kind

lemma points_input {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : SplitInput (fun n => distLaw N (m n))
    (fun n (_ : Unit) g => edgeMatrix N (m n) g) (fun n _ => edgeSlope (m n)) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ => 1)
    fun n => (1/√(m n:ℝ) : ℝ) :=
  canonical_family (P := fun n => distLaw N (m n)) (N := fun _ : Unit => N) (fun _ => kind) hm (G := fun _ _ g => g)
    fun _ _ => .id _

lemma measurable_pointCount (κ : ℝ) (m : ℕ) (w : ℂ) : Measurable (pointCount N κ m w) :=
  (measurable_pi_apply ((), ())).comp ((points_input kind tendsto_id).measurable_counts (fun _ : Unit => w) (fun _ => κ) m)

lemma pointCount_tight {κ : ℝ} (hκ : 0 < κ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (w : ℂ) :
    BoundedInLaw (fun n => distLaw N (m n)) fun n => pointCount N κ (m n) w :=
  (points_input kind hm).tight_count () w hκ

omit kind in
private lemma below_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (mf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {s : Set Ω} (hs : MeasurableSet s) :
    ((∀ x ∈ s, f x = 0) → μ.real s ≤ 1-∫ x, f x ∂μ) ∧ ((∀ x ∉ s, f x = 1) → 1-∫ x, f x ∂μ ≤ μ.real s) := by
  have i : Integrable f μ := .of_bound mf.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have e : 1-∫ x, f x ∂μ = ∫ x, (1-f x) ∂μ := by rw [integral_sub (integrable_const _) i]; simp
  have is : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator hs
  rw [e, ← integral_indicator_one hs]
  refine ⟨fun h => integral_mono is ((integrable_const _).sub i) fun x => ?_,
    fun h => integral_mono ((integrable_const _).sub i) is fun x => ?_⟩ <;> by_cases hx : x ∈ s
  · simp [hx, h x hx]
  · simp [hx, h1 x]
  · simp [hx, h0 x]
  · simp [hx, h x hx]

/-- The count is stable in the point. -/
private lemma count_shift {κ : ℝ} (hκ : 0 < κ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {w : ℕ → ℂ} {w₀ : ℂ}
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun x : Σ n, space N (m n) => pointCount N κ (m x.1) (w x.1) x.2-pointCount N κ (m x.1) w₀ x.2)
      (inProbability (fun n => distLaw N (m n)) atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_inProbability.2 (Metric.tendsto_nhds.2 fun δ hδ => ?_)
  obtain ⟨K, tight⟩ := pointCount_tight kind hκ hm w₀ (δ/2) (half_pos hδ)
  -- the test ψ(y) θ(x-y) of the pair (x, y)
  let ψ : ContDiffBump (0:ℝ) := ⟨|K|+1, |K|+2, by positivity, by linarith⟩
  let θ : ContDiffBump (0:ℝ) := ⟨ε/2, ε, by positivity, by linarith⟩
  let F (x : Unit × Bool → ℝ) : ℝ := ψ (x ((), false))*θ (x ((), true)-x ((), false))
  have sF : ContDiff ℝ ∞ F := (ψ.contDiff.comp (by fun_prop)).mul (θ.contDiff.comp (by fun_prop))
  have cF : HasCompactSupport F := by
    refine .of_support_subset_isCompact (isCompact_closedBall (0 : Unit × Bool → ℝ) (|K|+2+ε)) fun x hx => ?_
    have a : |x ((), false)| < |K|+2 := by
      have : x ((), false) ∈ Function.support ψ := left_ne_zero_of_mul hx
      rw [ψ.support_eq] at this; simpa [ψ] using this
    have b : |x ((), true)-x ((), false)| < ε := by
      have : x ((), true)-x ((), false) ∈ Function.support θ := right_ne_zero_of_mul hx
      rw [θ.support_eq] at this; simpa [θ] using this
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    rintro ⟨⟨⟩, _ | _⟩
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]
      have := abs_add_le (x ((), true)-x ((), false)) (x ((), false))
      rw [sub_add_cancel] at this; linarith
  obtain ⟨C, δ', M, C0, d0, main⟩ :=
    mixed_canonical_close kind (fun _ : Bool => hκ) sF cF (add_nonneg (norm_nonneg w₀) zero_le_one)
  have near : Tendsto (fun n => C*(‖w n-w₀‖+(m n:ℝ)^(-δ'))) atTop (𝓝 0) := by
    have a : Tendsto (fun n => ‖w n-w₀‖) atTop (𝓝 0) := by simpa using (hw.sub_const w₀).norm
    simpa using! (a.add ((tendsto_rpow_neg_atTop d0).comp (tendsto_natCast_atTop_atTop.comp hm))).const_mul C
  filter_upwards [tight, near.eventually_lt_const (half_pos hδ), hm.eventually_ge_atTop M,
    hw.norm.eventually_le_const (lt_add_one ‖w₀‖)] with n tn cn hM bn
  let R (w : ℂ) := pointCount N κ (m n) w
  have mR (w) : Measurable (R w) := measurable_pointCount kind κ (m n) w
  let T (u : ℂ) (g : space N (m n)) : ℝ := ψ (R w₀ g)*θ (R u g-R w₀ g)
  have mT (u) : Measurable (T u) := (ψ.continuous.measurable.comp (mR w₀)).mul
    (θ.continuous.measurable.comp ((mR u).sub (mR w₀)))
  let one (_ _ : Unit) : ℝ := 1
  have row (i j) : rowCorr one i j = 1 := by simp [rowCorr, one]
  have mean (u : ℂ) : canonicalMixed N (fun _ => κ) F (m n) one (fun b => if b then u else w₀) =
      ∫ g, T u g ∂distLaw N (m n) := by
    have c := mixed_copy (N := N) (m := m n) (.inr (row () ()))
    rw [← c.map_eq, integral_map c.measurable.aemeasurable (mT u).aestronglyMeasurable]
    rfl
  have cmp := main Unit Unit (m n) (m n) one one ‖w n-w₀‖ (fun b => if b then w n else w₀) (fun b => if b then w₀ else w₀)
    hM le_rfl (fun _ => row _ _) (fun _ => row _ _) (norm_nonneg _) (by rintro (_ | _) <;> simp [bn]) (by simp)
    (fun _ _ => by rw [row]; simp; positivity) (fun _ _ => by rw [row]; simp; positivity) (by simp)
    (by rintro (_ | _) <;> simp)
  rw [mean, mean] at cmp
  have T0 (u g) : 0 ≤ T u g := mul_nonneg ψ.nonneg θ.nonneg
  have T1 (u g) : T u g ≤ 1 := (mul_le_mul ψ.le_one θ.le_one θ.nonneg zero_le_one).trans_eq (one_mul 1)
  have bad := (below_mean (μ := distLaw N (m n)) (mT (w n)) (T0 _) (T1 _) (s := {g | ε ≤ |R (w n) g-R w₀ g|})
    (measurableSet_le measurable_const (by fun_prop))).1 fun g hg => by
      have : θ (R (w n) g-R w₀ g) = 0 := θ.zero_of_le_dist (by simpa [θ] using hg)
      simp [T, this]
  have good := (below_mean (μ := distLaw N (m n)) (mT w₀) (T0 _) (T1 _) (s := {g | K < |R w₀ g|})
    (measurableSet_lt measurable_const (by fun_prop))).2 fun g hg => by
      have a : ψ (R w₀ g) = 1 := ψ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact (not_lt.1 hg).trans ((le_abs_self K).trans (by simp [ψ])))
      simp only [T, sub_self, a, one_mul]
      exact θ.one_of_mem_closedBall (mem_closedBall_self (by simp [θ]; positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  simp only [Real.dist_eq, sub_zero, not_lt]
  exact bad.trans_lt (by linarith [(abs_le.1 cmp).1, good, tn])

/-- **Counts at moving points and widths** converge in probability. -/
theorem count_move {κ : ℕ → ℝ} {κ₀ : ℝ} (hκ : ∀ᶠ n in atTop, 0 < κ n) (h₀ : 0 < κ₀) (lκ : Tendsto κ atTop (𝓝 κ₀)) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun x : Σ n, space N (m n) => pointCount N (κ x.1) (m x.1) (w x.1) x.2-pointCount N κ₀ (m x.1) w₀ x.2)
      (inProbability (fun n => distLaw N (m n)) atTop) (𝓝 0) := by
  have shift := count_shift kind h₀ hm hw
  have width : Tendsto (fun x : Σ n, space N (m n) => pointCount N (κ x.1) (m x.1) (w x.1) x.2-
      pointCount N κ₀ (m x.1) (w x.1) x.2) (inProbability (fun n => distLaw N (m n)) atTop) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => eventually_inProbability.2 (Metric.tendsto_nhds.2 fun δ hδ => ?_)
    obtain ⟨K, tight⟩ := pointCount_tight kind h₀ hm w₀ (δ/2) (half_pos hδ)
    have r : Tendsto (fun n => |κ n^2-κ₀^2|/κ₀^2*(|K|+1)) atTop (𝓝 0) := by
      have z := (((lκ.pow 2).sub_const (κ₀^2)).abs.div_const (κ₀^2)).mul_const (|K|+1)
      rw [sub_self, abs_zero, zero_div, zero_mul] at z
      exact z
    filter_upwards [tight, r.eventually_lt_const hε, hκ,
      (eventually_inProbability.1 (Metric.tendsto_nhds.1 shift 1 one_pos)).eventually_lt_const (half_pos hδ)] with n a b k c
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine (measureReal_mono fun g hg => ?_).trans_lt ((measureReal_union_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt a c).trans_eq (add_halves δ)))
    by_contra no
    obtain ⟨x, y⟩ := not_or.1 no
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero, not_le] at x y hg
    have z : pointCount N κ₀ (m n) (w n) g ≤ |K|+1 := by
      linarith [(abs_lt.1 y).2, le_abs_self (pointCount N κ₀ (m n) w₀ g), le_abs_self K]
    exact hg.not_gt ((reg_diff _ k h₀).trans_lt ((mul_le_mul_of_nonneg_left z (by positivity)).trans_lt b))
  simpa using! width.add shift

omit kind in
/-- **A count of the model is a count of the Ginibre pencil**, at the point (v̄w/√c - a(p))/θ and the width κ√√m/√T. -/
lemma model_count (N : Noise) {T c p : ℝ} {m : ℕ} (hT : 0 < T) (hc : 0 < c) (hp : 0 < T+p) (hm : 0 < m) {v : ℂ}
    (hv : ‖v‖ = 1) (w : ℂ) {κ : ℝ} (hκ : 0 < κ) (g : space N m) :
    Resolvent.reg κ (pencil (Ginibre.base N T p g) (Ginibre.slope v T m) w) =
      pointCount N (κ/(√T/√√m)) m ((conj v*w/(√c:ℂ)-(drift T c p:ℂ))/(dilation T c m:ℂ)) g := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have t0 := Real.sqrt_pos.2 hT
  have s0 := Real.sqrt_pos.2 m0
  have a : (√T:ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have b : (√c:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have b' : (√m:ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have e : (√√m:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 s0).ne'
  have sp : 0 < √T/√√m := div_pos t0 (Real.sqrt_pos.2 s0)
  have slope (v : ℂ) {T : ℝ} (hT : 0 < T) : Ginibre.slope v T m = -(conj v*(√m/√T : ℝ)) := by
    simp only [Ginibre.slope, Ginibre.rate, Ginibre.scalar, add_zero, Real.sqrt_div m0.le]
    rw [mul_div_cancel_left₀ _ hT.ne']
  have zz : conj v*v = 1 := by rw [mul_comm, Complex.mul_conj', hv]; norm_num
  have tt : (√T:ℂ)^2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  have mm : (√√m:ℂ)^2 = √m := by exact_mod_cast Real.sq_sqrt s0.le
  have key : pencil (Ginibre.base N T p g) (Ginibre.slope v T m) w = ((√T/√√m : ℝ):ℂ) •
      pencil (edgeMatrix N m g) (edgeSlope m) ((conj v*w/(√c:ℂ)-(drift T c p:ℂ))/(dilation T c m:ℂ)) := by
    have h := model_center N hT hc hp hm hv g
    rw [pencil, sub_eq_iff_eq_add] at h
    rw [pencil, h, pencil, smul_sub, smul_smul, add_sub_assoc, ← sub_smul, sub_eq_add_neg _ (_ • _), ← neg_smul]
    congr 2
    rw [slope v hT, edgeSlope, slope 1 s0, target, dilation, map_one]
    push_cast
    rw [← tt, ← mm]
    field_simp
    linear_combination (-(√c:ℂ)*(drift T c p:ℂ))*zz
  have h := (Resolvent.scale_res (η := κ/(√T/√√m)) (div_pos hκ sp) (Q := pencil (edgeMatrix N m g) (edgeSlope m)
    ((conj v*w/(√c:ℂ)-(drift T c p:ℂ))/(dilation T c m:ℂ))) sp).2
  rw [mul_div_cancel₀ _ sp.ne'] at h
  rw [key, h]; rfl

end SparseEdge.Prediction
