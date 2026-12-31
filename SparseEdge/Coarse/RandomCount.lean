module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import SparseEdge.Tools.HalfLineKernels

@[expose] public section


/-! # From transforms to the closed count, in probability

Let `x n ω j ≥ 0` be a random array and give the point `x n ω j` the weight `w n/(1+x²)`. In the compact
variable `y = 1/(1+x²)` the number of points with `x ≤ 1` is the integral of
`countWindow y = y⁻¹ 1{y ≥ 1/2}`. This function has one jump, at `y = 1/2`. If the limit measure has no mass
there, then two continuous ramps enclose the count up to a small error in the mean, and by `test_dense` the
ramps can be replaced by linear combinations of the test functions (`enclosure`). Hence the count converges
in probability as soon as the mass and the transforms at the scales `scale k` do (`count_in_probability`).
The limits of the transforms and the value of the integral are established elsewhere. -/
open Filter Topology MeasureTheory
noncomputable section
namespace SparseEdge.SingularValues

/-! ### The window between two linear combinations of the tests -/

/-- The indicator of `x ≤ 1` in the variable `y = 1/(1+x²)`, divided by the weight `y`. -/
def countWindow (y : Interval) : ℝ := if 1/2 ≤ y.val then y.val⁻¹ else 0

/-- The weight and the window give the indicator. Equality at `x = 1` is included. -/
lemma window_identity (x : ℝ) (hx : 0 ≤ x) :
    1 / (1 + x^2) * (if 1/2 ≤ (compactify x).val then (compactify x).val⁻¹ else 0) =
    if x ≤ 1 then (1 : ℝ) else 0 := by
  have he : 1/2 ≤ (compactify x).val ↔ x ≤ 1 := by
    change (1 : ℝ)/2 ≤ 1 / (1 + x^2) ↔ _
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  simp only [he]
  split
  · exact mul_inv_cancel₀ (by positivity)
  · exact mul_zero _

/-- A continuous ramp of slope `k` at the threshold. The reciprocal is clipped, so the ramps are bounded. -/
private def ramp (b : ℝ) (k : ℕ) : C(Interval, ℝ) :=
  ⟨fun y => (max (1/2) y.val)⁻¹ * min 1 (max 0 ((y.val - 1/2) * k + b)),
    by fun_prop (disch := exact fun y => (lt_max_of_lt_left one_half_pos).ne')⟩

private lemma sandwich (k : ℕ) (y : Interval) : ramp 0 k y ≤ countWindow y ∧ countWindow y ≤ ramp 1 k y := by
  simp only [ramp, ContinuousMap.coe_mk, countWindow]
  split_ifs with h
  · have hp : 0 ≤ (y.val-1/2)*k := mul_nonneg (sub_nonneg.mpr h) (by positivity)
    rw [max_eq_right h, min_eq_left (le_max_of_le_right (le_add_of_nonneg_left hp) : (1:ℝ) ≤ max 0 _), mul_one]
    exact ⟨mul_le_of_le_one_right (inv_nonneg.2 y.2.1) (min_le_left _ _), le_rfl⟩
  · have hn : (y.val-1/2)*k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (by positivity)
    rw [add_zero, max_eq_left hn, min_eq_right zero_le_one, mul_zero]
    exact ⟨le_rfl, by positivity⟩

private lemma ramp_limit (μ : Measure Interval) [IsFiniteMeasure μ] (hμ : μ {y | y.val = 1/2} = 0) (b : ℝ) :
    Tendsto (fun k => ∫ y, ramp b k y ∂μ) atTop (𝓝 (∫ y, countWindow y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun k => (ramp b k).continuous.aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ fun y => ?_) ?_
  · have hp : 1/2 ≤ max (1/2) y.val := le_max_left _ _
    have : (max (1/2) y.val)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    rw [Real.norm_of_nonneg (by simp only [ramp, ContinuousMap.coe_mk]; positivity)]
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans this
  · filter_upwards [ae_iff.mpr (by simpa using hμ : μ {y | ¬y.val ≠ 1/2} = 0)] with y hy
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr h)).eventually_le_atBot (-b)]
        with k hk
      simp only [countWindow, ramp, ContinuousMap.coe_mk, ite_eq_right h.not_ge,
        max_eq_left (by linarith : (y.val-1/2)*k+b ≤ 0), min_eq_right zero_le_one, mul_zero]
    · filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)).eventually_ge_atTop (1-b)] with k hk
      simp only [countWindow, ramp, ContinuousMap.coe_mk, ite_eq_left h.le, max_eq_right h.le,
        min_eq_left (le_max_of_le_right (by linarith) : 1 ≤ max 0 ((y.val-1/2)*k+b)), mul_one]

/-- The linear combinations of the test functions and the constant function. -/
private def tests : Submodule ℝ C(Interval, ℝ) := Submodule.span ℝ (insert 1 (Set.range test))

/-- The window lies between two linear combinations of the tests with almost the same integral. -/
private lemma enclosure {μ : Measure Interval} [IsFiniteMeasure μ] (hμ : μ {y | y.val = 1/2} = 0)
    {G : C(Interval, ℝ) →L[ℝ] ℝ} (hG : ∀ f, G f = ∫ y, f y ∂μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ tests, ∃ h ∈ tests, (∀ y, g y ≤ countWindow y ∧ countWindow y ≤ h y) ∧
      ∫ y, countWindow y ∂μ-ε < G g ∧ G h < ∫ y, countWindow y ∂μ+ε := by
  obtain ⟨k, hk⟩ := ((ramp_limit μ hμ 0).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
  obtain ⟨l, hl⟩ := ((ramp_limit μ hμ 1).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))).exists
  have m : 0 ≤ G 1 := (hG 1).symm ▸ integral_nonneg fun _ => zero_le_one
  have above (f : C(Interval, ℝ)) : ∃ p ∈ tests, (∀ y, f y ≤ p y) ∧ G p < G f+ε/2 := by
    let δ := ε/(4*(G 1+1))
    obtain ⟨p, hp, d⟩ := test_dense.exists_dist_lt f (show 0 < δ by positivity)
    have close (y) := abs_lt.1 ((ContinuousMap.dist_apply_le_dist y).trans_lt d)
    refine ⟨p+δ • 1, tests.add_mem (Submodule.span_mono (Set.subset_insert _ _) hp)
      (tests.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))), fun y => ?_, ?_⟩
    · simpa using (sub_lt_iff_lt_add'.1 (close y).2).le
    · have le : G p ≤ G (f+δ • 1) := by
        rw [hG, hG]
        refine integral_mono (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((f+δ • 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => ?_
        have := (close y).1
        simp
        linarith
      have small : δ*G 1+δ*G 1 < ε/2 := by
        rw [show δ*G 1+δ*G 1 = ε/2*(G 1/(G 1+1)) by simp only [δ]; field_simp; ring]
        exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by positivity)).2 (lt_add_one _))
      rw [map_add, map_smul, smul_eq_mul] at le ⊢
      linarith
  obtain ⟨g, hg, gb, gi⟩ := above (-ramp 0 k)
  obtain ⟨h, hh, hb, hi⟩ := above (ramp 1 l)
  rw [map_neg, hG (ramp 0 k)] at gi
  rw [hG (ramp 1 l)] at hi
  refine ⟨-g, tests.neg_mem hg, h, hh, fun y =>
    ⟨(neg_le.1 (gb y)).trans (sandwich k y).1, (sandwich l y).2.trans (hb y)⟩,
    by rw [map_neg]; linarith, by linarith⟩

/-! ### Convergence in probability -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A quantity that is close to its limit whenever two others are converges with them. -/
private lemma in_measure {Z : ℕ → Ω → ℝ} {c : ℝ} (h : ∀ ε > 0, ∃ X Y : ℕ → Ω → ℝ, ∃ a b δ : ℝ, 0 < δ ∧
    TendstoInMeasure P X atTop (fun _ => a) ∧ TendstoInMeasure P Y atTop (fun _ => b) ∧
      ∀ n ω, |X n ω-a| < δ → |Y n ω-b| < δ → |Z n ω-c| < ε) : TendstoInMeasure P Z atTop fun _ => c := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  obtain ⟨X, Y, a, b, δ, hδ, hX, hY, close⟩ := h ε hε
  have lim := (tendstoInMeasure_iff_dist.1 hX δ hδ).add (tendstoInMeasure_iff_dist.1 hY δ hδ)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun n =>
    (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
  exact (close n ω hn.1 hn.2).not_ge hω

/-- The count of the points `x ≤ 1` converges in probability if the mass and the transforms do. -/
theorem count_in_probability [IsFiniteMeasure P]
    (x : (n : ℕ) → Ω → Fin n → ℝ) (hx : ∀ n ω j, 0 ≤ x n ω j)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (μ : Measure Interval) [IsFiniteMeasure μ] (hμ : μ {y | y.val = 1/2} = 0)
    (G : C(Interval, ℝ) →L[ℝ] ℝ) (hG : ∀ f, G f = ∫ y, f y ∂μ)
    (mass : TendstoInMeasure P (fun n ω => w n * ∑ j, 1 / (1 + x n ω j ^ 2))
      atTop (fun _ => G 1))
    (ht : ∀ k, TendstoInMeasure P
      (fun n ω => w n * ∑ j, scale k / (x n ω j ^ 2 + scale k ^ 2))
      atTop (fun _ => scale k * G (test k))) :
    TendstoInMeasure P (fun n ω => w n * ∑ j, if x n ω j ≤ 1 then (1 : ℝ) else 0)
      atTop (fun _ => ∫ y, countWindow y ∂μ) := by
  let L (f : Interval → ℝ) (n : ℕ) (ω : Ω) := w n*∑ j, 1/(1+x n ω j^2)*f (compactify (x n ω j))
  have lim : ∀ f ∈ tests, TendstoInMeasure P (L f) atTop fun _ => G f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨k, rfl⟩
      · simpa [L] using mass
      · have s : 0 < scale k := by unfold scale; positivity
        refine in_measure fun ε hε => ⟨_, _, _, _, scale k*ε, by positivity, ht k, ht k, fun n ω h _ => ?_⟩
        simp only [← test_formula, ← Finset.mul_sum] at h
        rw [mul_left_comm, ← mul_sub, abs_mul, abs_of_pos s] at h
        exact lt_of_mul_lt_mul_left h s.le
    | zero => simpa [L] using tendstoInMeasure_iff_dist.2 fun ε hε => by simp [hε.not_ge]
    | add f g _ _ hf hg =>
      refine in_measure fun ε hε => ⟨_, _, _, _, ε/2, half_pos hε, hf, hg, fun n ω h h' => ?_⟩
      rw [show L ⇑(f+g) n ω-G (f+g) = (L f n ω-G f)+(L g n ω-G g) by
        simp [L, mul_add, Finset.sum_add_distrib]; ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    | smul a f _ hf =>
      refine in_measure fun ε hε => ⟨_, _, _, _, ε/(|a|+1), by positivity, hf, hf, fun n ω h _ => ?_⟩
      rw [show L ⇑(a • f) n ω-G (a • f) = a*(L f n ω-G f) by simp [L, mul_sub, Finset.mul_sum, mul_left_comm], abs_mul]
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith [abs_nonneg (L f n ω-G f)]
  refine in_measure fun ε hε => ?_
  obtain ⟨g, hg, h, hh, encl, lo, hi⟩ := enclosure hμ hG (half_pos hε)
  refine ⟨_, _, _, _, ε/2, half_pos hε, lim g hg, lim h hh, fun n ω a b => ?_⟩
  have mono {f g : Interval → ℝ} (h : ∀ y, f y ≤ g y) : L f n ω ≤ L g n ω :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (by positivity)) (hw n)
  have e : w n*∑ j, (if x n ω j ≤ 1 then (1:ℝ) else 0) = L countWindow n ω :=
    congrArg (w n*·) (Finset.sum_congr rfl fun j _ => (window_identity _ (hx n ω j)).symm)
  rw [e, abs_lt]
  constructor <;> linarith [mono fun y => (encl y).1, mono fun y => (encl y).2, (abs_lt.1 a).1, (abs_lt.1 b).2]

end SparseEdge.SingularValues
