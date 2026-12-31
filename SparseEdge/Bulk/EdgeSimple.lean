module

public import SparseEdge.Bulk.EdgeSimpleLimit

@[expose] public section


/-! # Simplicity of the circular Ginibre edge process -/

open MeasureTheory Filter Topology Metric Finset
open scoped ENNReal
noncomputable section
namespace SparseEdge.Bulk
open Eigen Assembly Limit MicroLaw
namespace EdgeSimple

def axis (R n : ℕ) := Icc (-(↑(R*n) : ℤ)) (↑(R*n) : ℤ)

def center (n : ℕ) (p : ℤ × ℤ) : ℂ := ⟨p.1 / (n:ℝ), p.2 / (n:ℝ)⟩

lemma cover {R n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ p ∈ (axis R n) ×ˢ (axis R n), dist z (center n p) ≤ 2/(n:ℝ) := by
  have h : (0:ℝ) < n := by positivity
  have coord (u : ℝ) (hu : |u| ≤ R) :
      ∃ i ∈ axis R n, |u - i/(n:ℝ)| ≤ 1/(n:ℝ) := by
    refine ⟨⌊u*n⌋,mem_Icc.mpr ⟨Int.le_floor.mpr ?_,?_⟩,?_⟩
    · push_cast; nlinarith [(abs_le.mp hu).1]
    · have e : u*n ≤ ((↑(R*n) : ℤ):ℝ) := by push_cast; nlinarith [(abs_le.mp hu).2]
      exact (Int.floor_mono e).trans_eq (Int.floor_intCast _)
    · rw [← mul_le_mul_iff_left₀ h,← abs_of_pos h,abs_of_pos h,div_mul_cancel₀ _ h.ne']
      rw [← abs_of_pos h,← abs_mul,sub_mul,abs_of_pos h,div_mul_cancel₀ _ h.ne',
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (u*n)]
  obtain ⟨i,hi,di⟩ := coord z.re ((Complex.abs_re_le_norm _).trans hz)
  obtain ⟨j,hj,dj⟩ := coord z.im ((Complex.abs_im_le_norm _).trans hz)
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add di dj).trans_eq (by ring))

lemma detects {x : Configuration} {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : 1 < points x {z}) (ha : dist z a ≤ r) :
    1 < ∫ w, cut a hr w ∂points x := by
  let f := cut a hr
  have ms : MeasurableSet ({z} : Set ℂ) := measurableSet_singleton _
  have fin : points x {z} ≠ ∞ := (isCompact_singleton.measure_lt_top).ne
  have t := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top fin).mpr hz
  rw [ENNReal.toReal_one,← measureReal_def,← integral_indicator_one ms] at t
  refine t.trans_le (integral_mono ((integrable_indicator_iff ms).mpr (integrableOn_const fin))
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) ?_)
  intro w
  by_cases hw : w = z
  · subst w; rw [Set.indicator_of_mem (Set.mem_singleton z),Pi.one_apply]
    exact (f.one_of_mem_closedBall ha).ge
  rw [Set.indicator_of_notMem (show w ∉ ({z} : Set ℂ) from hw)]
  exact f.nonneg

def bad (R : ℕ) := {x : Configuration | ∃ z : ℂ, ‖z‖ ≤ R ∧ 1 < points x {z}}

lemma estimate (R n : ℕ) (hn : 0 < n) :
    law (bad R) ≤ ENNReal.ofReal (((2*(R:ℝ)+1)^2 * 8^4) / (n:ℝ)^2) := by
  have hr : 0 < 2/(n:ℝ) := by positivity
  let S := axis R n ×ˢ axis R n
  let E (p : ℤ × ℤ) := {x : Configuration | 1 < ∫ w, cut (center n p) hr w ∂points x}
  have sub : bad R ⊆ ⋃ p ∈ S, E p := by
    rintro x ⟨z,hz,h⟩
    obtain ⟨p,hp,hd⟩ := cover hn hz
    exact Set.mem_iUnion₂.mpr ⟨p,hp,detects hr h hd⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((sum_le_sum fun p _ => limit (center n p) hr).trans ?_))
  have card : (axis R n).card = 2*(R*n)+1 := by unfold axis; rw [Int.card_Icc]; omega
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [S,card_product,card]
  push_cast
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by positivity
  calc
    _ ≤ ((2*(R:ℝ)+1)*n)^2 * (4*(2/(n:ℝ)))^4 := by
      rw [← sq]
      gcongr
      linarith
    _ = _ := by field_simp; ring

lemma null (R : ℕ) : law (bad R) = 0 := by
  have t := (tendsto_const_nhds (x := (2*(R:ℝ)+1)^2 * 8^4)).div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have e := ENNReal.tendsto_ofReal t
  rw [ENNReal.ofReal_zero] at e
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto e ((eventually_gt_atTop 0).mono (estimate R)))

end EdgeSimple

theorem edgeLaw_simple : ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration),
    ∀ z : ℂ, points x {z} ≤ 1 := by
  have h : ∀ᵐ x ∂EdgeSimple.law, ∀ R, x ∉ EdgeSimple.bad R :=
    ae_all_iff.mpr fun R => by rw [ae_iff]; simpa using EdgeSimple.null R
  filter_upwards [h] with x hx z
  obtain ⟨R,hR⟩ := exists_nat_gt ‖z‖
  exact le_of_not_gt fun hz => hx R ⟨z,hR.le,hz⟩

end SparseEdge.Bulk
