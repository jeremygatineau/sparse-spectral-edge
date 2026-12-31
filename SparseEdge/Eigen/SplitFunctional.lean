module

public import SparseEdge.Eigen.SplitFamily
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The truncated functional

For a test function f supported in the disk D of radius ρ, a direction z and 0 < ε < κ, k ≥ 1 let

  Ψ = ∫_D [Re(∂̄f(w)/(πz)) min(Y_w², k) - Δf(w)/(2π) ∫_ε^κ min(R_w(s), κ√k) ds/s] dw   (`truncated`).

It is an integral over the box D × (ε,κ] of a bounded continuous function of the two counts R_w(κ) and R_w(s) (`cell`).
The
distance to the sum of f over the zeros is estimated in `SplitClose`. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {N : Type*} [Fintype N] [DecidableEq N] {f : ℂ → ℝ} {κ ε k ρ S δ : ℝ} {l z : ℂ}

/-- The measure on the box D × (ε,κ]. -/
def box (ρ ε κ : ℝ) : Measure (ℂ × ℝ) := (volume.restrict (closedBall 0 ρ)).prod (volume.restrict (Ioc ε κ))

instance (ρ ε κ : ℝ) : IsFiniteMeasure (box ρ ε κ) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) ρ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc ε κ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  unfold box; infer_instance

/-- The integrand of the truncated functional at the point p = (w,s), with the counts x = R_w(κ) and y = R_w(s). -/
def cell (f : ℂ → ℝ) (z : ℂ) (κ ε k : ℝ) (p : ℂ × ℝ) (x y : ℝ) : ℝ :=
  (dbar f p.1/(π*z)).re*min ((x/κ)^2) k/(κ-ε)-(Δ f) p.1/(2*π)*(min y (κ*√k)/p.2)

/-- The truncated functional of the counts. -/
def truncated (f : ℂ → ℝ) (z : ℂ) (ρ κ ε k : ℝ) (Q : Matrix N N ℂ) (l : ℂ) : ℝ :=
  ∫ p, cell f z κ ε k p (reg κ (pencil Q l p.1)) (reg p.2 (pencil Q l p.1)) ∂box ρ ε κ

/-! ### Measurability -/

lemma reg_width_continuousOn (A : Matrix N N ℂ) {ε κ : ℝ} (hε : 0 < ε) (hκ : ε ≤ κ) :
    ContinuousOn (fun s => reg s A) (uIcc ε κ) := by
  rw [uIcc_of_le hκ]
  exact ContinuousOn.comp (g := fun p : ℝ × Matrix N N ℂ => reg p.1 p.2) (f := fun s : ℝ => (s, A))
    reg_continuousOn (by fun_prop) fun s hs => ⟨hε.trans_le hs.1, mem_univ _⟩

lemma width_continuousOn (A : Matrix N N ℂ) {ε κ : ℝ} (hε : 0 < ε) (hκ : ε ≤ κ) (K : ℝ) :
    ContinuousOn (fun s => min (reg s A) K/s) (uIcc ε κ) :=
  ((reg_width_continuousOn A hε hκ).inf continuousOn_const).div continuousOn_id fun s hs => by
    rw [uIcc_of_le hκ] at hs; exact (hε.trans_le hs.1).ne'

lemma measurable_reg : Measurable fun p : ℝ × Matrix N N ℂ => reg p.1 p.2 := by
  have g : Continuous fun p : ℝ × Matrix N N ℂ => shift (herm p.2) p.1 := by
    unfold shift herm
    refine (Continuous.matrix_fromBlocks continuous_const continuous_snd continuous_snd.matrix_conjTranspose
      continuous_const).sub ?_
    fun_prop
  have e (p : ℝ × Matrix N N ℂ) : (res p.1 p.2).trace =
      (shift (herm p.2) p.1).det⁻¹*(shift (herm p.2) p.1).adjugate.trace := by
    rw [res, G, Matrix.inv_def, Ring.inverse_eq_inv', trace_smul, smul_eq_mul]
  have m : Measurable fun p : ℝ × Matrix N N ℂ => (res p.1 p.2).trace := by
    rw [funext e]
    exact g.matrix_det.measurable.inv.mul g.matrix_adjugate.matrix_trace.measurable
  exact (measurable_fst.div_const 2).mul (Complex.measurable_im.comp m)

lemma Test.measurable_cell (tf : Test f) (z : ℂ) (κ ε k : ℝ) :
    Measurable fun p : (ℂ × ℝ) × ℝ × ℝ => cell f z κ ε k p.1 p.2.1 p.2.2 := by
  have a := tf.dbar_continuous.measurable
  have b := tf.laplacian_continuous.measurable
  unfold cell; fun_prop

/-- The integrand is bounded on the box. -/
lemma cell_bound (hS : ∀ x, ‖dbar f x‖ ≤ S ∧ |(Δ f) x| ≤ S) (hε : 0 < ε) (hκ : ε < κ) (hk : 0 ≤ k) {p : ℂ × ℝ}
    (hp : ε ≤ p.2) {x y : ℝ} (hy : 0 ≤ y) :
    |cell f z κ ε k p x y| ≤ S*‖z⁻¹‖*k/(κ-ε)+S*(κ*√k/ε) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have κ0 := hε.trans hκ
  have d0 : 0 < κ-ε := sub_pos.2 hκ
  have p0 := hε.trans_le hp
  have π1 : 1 ≤ π := by linarith [Real.two_le_pi]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos d0, abs_of_nonneg (le_min (sq_nonneg _) hk)]
    gcongr
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_mul_eq_div_div,
        ← div_eq_mul_inv]
      gcongr
      exact (div_le_self (norm_nonneg _) π1).trans (hS _).1
    · exact min_le_right _ _
  · rw [abs_mul, abs_div, abs_div, abs_of_nonneg (le_min hy (by positivity)), abs_of_pos p0,
      abs_of_pos (by positivity : 0 < 2*π)]
    gcongr
    · exact (div_le_self (abs_nonneg _) (by linarith)).trans (hS _).2
    · exact min_le_right _ _

/-! ### The distance from the zeros -/

lemma level_trunc (hκ : 0 < κ) (hk : 1 ≤ k) (x : ℝ) : max (x-κ*√k) 0 ≤ κ*max ((x/κ)^2-k) 0 := by
  have s1 : 1 ≤ √k := Real.one_le_sqrt.2 hk
  have s2 : √k^2 = k := Real.sq_sqrt (by linarith)
  refine max_le ?_ (by positivity)
  obtain ⟨y, rfl⟩ : ∃ y, x = κ*y := ⟨x/κ, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hκ.ne', ← mul_sub]
  gcongr
  rcases le_total y √k with h | h
  · exact (sub_nonpos.2 h).trans (le_max_right _ _)
  · refine le_max_of_le_left ?_
    nlinarith

attribute [local irreducible] reg pencil

/-- Truncation in the integral over the widths. -/
lemma width_trunc (A : Matrix N N ℂ) (hε : 0 < ε) (hκ : ε ≤ κ) (hk : 1 ≤ k) :
    |(∫ s in ε..κ, reg s A/s)-∫ s in ε..κ, min (reg s A) (κ*√k)/s| ≤ κ^2/ε*max ((reg κ A/κ)^2-k) 0 := by
  have κ0 := hε.trans_le hκ
  have c : ContinuousOn (fun s => reg s A/s) (uIcc ε κ) :=
    (reg_width_continuousOn A hε hκ).div continuousOn_id fun s hs => by
      rw [uIcc_of_le hκ] at hs; exact (hε.trans_le hs.1).ne'
  rw [← intervalIntegral.integral_sub c.intervalIntegrable (width_continuousOn A hε hκ _).intervalIntegrable,
    ← Real.norm_eq_abs]
  set E := max ((reg κ A/κ)^2-k) 0
  have E0 : 0 ≤ E := le_max_right _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := κ*E/ε) fun s hs => ?_).trans ?_
  · rw [uIoc_of_le hκ] at hs
    have s0 := hε.trans hs.1
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos s0]
    refine div_le_div₀ (by positivity) ?_ hε hs.1.le
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    refine le_trans ?_ (level_trunc κ0 hk (reg κ A))
    have := reg_mono s0 hs.2 A
    rcases le_total (reg s A) (κ*√k) with h | h
    · rw [min_eq_left h, sub_self]; exact le_max_right _ _
    · rw [min_eq_right h]; exact le_max_of_le_left (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.2 hκ)]
    calc κ*E/ε*(κ-ε) ≤ κ*E/ε*κ := by gcongr; linarith
      _ = _ := by ring

/-- The inner integral over the widths. -/
lemma cell_integral (hε : 0 < ε) (hκ : ε < κ) (A : Matrix N N ℂ) (w : ℂ) :
    ∫ s in Ioc ε κ, cell f z κ ε k (w, s) (reg κ A) (reg s A) =
      (dbar f w/(π*z)).re*min ((reg κ A/κ)^2) k-(Δ f) w/(2*π)*∫ s in ε..κ, min (reg s A) (κ*√k)/s := by
  have ii := (width_continuousOn A hε hκ.le (κ*√k)).intervalIntegrable (μ := volume)
  have i := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hκ.le).1 ii).const_mul ((Δ f) w/(2*π))
  have d : κ-ε ≠ 0 := (sub_pos.2 hκ).ne'
  have c : ∫ _ in Ioc ε κ, (dbar f w/(π*z)).re*min ((reg κ A/κ)^2) k/(κ-ε) =
      (dbar f w/(π*z)).re*min ((reg κ A/κ)^2) k := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hκ.le, smul_eq_mul, mul_div_cancel₀ _ d]
  rw [intervalIntegral.integral_of_le hκ.le, ← integral_const_mul, ← c]
  have j : Integrable (fun _ : ℝ => (dbar f w/(π*z)).re*min ((reg κ A/κ)^2) k/(κ-ε)) (volume.restrict (Ioc ε κ)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  exact integral_sub j i

attribute [local irreducible] cell

lemma measurable_box_cell (tf : Test f) (Q : Matrix N N ℂ) :
    Measurable fun p : ℂ × ℝ => cell f z κ ε k p (reg κ (pencil Q l p.1)) (reg p.2 (pencil Q l p.1)) := by
  have cp : Measurable fun p : ℂ × ℝ => pencil Q l p.1 := (pencil_continuous Q l).measurable.comp measurable_fst
  have a : Measurable fun p : ℂ × ℝ => reg κ (pencil Q l p.1) :=
    measurable_reg.comp (f := fun p : ℂ × ℝ => (κ, pencil Q l p.1)) (measurable_const.prodMk cp)
  have b : Measurable fun p : ℂ × ℝ => reg p.2 (pencil Q l p.1) :=
    measurable_reg.comp (f := fun p : ℂ × ℝ => (p.2, pencil Q l p.1)) (measurable_snd.prodMk cp)
  have c : Measurable fun p : ℂ × ℝ => (p, reg κ (pencil Q l p.1), reg p.2 (pencil Q l p.1)) :=
    measurable_id.prodMk (a.prodMk b)
  exact (tf.measurable_cell z κ ε k).comp c

lemma ae_box (ρ ε κ : ℝ) : ∀ᵐ p ∂box ρ ε κ, p.2 ∈ Ioc ε κ :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

/-- The truncated functional as an iterated integral. -/
lemma truncated_eq (tf : Test f) (hε : 0 < ε) (hκ : ε < κ) (hk : 0 ≤ k) (Q : Matrix N N ℂ) :
    IntegrableOn (fun w => (dbar f w/(π*z)).re*min (pencilLevel κ Q l w^2) k-
      (Δ f) w/(2*π)*∫ s in ε..κ, min (reg s (pencil Q l w)) (κ*√k)/s) (closedBall 0 ρ) ∧
    truncated f z ρ κ ε k Q l = ∫ w in closedBall 0 ρ, ((dbar f w/(π*z)).re*min (pencilLevel κ Q l w^2) k-
      (Δ f) w/(2*π)*∫ s in ε..κ, min (reg s (pencil Q l w)) (κ*√k)/s) := by
  obtain ⟨S, -, -, -, b, -⟩ := tf.derivatives
  have i : Integrable (fun p : ℂ × ℝ => cell f z κ ε k p (reg κ (pencil Q l p.1)) (reg p.2 (pencil Q l p.1)))
      (box ρ ε κ) := Integrable.of_bound (measurable_box_cell tf Q).aestronglyMeasurable _ ((ae_box ρ ε κ).mono
        fun p hp => cell_bound b hε hκ hk hp.1.le (reg_nonneg (hε.trans hp.1) _))
  have e := fun w : ℂ => cell_integral (f := f) (z := z) (k := k) hε hκ (pencil Q l w) w
  constructor
  · exact (integrable_congr (.of_forall e)).1 i.integral_prod_left
  · exact (integral_prod _ i).trans (integral_congr_ae (.of_forall e))

end SparseEdge.Eigen
