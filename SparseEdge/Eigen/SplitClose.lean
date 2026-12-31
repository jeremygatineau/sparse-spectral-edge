module

public import SparseEdge.Eigen.SplitFunctional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The distance of the zeros from the truncated functional

Let f be supported in the disk D of radius ρ, let S bound its derivatives and |1/z_w - 1/z| ≤ δ on D. Then the sum N(f)
over the zeros and the truncated functional Ψ of `SplitFunctional` differ by at most

  |ξ_κ| + S [δk|D| + (δ+|1/z|+κ²/ε) ∫_D (Y_w²-k)₊ dw + ∫_D Λ_ε dw]   (`truncated_close`).

This holds for every matrix. It follows from `count_split`, `regLog_sub` and 0 ≤ R_w(s) ≤ R_w(κ) for s ≤ κ. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {N : Type*} [Fintype N] [DecidableEq N] {f : ℂ → ℝ} {κ ε k ρ S δ : ℝ} {l z : ℂ}

attribute [local irreducible] reg pencil pencilLevel pencilPot

/-- **The zeros and the truncated functional.** -/
theorem truncated_close (tf : Test f) (hS : ∀ x, ‖dbar f x‖ ≤ S ∧ |(Δ f) x| ≤ S) (hρ : tsupport f ⊆ closedBall 0 ρ)
    (ρ0 : 0 ≤ ρ) (hε : 0 < ε) (hκ : ε < κ) (hk : 1 ≤ k) (hl : l ≠ 0) {u t : ℂ}
    (hδ : ∀ w ∈ closedBall (0:ℂ) ρ, ‖invShift u t w-z⁻¹‖ ≤ δ) (Q : Matrix N N ℂ) :
    |((pencilZeros Q l).map f).sum-truncated f z ρ κ ε k Q l| ≤ ‖splitError κ Q l (invShift u t) f‖+
      S*(δ*k*(π*ρ^2)+(δ+‖z⁻¹‖+κ^2/ε)*(∫ w in closedBall 0 ρ, max (pencilLevel κ Q l w^2-k) 0)+
        ∫ w in closedBall 0 ρ, pencilPot ε Q l w) := by
  have κ0 := hε.trans hκ
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0).1
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (by simpa using ρ0))
  have π1 : 1 ≤ π := by linarith [Real.two_le_pi]
  have mu : Measurable (invShift u t) := by unfold invShift; fun_prop
  obtain ⟨-, eN⟩ := count_split tf κ0 hl Q mu (C := δ+‖z⁻¹‖) fun w hw => by
    have := norm_add_le (invShift u t w-z⁻¹) z⁻¹
    rw [sub_add_cancel] at this
    linarith [hδ w (hρ hw)]
  obtain ⟨iT, eT⟩ := truncated_eq (z := z) (l := l) (ρ := ρ) tf hε hκ (zero_le_one.trans hk) Q
  have out (w : ℂ) (hw : w ∉ closedBall (0:ℂ) ρ) : ((dbar f w*invShift u t w/π).re*pencilLevel κ Q l w^2-
      (Δ f) w/(2*π)*pencilPot κ Q l w) = 0 := by
    have c : w ∉ tsupport f := fun c => hw (hρ c)
    simp [Test.dbar_zero c, Test.laplacian_zero c]
  have cY : Continuous fun w => pencilLevel κ Q l w^2 := (pencilLevel_continuous κ0 Q l).pow 2
  have cE : Continuous fun w => max (pencilLevel κ Q l w^2-k) 0 := (cY.sub continuous_const).sup continuous_const
  have iE := cE.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0:ℂ) ρ)
  have iP := (girko_pencil hε hl Q).integrableOn ρ
  have iκ := (girko_pencil κ0 hl Q).integrableOn ρ
  have iG : IntegrableOn (fun w => (dbar f w*invShift u t w/π).re*pencilLevel κ Q l w^2-
      (Δ f) w/(2*π)*pencilPot κ Q l w) (closedBall 0 ρ) := by
    have a : IntegrableOn (fun w => (dbar f w*invShift u t w/π).re*pencilLevel κ Q l w^2) (closedBall 0 ρ) := by
      refine ((cY.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) ρ)).const_mul (S*(δ+‖z⁻¹‖))).mono'
        ((Complex.measurable_re.comp ((tf.dbar_continuous.measurable.mul mu).div_const _)).mul
          cY.measurable).aestronglyMeasurable ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun w hw => ?_))
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      gcongr
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine (div_le_self (by positivity) π1).trans ?_
      gcongr
      · exact (hS w).1
      · have := norm_add_le (invShift u t w-z⁻¹) z⁻¹
        rw [sub_add_cancel] at this
        linarith [hδ w hw]
    have b : IntegrableOn (fun w => (Δ f) w/(2*π)*pencilPot κ Q l w) (closedBall 0 ρ) := by
      refine (iκ.const_mul S).mono' ((tf.laplacian_continuous.div_const _).aestronglyMeasurable.mul
        iκ.aestronglyMeasurable) (.of_forall fun w => ?_)
      have p0 := (girko_pencil κ0 hl Q).nonneg w
      rw [norm_mul, Real.norm_of_nonneg p0, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2*π)]
      gcongr
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hS w).2
    exact a.sub b
  rw [eN, eT, ← setIntegral_eq_integral_of_forall_compl_eq_zero out, add_sub_right_comm, ← integral_sub iG iT, add_comm]
  refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
  have vol : ∫ _ in closedBall (0:ℂ) ρ, δ*k = δ*k*(π*ρ^2) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_closedBall]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ρ0, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have ic : IntegrableOn (fun _ : ℂ => δ*k) (closedBall 0 ρ) := integrableOn_const measure_closedBall_lt_top.ne
  have is : IntegrableOn (fun w => δ*k+(δ+‖z⁻¹‖+κ^2/ε)*max (pencilLevel κ Q l w^2-k) 0) (closedBall 0 ρ) :=
    ic.add (iE.const_mul _)
  have iB : IntegrableOn (fun w => S*(δ*k+(δ+‖z⁻¹‖+κ^2/ε)*max (pencilLevel κ Q l w^2-k) 0+pencilPot ε Q l w))
      (closedBall 0 ρ) := (is.add iP).const_mul S
  rw [← vol, ← integral_const_mul (δ+‖z⁻¹‖+κ^2/ε), ← integral_add ic (iE.const_mul _),
    ← integral_add is iP, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le iB ((ae_restrict_iff' measurableSet_closedBall).2 ?_)
  have fin : volume {w | w ∈ pencilZeros Q l} = 0 := by
    have : {w | w ∈ pencilZeros Q l} = ↑(pencilZeros Q l).toFinset := by ext w; simp
    rw [this]; exact (pencilZeros Q l).toFinset.finite_toSet.measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 fin] with w nz hw
  have d : (pencil Q l w).det ≠ 0 := fun h => nz ((mem_pencilZeros hl Q w).2 h)
  have L := regLog_sub d hε hκ.le
  have T := width_trunc (pencil Q l w) hε hκ.le hk
  have p0 := (girko_pencil hε hl Q).nonneg w
  rw [pencilPot_eq ε d] at p0
  rw [pencilPot_eq κ d, pencilPot_eq ε d]
  rw [show reg κ (pencil Q l w)/κ = pencilLevel κ Q l w by unfold pencilLevel; rfl] at T
  generalize ∫ s in ε..κ, min (reg s (pencil Q l w)) (κ*√k)/s = I at T ⊢
  generalize ∫ s in ε..κ, reg s (pencil Q l w)/s = I' at T L
  set Y := pencilLevel κ Q l w^2
  have Y0 : 0 ≤ Y := sq_nonneg _
  set E := max (Y-k) 0
  have E0 : 0 ≤ E := le_max_right _ _
  have YE : Y ≤ k+E := by linarith [le_max_left (Y-k) 0]
  have mE : Y-min Y k = E := by
    simp only [E]
    rcases le_total Y k with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have first : |(dbar f w*invShift u t w/π).re*Y-(dbar f w/(π*z)).re*min Y k| ≤ S*(δ*k+(δ+‖z⁻¹‖)*E) := by
    have e : (dbar f w*invShift u t w/π).re*Y-(dbar f w/(π*z)).re*min Y k =
        (dbar f w*(invShift u t w-z⁻¹)/π).re*Y+(dbar f w*z⁻¹/π).re*E := by
      rw [← mE, show dbar f w/(π*z) = dbar f w*z⁻¹/π by rw [mul_comm (π:ℂ), div_mul_eq_div_div, div_eq_mul_inv _ z],
        mul_sub, sub_div, Complex.sub_re]
      ring
    have b (v : ℂ) {B : ℝ} (hv : ‖v‖ ≤ B) : |(dbar f w*v/π).re| ≤ S*B := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine (div_le_self (by positivity) π1).trans ?_
      have := (hS w).1
      gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg Y0, abs_of_nonneg E0]
    calc _ ≤ S*δ*(k+E)+S*‖z⁻¹‖*E := by gcongr; exacts [b _ (hδ w hw), b _ le_rfl]
      _ = _ := by ring
  have second : |(Δ f) w/(2*π)*I-(Δ f) w/(2*π)*regLog κ (pencil Q l w)| ≤
      S*(κ^2/ε*E+regLog ε (pencil Q l w)) := by
    rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2*π)]
    gcongr
    · exact (div_le_self (abs_nonneg _) (by linarith)).trans (hS w).2
    · rw [abs_le] at T ⊢
      constructor <;> linarith [T.1, T.2]
  rw [Real.norm_eq_abs, show ∀ a b c d : ℝ, a-b-(c-d) = a-c+(d-b) by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add first second).trans_eq ?_)
  ring

end SparseEdge.Eigen
