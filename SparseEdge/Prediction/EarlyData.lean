module

public import SparseEdge.Nearby.Data
public import SparseEdge.Prediction.EarlyZeros

@[expose] public section


/-! # The data of the graph retained at the time n^θ

Let T = n^θ with 0 < θ ≤ 1/16, let K_w be the scaled matrix `nearbyAt` of the graph retained at the time T and J_w = K_w⁻¹. For
finitely many unit numbers v and one random variable P_n (`commonAt`), with high probability and uniformly on a disk,

  J_w exists,   T² Tr J_w J_{w'}* = T + P_n - v̄w - v w̄' + o(1),   T⁴ Tr J_{w₁}J_{w₂}*J_{w₃}J_{w₄}* = d/(d-1) + o(1)

(`data_at`), and for finitely many w the matrices are `Admissible` (`admissible_at`).

The points of the disk at which the one-shift estimate fails have a small area by Fubini (`area_small`). Together with
the small mass of the smoothed zeros this gives the hypotheses of `Nearby.disk_data` (`direction_data`). -/
open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal ENNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw MicroLaw.Drift MicroLaw.Closing Pencil

namespace Early
open Eigen (pencil)
open Nearby (slopeOf slope_ne field_diff quart_cont disk_data measurable_le)

/-- The points of the disk at which the estimate of the one-shift theorem holds for the second and the fourth
moment. -/
def regular (θ d δ : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : Set ℂ :=
  {w | (nearbyAt θ d v w n A).det ≠ 0 ∧ |‖inverse θ d v w n A‖^2-‖inverse θ d v 0 n A‖^2+2*(conj v*w).re| ≤ δ ∧
    |‖inverse θ d v w n A*(inverse θ d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ}

/-- The exceptional set in the disk of radius R. -/
def except (θ d δ R : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : Set ℂ := closedBall 0 R \ regular θ d δ v n A

lemma measurable_except (θ d δ R : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) : MeasurableSet (except θ d δ R v n A) := by
  refine measurableSet_closedBall.diff ?_
  let U := {w : ℂ | (nearbyAt θ d v w n A).det ≠ 0}
  have p : Continuous fun w => (pencil (nearbyAt θ d v 0 n A) (slopeOf n) w).det := by
    refine Continuous.matrix_det ?_
    unfold pencil
    exact continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
  simp only [nearby_pencil] at p
  have oU : IsOpen U := isOpen_ne_fun p continuous_const
  have det (w) (hw : w ∈ U) : (pencil (nearbyAt θ d v 0 n A) (slopeOf n) w).det ≠ 0 := by rw [nearby_pencil]; exact hw
  have c1 : ContinuousOn (fun w => ‖inverse θ d v w n A‖^2) U := (field_diff (T := power θ n) det).continuousOn.norm.pow 2
  have c2 : ContinuousOn (fun w => ‖inverse θ d v w n A*(inverse θ d v w n A)ᴴ‖^2) U := quart_cont (T := power θ n) det
  have c3 : Continuous fun w : ℂ => 2*(conj v*w).re :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have a := measurable_le oU ((c1.sub (continuousOn_const (c := ‖inverse θ d v 0 n A‖^2))).add c3.continuousOn).abs δ
  have b := measurable_le oU (c2.sub (continuousOn_const (c := d/(d-1)))).abs δ
  have e : regular θ d δ v n A = {w | w ∈ U ∧ |‖inverse θ d v w n A‖^2-‖inverse θ d v 0 n A‖^2+2*(conj v*w).re| ≤ δ} ∩
      {w | w ∈ U ∧ |‖inverse θ d v w n A*(inverse θ d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ} :=
    Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [e]; exact a.inter b

variable {θ : ℝ} (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
include θ0 θ8 hd hv

/-- **The exceptional set has a small area.** -/
theorem area_small {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop,
    volume (except θ d δ R (v x.1) x.1 x.2) ≤ .ofReal (π*power θ x.1^(-(1/9):ℝ)) := by
  refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/72)).comp (power_large θ0)).const_mul (R^2)))
  filter_upwards [good_uniform θ0 θ8 hd hv hv hR hδ] with n h
  set P := tiltedLaw d (power θ) n
  have T0 := power_pos θ n
  have q0 : 0 < power θ n^(-(1/9):ℝ) := Real.rpow_pos_of_pos T0 _
  have mE := measurable_except θ d δ R (v n) n
  -- Fubini on a finite space
  have fub : ∫⁻ A, volume (except θ d δ R (v n) n A) ∂P ≤ .ofReal (R^2*π*power θ n^(-(1/8):ℝ)) := by
    calc ∫⁻ A, volume (except θ d δ R (v n) n A) ∂P = ∑ A, volume (except θ d δ R (v n) n A)*P {A} := lintegral_fintype _
      _ = ∫⁻ w, ∑ A, (except θ d δ R (v n) n A).indicator 1 w*P {A} := by
          rw [lintegral_finsetSum _ fun A _ => (measurable_one.indicator (mE A)).mul_const _]
          exact Finset.sum_congr rfl fun A _ => by
            rw [lintegral_mul_const _ (measurable_one.indicator (mE A)), lintegral_indicator_one (mE A)]
      _ ≤ ∫⁻ w, (closedBall (0:ℂ) R).indicator (fun _ => .ofReal (power θ n^(-(1/8):ℝ))) w := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ closedBall (0:ℂ) R
          · rw [indicator_of_mem hw]
            have e : ∑ A, (except θ d δ R (v n) n A).indicator 1 w*P {A} = P {A | w ∈ except θ d δ R (v n) n A} := by
              rw [← lintegral_indicator_one (Set.toFinite _).measurableSet, lintegral_fintype]
              exact Finset.sum_congr rfl fun A _ => rfl
            rw [e, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
            refine ENNReal.ofReal_le_ofReal ((measureReal_mono (s₂ := {A | ¬ Good θ d δ (v n) (v n) w n A})
                fun A hA g => ?_).trans
              (h w hw))
            exact hA.2 ⟨g.det, g.two, g.four⟩
          · rw [indicator_of_notMem hw]
            refine (Finset.sum_eq_zero fun A _ => ?_).le
            rw [indicator_of_notMem fun c : w ∈ except θ d δ R (v n) n A => hw c.1, zero_mul]
      _ = _ := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, Complex.volume_closedBall,
            ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have m := meas_ge_le_lintegral_div (μ := P) (f := fun A => volume (except θ d δ R (v n) n A))
    (measurable_of_finite _).aemeasurable (ε := .ofReal (π*power θ n^(-(1/9):ℝ)))
    (by simpa using by positivity) ENNReal.ofReal_ne_top
  have m := (measure_mono (μ := P) (s := {A | ¬ volume (except θ d δ R (v n) n A) ≤ .ofReal (π*power θ n^(-(1/9):ℝ))})
    fun A hA => (not_le.1 hA).le).trans (m.trans (ENNReal.div_le_div_right fub _))
  rw [← ENNReal.ofReal_div_of_pos (by positivity)] at m
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) m).trans (le_of_eq ?_)
  have e : power θ n^(-(1/8):ℝ) = power θ n^(-(1/72):ℝ)*power θ n^(-(1/9):ℝ) := by rw [← Real.rpow_add T0]; norm_num
  rw [e]; field_simp

omit θ8 in
/-- **The data of one direction on a disk**, with high probability. -/
theorem direction_data (θ16 : θ ≤ 1/16) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop,
      (∀ w ∈ closedBall 0 ρ, (nearbyAt θ d (v x.1) w x.1 x.2).det ≠ 0) ∧
      (∀ w ∈ closedBall 0 ρ, ∀ w' ∈ closedBall 0 ρ, ‖(inverse θ d (v x.1) w x.1 x.2*(inverse θ d (v x.1) w' x.1 x.2)ᴴ).trace-
        (((‖inverse θ d (v x.1) 0 x.1 x.2‖^2 : ℝ) : ℂ)-conj (v x.1)*w-v x.1*conj w')‖ ≤ ε) ∧
      ∀ w : Fin 4 → ℂ, (∀ i, w i ∈ closedBall 0 ρ) → ‖(inverse θ d (v x.1) (w 0) x.1 x.2*(inverse θ d (v x.1) (w 1) x.1 x.2)ᴴ*
        inverse θ d (v x.1) (w 2) x.1 x.2*(inverse θ d (v x.1) (w 3) x.1 x.2)ᴴ).trace-(((d:ℝ)/(d-1) : ℝ) : ℂ)‖ ≤ ε := by
  obtain ⟨R, δ, hR, δ0, h⟩ := disk_data (c := (d:ℝ)/(d-1)) (div_nonneg d.2 (by linarith)) hρ hε
  have R0 := hρ.trans hR
  have θ8 : θ ≤ 1/8 := by linarith
  have pw (a : ℝ) (ha : 0 < a) : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, power θ x.1^(-a) ≤ δ :=
    tendsto_index.eventually (((tendsto_rpow_neg_atTop ha).comp (power_large θ0)).eventually_le_const δ0)
  have zero := good_eventually θ0 θ8 hd hv hv le_rfl δ0 (mem_closedBall_self le_rfl)
  filter_upwards [area_small θ0 θ8 hd hv R0 δ0, zero, trace_tight θ0 θ8 hd hv one_pos, mass_small θ0 θ16 hd hv R0 δ0 false,
    mass_small θ0 θ16 hd hv R0 δ0 true, pw (1/9) (by norm_num), pw (4/9) (by norm_num),
    tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually ((power_large θ0).eventually_ge_atTop (1/δ))] with ⟨n, A⟩ area z t m1 mT q1 q2 hn hT
  have T0 := power_pos θ n
  have T1 : 1 ≤ power θ n := le_max_left _ _
  have s : √(power θ n) ≤ power θ n := Real.sqrt_le_iff.2 ⟨T0.le, by nlinarith⟩
  have r := h n (nearbyAt θ d (v n) 0 n A) (slopeOf n) (v n) (power θ n) (power θ n^(-(1/9):ℝ)) (except θ d δ R (v n) n A) (slope_ne hn) (hv n).le
    ((div_le_iff₀ δ0).1 hT) (Real.rpow_nonneg T0.le _) q1 ?_ (measurable_except _ _ _ _ _ _ _) area
    (by have := (abs_le.1 t).2; change ‖inverse θ d (v n) 0 n A‖^2 ≤ _; simp only at this; linarith)
    z.four (fun w hw hE => ?_) m1 mT
  · simp only [nearby_pencil] at r; exact r
  · refine (le_of_eq ?_).trans q2
    rw [← Real.rpow_mul_natCast T0.le, ← Real.rpow_natCast (power θ n) 4, ← Real.rpow_add T0]; norm_num
  · have : w ∈ regular θ d δ (v n) n A := by by_contra c; exact hE ⟨hw, c⟩
    rw [nearby_pencil]; exact this

end Early

open Early

lemma common_inverse (θ d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) :
    commonAt θ d u n A = ‖Early.inverse θ d u 0 n A‖^2-power θ n := by
  rw [commonAt, Nearby.gramT_self, Early.inverse_eq, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (power_pos θ n).le,
    Complex.ofReal_re]

lemma gram_inverse (θ d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) {ι : Type} (w : ι → ℂ) (q q' : ι) :
    gramT (power θ n) (fun q => nearbyAt θ d v (w q) n A) q q' =
      (Early.inverse θ d v (w q) n A*(Early.inverse θ d v (w q') n A)ᴴ).trace := by
  rw [Pencil.gramT, Early.inverse_eq, Early.inverse_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul]
  simp [sq]

lemma quart_inverse (θ d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) {ι : Type} (w : ι → ℂ) (q₁ q₂ q₃ q₄ : ι) :
    quartT (power θ n) (fun q => nearbyAt θ d v (w q) n A) q₁ q₂ q₃ q₄ = (Early.inverse θ d v (w q₁) n A*
      (Early.inverse θ d v (w q₂) n A)ᴴ*Early.inverse θ d v (w q₃) n A*(Early.inverse θ d v (w q₄) n A)ᴴ).trace := by
  rw [quartT]
  simp only [Early.inverse_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The statement for one sample: on the disk of radius ρ the inverses exist, and the traces of degree two and
four are within ε of their predictions, for the directions v r and with the reference direction u. -/
structure DataAt {Γ : Type*} (θ d : ℝ) (v : Γ → ℂ) (u : ℂ) (ρ ε : ℝ) (n : ℕ) (A : Sample n) : Prop where
  /-- The inverses exist. -/
  unit : ∀ r, ∀ w ∈ closedBall (0:ℂ) ρ, IsUnit (nearbyAt θ d (v r) w n A).det
  /-- The traces of degree two, with the same P_n for all directions. -/
  gram : ∀ r, ∀ w ∈ closedBall (0:ℂ) ρ, ∀ w' ∈ closedBall (0:ℂ) ρ,
    ‖gramT (power θ n) (fun w => nearbyAt θ d (v r) w n A) w w'-
      (power θ n+commonAt θ d u n A-conj (v r)*w-v r*conj w')‖ ≤ ε
  /-- The traces of degree four. -/
  quart : ∀ r, ∀ w₁ ∈ closedBall (0:ℂ) ρ, ∀ w₂ ∈ closedBall (0:ℂ) ρ,
      ∀ w₃ ∈ closedBall (0:ℂ) ρ, ∀ w₄ ∈ closedBall (0:ℂ) ρ,
    ‖quartT (power θ n) (fun w => nearbyAt θ d (v r) w n A) w₁ w₂ w₃ w₄-((d/(d-1) : ℝ) : ℂ)‖ ≤ ε

variable {θ : ℝ} (θ0 : 0 < θ) (θ16 : θ ≤ 1/16) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {Γ : Type*} {v : ℕ → Γ → ℂ}
  (hv : ∀ n r, ‖v n r‖ = 1) {u : ℂ} (hu : ‖u‖ = 1)
include θ0 θ16 hd hv hu

/-- **The data of the graph retained at the time n^θ**: with high probability the inverses exist on a disk, and the traces of
degree two and four are uniformly close to T + P_n - v̄w - v w̄' and d/(d-1). -/
theorem data_at [Finite Γ] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, DataAt θ d (v x.1) u ρ ε x.1 x.2 := by
  have a := eventually_all.2 fun r => direction_data θ0 hd (fun n => hv n r) θ16 hρ (half_pos hε)
  have b := eventually_all.2 fun r => good_eventually θ0 (by linarith) hd (u := fun _ => u) (fun _ => hu) (fun n => hv n r)
    le_rfl (half_pos hε) (mem_closedBall_self le_rfl)
  filter_upwards [a, b] with ⟨n, A⟩ a b
  refine ⟨fun r w hw => isUnit_iff_ne_zero.2 ((a r).1 w hw), fun r w hw w' hw' => ?_,
    fun r w₁ h₁ w₂ h₂ w₃ h₃ w₄ h₄ => ?_⟩
  · have g := (a r).2.1 w hw w' hw'
    have c := (b r).two
    simp only [mul_zero, Complex.zero_re, add_zero] at c
    rw [gram_inverse θ d (v n r) n A (fun w => w), common_inverse]
    have s : ‖((‖Early.inverse θ d (v n r) 0 n A‖^2 : ℝ) : ℂ)-((‖Early.inverse θ d u 0 n A‖^2 : ℝ) : ℂ)‖ ≤ ε/2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact c
    refine (le_of_eq (congrArg norm ?_)).trans ((norm_add_le _ _).trans ((add_le_add g s).trans_eq (add_halves ε)))
    push_cast; ring
  · rw [quart_inverse θ d (v n r) n A (fun w => w)]
    have h := (a r).2.2 ![w₁, w₂, w₃, w₄] fun i => by fin_cases i <;> assumption
    exact h.trans (half_le_self hε.le)

omit hu in
/-- **The matrices at finitely many shifts are admissible** with every exponent up to 1/4, with high probability. -/
theorem admissible_at {ι : Type} [Fintype ι] [DecidableEq ι] (r : Γ) (w : ι → ℂ) {ε₀ : ℝ} (hε : ε₀ ≤ 1/4) :
    ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop,
      Admissible (power θ x.1) ε₀ fun q => nearbyAt θ d (v x.1 r) (w q) x.1 x.2 := by
  have θ8 : θ ≤ 1/8 := by linarith
  let u : ℂ := 1
  have hu : ‖u‖ = 1 := norm_one
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun q => ‖w q‖).bddAbove
  have ρ0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hw (q) : w q ∈ closedBall (0:ℂ) (max ρ 0) :=
    mem_closedBall_zero_iff.2 ((hρ ⟨q, rfl⟩).trans (le_max_left _ _))
  have large : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, 2*(2*max ρ 0+1) ≤ √(power θ x.1) :=
    tendsto_index.eventually ((Real.tendsto_sqrt_atTop.comp (power_large θ0)).eventually_ge_atTop _)
  filter_upwards [data_at θ0 θ16 hd (Γ := Unit) (v := fun n _ => v n r) (fun n _ => hv n r) hu ρ0 one_pos,
    trace_tight θ0 θ8 hd (u := fun _ => u) (fun _ => hu) (by norm_num : (0:ℝ) < 1/2),
    eventually_all.2 fun q => good_eventually θ0 θ8 hd (u := fun _ => u) (fun _ => hu) (fun n => hv n r) ρ0 one_pos (hw q),
    large] with ⟨n, A⟩ D t g large
  refine ⟨fun q => D.unit () _ (hw q), fun q => (g q).small.trans
    (Real.rpow_le_rpow_of_exponent_le (power_one θ n) (by linarith)), fun q q' => ?_⟩
  have a := D.gram () _ (hw q) _ (hw q')
  rw [gram_inverse θ d (v n r) n A (fun w => w)] at a
  rw [gram_inverse θ d (v n r) n A w]
  have b (z z' : ℂ) (h : ‖z‖ ≤ 1) (h' : z' ∈ closedBall (0:ℂ) (max ρ 0)) : ‖z*z'‖ ≤ max ρ 0 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (mem_closedBall_zero_iff.1 h')
  have b1 := b (conj (v n r)) (w q) (by rw [Complex.norm_conj, hv]) (hw q)
  have b2 := b (v n r) (conj (w q')) (hv n r).le (by simpa using hw q')
  have p : ‖(commonAt θ d u n A : ℂ)‖ ≤ 1/2*√(power θ n) := by rw [Complex.norm_real, common_inverse]; exact t
  have large : 2*(2*max ρ 0+1) ≤ √(power θ n) := large
  calc _ = ‖((Early.inverse θ d (v n r) (w q) n A*(Early.inverse θ d (v n r) (w q') n A)ᴴ).trace-
          (power θ n+commonAt θ d u n A-conj (v n r)*w q-v n r*conj (w q')))+commonAt θ d u n A-conj (v n r)*w q
            -v n r*conj (w q')‖ := by congr 1; ring
    _ ≤ 1+1/2*√(power θ n)+max ρ 0+max ρ 0 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add a p)) b1)) b2)
    _ ≤ √(power θ n) := by linarith

end SparseEdge.Prediction
