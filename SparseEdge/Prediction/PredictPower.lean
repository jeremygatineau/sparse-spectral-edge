module

public import SparseEdge.Prediction.PredictCount

@[expose] public section


/-! # Three means at a power of n

For a smooth test F of finitely many counts and s = n^θ, 0 < θ < 1/8,
let Q(p) be the limiting mean at the score p. The conditional mean given the graph retained at s is Q(Z_0) + o(1) in L² by
the prediction theorem for F. The Gaussian mean is close to it by one step of the comparison. The mean after a refresh is the
conditional mean given the original graph of the first mean, so its distance to Q(Z_0) is not larger
(`refresh_contract`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.EdgeMarks

variable {d : ℝ≥0}

/-- **The mean after a refresh** is the conditional mean given the graph of the conditional mean at the time h. -/
lemma refresh_mul {n : ℕ} (hn : (d:ℝ) < n) (h : ℝ≥0∞) (f g : Sample n → ℝ) :
    ∫ A, refreshMean d (retention h n) n f A*g A ∂graphLaw d n =
      ∫ B, condMean d h n f B*condMean d h n g B ∂bernoulliMatrix n (keep d h n) := by
  have e := congrArg (fun μ : Measure (Sample n × Sample n) => ∫ x, f x.2*g x.1 ∂μ) (pair_law (h := h) hn)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), refreshLaw,
    integral_prod _ .of_finite] at e
  have c := completion_prod (d := d) (h := h) (fun _ => 1) ![g, f]
  simp only [Fin.prod_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at c
  refine Eq.trans ?_ (e.symm.trans (.trans ?_ (c.trans ?_)))
  · exact integral_congr_ae (.of_forall fun A => (integral_mul_const _ _).symm)
  · exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  · exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

/-- The mean after a refresh is at least as close to a function of the graph as the conditional mean. -/
theorem refresh_contract {n : ℕ} (hn : (d:ℝ) < n) (h : ℝ≥0∞) (f q : Sample n → ℝ) :
    ∫ A, (refreshMean d (retention h n) n f A-q A)^2 ∂graphLaw d n ≤
      ∫ x, (condMean d h n f x.1-q (completion 0 x))^2 ∂copiesLaw d h (Fin 1) n := by
  let g A := refreshMean d (retention h n) n f A-q A
  have law (k : Sample n → ℝ) : ∫ x, k (completion 0 x) ∂copiesLaw d h (Fin 1) n = ∫ A, k A ∂graphLaw d n := by
    rw [← (completion_law d h n (0 : Fin 1)).map_eq, integral_map (completion_law d h n 0).aemeasurable (by fun_prop)]
  have a : ∫ A, g A^2 ∂graphLaw d n = ∫ x, (condMean d h n f x.1-q (completion 0 x))*g (completion 0 x) ∂copiesLaw d h (Fin 1) n := by
    simp only [sub_mul]
    rw [integral_sub .of_finite .of_finite, completion_mul (condMean d h n f) g 0, ← refresh_mul hn, law fun A => q A*g A,
      ← integral_sub .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun A => by simp only [g]; ring)
  have b : ∫ x, (condMean d h n f x.1-q (completion 0 x))*g (completion 0 x) ∂copiesLaw d h (Fin 1) n ≤
      ∫ x, ((condMean d h n f x.1-q (completion 0 x))^2/2+g (completion 0 x)^2/2) ∂copiesLaw d h (Fin 1) n :=
    integral_mono .of_finite .of_finite fun x => by
      simp only
      nlinarith [sq_nonneg (condMean d h n f x.1-q (completion 0 x)-g (completion 0 x))]
  rw [integral_add .of_finite .of_finite, integral_div, integral_div, law fun A => g A^2] at b
  change ∫ A, g A^2 ∂graphLaw d n ≤ _
  linarith

variable {Γ I : Type} [Fintype Γ] [Fintype I] {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}

/-- **Three means at a power of n.** For a smooth test of finitely many counts and s = n^θ, 0 < θ < 1/8, the conditional
mean, the Gaussian mean and the mean after a refresh are all Q(Z_0) + o(1) in L². -/
theorem power_forecast (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (hd : 1 < (d:ℝ)) (dir : Directions v z)
    (a : I → Γ) (w : I → ℂ) (κ : I → ℝ) (pos : ∀ i, 0 < κ i) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : PowerForecast d v z a w κ pos F := by
  classical
  intro θ θ0 θ8 s Q h Y
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hF.continuous
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have ok i : (s i).Fits (v (a i)) := trivial
  have cY : ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (I → ℝ)),
      ContinuousAt F y := .of_forall fun _ => .of_forall fun _ => hF.continuous.continuousAt
  have mF := hF.continuous.measurable
  have big : Tendsto h atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp (power_large θ0)
  have slow : Tendsto (fun n => h n/ENNReal.ofReal √(n:ℝ)) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal (Replace.time_small (power_pos θ) (power_slow θ8.le))
    rw [ENNReal.ofReal_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have first := (count_prediction S ok hd mF hC cY).original hd (testMean_measurable S ok mF) (testMean_bound hC)
    (testMean_continuousAt S ok mF hC cY) big slow
  refine ⟨first, ?_, squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ first⟩
  · let G n (B : Sample n) := noiseMean a (fun r => symmetry (v r)) κ F (power θ n) (slotData d (fun l => shiftAt z a w l n)
      (power θ n) B)
    have near : Tendsto (fun n => ∫ B, |condMean d (h n) n (Y n) B-G n B| ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun ε hε => .of_forall fun n => hε.trans_le (integral_nonneg fun _ => abs_nonneg _),
        fun ε hε => ?_⟩
      filter_upwards [single_early hd dir a w pos hF hs (half_pos hε), power_slow θ8.le] with n H hn
      exact (H _ (power_pos θ n).le hn).trans_lt (half_lt_self hε)
    have bG n B : |G n B| ≤ C := by
      have t := norm_integral_le_of_norm_le_const (μ := Measure.pi fun r => Bulk.EdgeMixed.distLaw (symmetry (v r)) n)
        (.of_forall fun g => hC fun l => Resolvent.reg (κ l) (slotData d (fun l => shiftAt z a w l n) (power θ n) B l+
          √(power θ n) • (symmetry (v (a l))).mat (g (a l))))
      rwa [probReal_univ, mul_one] at t
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa using (first.const_mul 2).add (near.const_mul (4*C)))
    rw [← retained_mean (h n) fun B => |condMean d (h n) n (Y n) B-G n B|, ← integral_const_mul, ← integral_const_mul,
      ← integral_add .of_finite .of_finite]
    refine integral_mono .of_finite .of_finite fun x => ?_
    change (G n x.1-Q n (completion 0 x))^2 ≤ 2*(condMean d (h n) n (Y n) x.1-Q n (completion 0 x))^2+
      4*C*|condMean d (h n) n (Y n) x.1-G n x.1|
    have b : |condMean d (h n) n (Y n) x.1-G n x.1| ≤ C+C :=
      (abs_sub _ _).trans (add_le_add (condMean_bound (fun _ => hC _) _) (bG n _))
    have q := mul_le_mul_of_nonneg_right b (abs_nonneg (condMean d (h n) n (Y n) x.1-G n x.1))
    rw [abs_mul_abs_self] at q
    nlinarith [sq_nonneg (condMean d (h n) n (Y n) x.1-Q n (completion 0 x)+(condMean d (h n) n (Y n) x.1-G n x.1))]
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
    exact refresh_contract hn (h n) (Y n) (Q n)

end SparseEdge.Prediction
