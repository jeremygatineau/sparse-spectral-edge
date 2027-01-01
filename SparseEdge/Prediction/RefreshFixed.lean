module

public import SparseEdge.Prediction.PathJointSum
public import SparseEdge.Prediction.ForecastWithin

@[expose] public section


/-! # Prediction after a refresh with a fixed retention

Let Y_n be functions of the graph whose residuals Y_n - Q(Z_0) have conditional means which tend to zero at all diverging
times. After a refresh with a fixed retention r < 1 the mean of Y_n is Q averaged over a Gaussian variable around
Σ r^j Z_{0,j}, up to o(1) in L² (`refresh_forecast`). The residual tends to zero by `refresh_small`. For Q(Z_0) itself the
square of the error expands into the means of products for the pairs of graphs with the retentions r² and r, and by
`refresh_sums` all three have the same limit (`refresh_score`). The hypothesis is one field of the theorems on windows
and on finitely many statistics (`refresh_windows`, `refresh_predicts`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift Assembly Bulk.JointEdge Bulk.EdgeMarks

local instance : BorelSpace Window := Prod.borelSpace

variable {d : ℝ≥0} {Q : ℝ → ℝ} {B : ℝ}

/-- The mean of Q at w plus a Gaussian variable with the standard deviation β. -/
private def gaussSmoothed (Q : ℝ → ℝ) (β w : ℝ) : ℝ := ∫ g, Q (w+β*g) ∂gaussianReal 0 1

private lemma smoothed_bound (hQ : ∀ x, |Q x| ≤ B) (β w : ℝ) : |gaussSmoothed Q β w| ≤ B := by
  simpa [gaussSmoothed] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun g => Q (w+β*g)) (.of_forall fun g => hQ (w+β*g))

/-- A property which holds almost everywhere holds at almost every value of a nondegenerate Gaussian variable. -/
private lemma gaussian_shift {p : ℝ → Prop} (h : ∀ᵐ x, p x) {β : ℝ} (hβ : 0 < β) (w : ℝ) :
    ∀ᵐ g ∂gaussianReal 0 1, p (w+β*g) := by
  refine ae_of_ae_map (μ := gaussianReal 0 1) (f := fun g => w+β*g) (by fun_prop) ?_
  have e : (gaussianReal 0 1).map (fun g => w+β*g) = gaussianReal w (β^2).toNNReal := by
    have e := gaussianReal_map_const_add (μ := 0) (v := (β^2).toNNReal) w
    have e' := gaussianReal_map_const_mul (μ := 0) (v := 1) β
    rw [mul_zero, mul_one, show NNReal.mk (β^2) (sq_nonneg β) = (β^2).toNNReal from
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg β)).symm] at e'
    rw [← e', Measure.map_map (by fun_prop) (by fun_prop), zero_add] at e
    exact e
  rw [e]
  exact (gaussianReal_absolutelyContinuous w (by simpa using hβ.ne')).ae_le h

private lemma smoothed_continuous (mQ : Measurable Q) (hQ : ∀ x, |Q x| ≤ B) (cQ : ∀ᵐ x, ContinuousAt Q x) {β : ℝ}
    (hβ : 0 < β) : Continuous (gaussSmoothed Q β) := by
  refine continuous_iff_continuousAt.2 fun w => continuousAt_of_dominated (bound := fun _ => B)
    (.of_forall fun w => (mQ.comp (by fun_prop)).aestronglyMeasurable) (.of_forall fun w => .of_forall fun g => hQ _)
    (integrable_const B) ?_
  filter_upwards [gaussian_shift cQ hβ w] with g hg
  exact ContinuousAt.comp (f := fun w => w+β*g) hg (by fun_prop)

private lemma pair_product_bound {f g : ℝ → ℝ} (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B) (x : ℝ × ℝ) :
    |f x.1*g x.2| ≤ B*B := by
  rw [abs_mul]; exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf 0))

/-- Q is continuous at almost every value of the two limiting variables. -/
private lemma normals_good (cQ : ∀ᵐ x, ContinuousAt Q x) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    ∀ᵐ g ∂normals, ContinuousAt Q (α*g.1+β*g.2.1) ∧ ContinuousAt Q (α*g.1+β*g.2.2) := by
  have mc := measurableSet_of_continuousAt Q
  have ga : ∀ᵐ g ∂normals, ContinuousAt Q (α*g.1+β*g.2.1) :=
    (Measure.ae_prod_iff_ae_ae (mc.preimage (by fun_prop : Measurable fun g : ℝ × ℝ × ℝ => α*g.1+β*g.2.1))).2
      (.of_forall fun x => (Measure.ae_prod_iff_ae_ae
        (mc.preimage (by fun_prop : Measurable fun g : ℝ × ℝ => α*x+β*g.1))).2
          ((gaussian_shift cQ hβ (α*x)).mono fun y hy => .of_forall fun _ => hy))
  have gb : ∀ᵐ g ∂normals, ContinuousAt Q (α*g.1+β*g.2.2) :=
    (Measure.ae_prod_iff_ae_ae (mc.preimage (by fun_prop : Measurable fun g : ℝ × ℝ × ℝ => α*g.1+β*g.2.2))).2
      (.of_forall fun x => (Measure.ae_prod_iff_ae_ae
        (mc.preimage (by fun_prop : Measurable fun g : ℝ × ℝ => α*x+β*g.2))).2 (.of_forall fun _ => gaussian_shift cQ hβ (α*x)))
  exact ga.and gb

/-- The limiting means of the three products. -/
private lemma normals_means (mQ : Measurable Q) (hQ : ∀ x, |Q x| ≤ B) (cQ : ∀ᵐ x, ContinuousAt Q x) {β : ℝ} (hβ : 0 < β)
    (α : ℝ) :
    (∫ g, Q (α*g.1+β*g.2.1)*Q (α*g.1+β*g.2.2) ∂normals = ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1) ∧
    (∫ g, gaussSmoothed Q β (α*g.1+0*g.2.1)*Q (α*g.1+β*g.2.2) ∂normals = ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1) ∧
    ∫ g, gaussSmoothed Q β (α*g.1+0*g.2.1)*gaussSmoothed Q β (α*g.1+0*g.2.1) ∂normals =
      ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1 := by
  have mB := (smoothed_continuous mQ hQ cQ hβ).measurable
  have bB := smoothed_bound hQ β
  have int {f : ℝ × ℝ × ℝ → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ B*B) : Integrable f normals :=
    .of_bound mf.aestronglyMeasurable _ (.of_forall hf)
  have ea : ∫ g, Q (α*g.1+β*g.2.1)*Q (α*g.1+β*g.2.2) ∂normals =
      ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1 := by
    rw [integral_prod _ (int (by fun_prop) fun g => pair_product_bound hQ hQ (_, _))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (integral_prod_mul (fun g => Q (α*x+β*g)) fun g => Q (α*x+β*g)).trans (sq _).symm
  have eb : ∫ g, gaussSmoothed Q β (α*g.1+0*g.2.1)*Q (α*g.1+β*g.2.2) ∂normals =
      ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1 := by
    rw [integral_prod _ (int (by fun_prop) fun g => pair_product_bound bB hQ (_, _))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun _ => gaussSmoothed Q β (α*x))
      fun g => Q (α*x+β*g)
    simp only [integral_const, probReal_univ, one_smul] at e
    simp only [zero_mul, add_zero]
    exact e.trans (sq _).symm
  have ec : ∫ g, gaussSmoothed Q β (α*g.1+0*g.2.1)*gaussSmoothed Q β (α*g.1+0*g.2.1) ∂normals =
      ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1 := by
    simp only [zero_mul, add_zero, ← sq]
    exact (integral_fun_fst fun x => gaussSmoothed Q β (α*x)^2).trans (by simp)
  exact ⟨ea, eb, ec⟩

private lemma power_summable (hd : 1 < (d:ℝ)) {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) :
    Summable fun j => a j*((d:ℝ)⁻¹)^(j+1) := by
  have g : Summable fun j : ℕ => ((d:ℝ)⁻¹)^(j+1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hd))
  refine .of_norm_bounded g fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((d:ℝ)⁻¹)^(j+1))]
  exact mul_le_of_le_one_left (by positivity) (ha j)

/-- **The path sum after a fixed refresh.** The mean of Q(Z_0) after a refresh is the mean of Q over a Gaussian variable
around the weighted path sums. -/
theorem refresh_score (hd : 1 < (d:ℝ)) (mQ : Measurable Q) (hQ : ∀ x, |Q x| ≤ B) (cQ : ∀ᵐ x, ContinuousAt Q x) :
    RefreshForecast d (fun n A => Q (pathSum d 0 n A)) Q := by
  intro r hr
  have dp : 0 < d := by exact_mod_cast zero_lt_one.trans hd
  have r0 := r.2.1
  have pw (j : ℕ) : (r:ℝ)^(2*(j+1)) ≤ 1 := pow_le_one₀ r0 hr.le
  let S := ∑' j : ℕ, (1-(r:ℝ)^(2*(j+1)))*((d:ℝ)⁻¹)^(j+1)
  let c := ∑' j : ℕ, (r:ℝ)^(2*(j+1))*((d:ℝ)⁻¹)^(j+1)
  have c0 : 0 ≤ c := tsum_nonneg fun j => by positivity
  have sS : Summable fun j : ℕ => (1-(r:ℝ)^(2*(j+1)))*((d:ℝ)⁻¹)^(j+1) := power_summable hd fun j =>
    abs_le.2 ⟨by linarith [pw j], by linarith [show 0 ≤ (r:ℝ)^(2*(j+1)) by positivity]⟩
  have sc : Summable fun j : ℕ => (r:ℝ)^(2*(j+1))*((d:ℝ)⁻¹)^(j+1) := power_summable hd fun j =>
    (abs_of_nonneg (by positivity)).trans_le (pw j)
  have S0 : 0 < S := sS.tsum_pos (fun j => mul_nonneg (sub_nonneg.2 (pw j)) (by positivity)) 0
    (mul_pos (sub_pos.2 (pow_lt_one₀ r0 hr (by simp))) (by positivity))
  let α := √c
  let β := √S
  have hβ : 0 < β := Real.sqrt_pos.2 S0
  have a2 : α^2 = c := Real.sq_sqrt c0
  have b2 : β^2 = S := Real.sq_sqrt S0.le
  have total1 : ∑' j : ℕ, (1:ℝ)^2*((d:ℝ)⁻¹)^(j+1) = α^2+β^2 := by
    rw [a2, b2, ← sc.tsum_add sS]; exact tsum_congr fun j => by ring
  have cb := smoothed_continuous mQ hQ cQ hβ
  have one : ∀ j : ℕ, |(1:ℝ)| ≤ 1 := fun _ => by simp
  have la := refresh_sums hd (r*r) one one total1 total1 (α := α) (α' := α) (by
    refine Eq.trans (tsum_congr fun j => ?_) (a2.symm.trans (sq α))
    push_cast; ring)
  have lb := refresh_sums hd r (a := fun j => (r:ℝ)^(j+1)) (M := 1) (fun j =>
    (abs_of_nonneg (by positivity)).trans_le (pow_le_one₀ r0 hr.le)) one (α := α) (β := 0) (α' := α) (β' := β) (by
    rw [a2, zero_pow two_ne_zero, add_zero]; exact tsum_congr fun j => by ring) total1 (by
    rw [← sq, a2]; exact tsum_congr fun j => by ring)
  have Z (n : ℕ) (hn : (d:ℝ) < n) (A : Sample n) : pathSum d 0 n A = weighted d (fun _ => 1) n A := by
    simp only [pathSum, keep_zero hn.le, weighted, one_mul]; rfl
  -- the limit of the three terms
  let m := ∫ x, gaussSmoothed Q β (α*x)^2 ∂gaussianReal 0 1
  have mB := cb.measurable
  have bB := smoothed_bound hQ β
  have good := normals_good cQ hβ α
  obtain ⟨ea, eb, ec⟩ := normals_means mQ hQ cQ hβ α
  have ta := law_mean la (f := fun x => Q x.1*Q x.2) (by fun_prop) (pair_product_bound hQ hQ) (by
    filter_upwards [good] with g ⟨h1, h2⟩
    exact (ContinuousAt.comp (g := Q) (f := Prod.fst) h1 continuousAt_fst).mul
      (ContinuousAt.comp (g := Q) (f := Prod.snd) h2 continuousAt_snd))
  have tb := law_mean lb (f := fun x => gaussSmoothed Q β x.1*Q x.2) (by fun_prop) (pair_product_bound bB hQ) (by
    filter_upwards [good] with g ⟨_, h2⟩
    exact (cb.continuousAt.comp continuousAt_fst).mul (ContinuousAt.comp (g := Q) (f := Prod.snd) h2 continuousAt_snd))
  have tc := law_mean lb (f := fun x => gaussSmoothed Q β x.1*gaussSmoothed Q β x.1) (by fun_prop)
    (fun x => pair_product_bound bB bB (x.1, x.1)) (.of_forall fun g => by fun_prop)
  rw [ea] at ta
  rw [eb] at tb
  rw [ec] at tc
  have t := (ta.sub (tb.const_mul 2)).add tc
  rw [show m-2*m+m = 0 by ring] at t
  refine t.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  let f (A : Sample n) : ℝ := Q (weighted d (fun _ => 1) n A)
  let b (A : Sample n) : ℝ := gaussSmoothed Q β (weighted d (fun j => (r:ℝ)^(j+1)) n A)
  have eB (A : Sample n) : refreshPrediction d Q r n A = b A := rfl
  simp only [Z n hn, eB]
  have e1 := refresh_square (r := r) dp hn f
  have e2 := refresh_pairing (d := d) (r := r) b f
  have e3 : ∫ ω, b ω.1*b ω.1 ∂refreshLaw d r n = ∫ A, b A*b A ∂graphLaw d n := by
    have e := refresh_pairing (d := d) (r := r) (fun A => b A*b A) fun _ => 1
    simpa [refreshMean] using e
  change (∫ ω, f ω.1*f (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d (r*r) n)-
    2*(∫ ω, b ω.1*f (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d r n)+(∫ ω, b ω.1*b ω.1 ∂refreshLaw d r n) =
      ∫ A, (refreshMean d r n f A-b A)^2 ∂graphLaw d n
  rw [← e1, e2, e3, ← integral_const_mul, ← FiniteMean.sub, ← FiniteMean.add]
  exact congrArg _ (funext fun A => by ring)

/-- **Prediction after a fixed refresh.** Let Q be bounded, measurable and continuous at almost every value of the
limiting path sum, and let the conditional means of Y_n - Q(Z_0) tend to zero in L² at all diverging times. Then the mean
of Y_n after a refresh with a fixed retention r < 1 is predicted by the path sums. -/
theorem refresh_forecast (hd : 1 < (d:ℝ)) {Y : ∀ n, Sample n → ℝ} (mQ : Measurable Q) (hQ : ∀ x, |Q x| ≤ B)
    (cQ : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt Q x.1)
    (small : ∀ h : ℕ → ℝ≥0∞, Tendsto h atTop (𝓝 ∞) → Tendsto (fun n =>
      ∫ B, condMean d (h n) n (fun A => Y n A-Q (pathSum d 0 n A)) B^2 ∂bernoulliMatrix n (keep d (h n) n)) atTop (𝓝 0)) :
    RefreshForecast d Y Q := by
  intro r hr
  have cQ' : ∀ᵐ x, ContinuousAt Q x := by
    refine (gaussianReal_absolutelyContinuous' 0 (v := (1/((d:ℝ)-1)).toNNReal) (by simpa using hd)).ae_le ?_
    rw [← Closing.gaussPair_fst hd]
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_of_continuousAt Q)).2 cQ
  have t := ((refresh_small (by exact_mod_cast zero_lt_one.trans hd) small hr).const_mul 2).add
    ((refresh_score hd mQ hQ cQ' r hr).const_mul 2)
  rw [mul_zero, add_zero] at t
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) t
  rw [← integral_const_mul, ← integral_const_mul, ← FiniteMean.add]
  refine FiniteMean.mono fun A => ?_
  rw [refreshMean_sub]
  linarith [sq_nonneg (refreshMean d r n (Y n) A-refreshMean d r n (fun A => Q (pathSum d 0 n A)) A-
    (refreshMean d r n (fun A => Q (pathSum d 0 n A)) A-refreshPrediction d Q r n A))]

/-- **Fixed refresh for a test of finitely many statistics.** -/
theorem refresh_predicts (hd : 1 < (d:ℝ)) {Y : ∀ n, Sample n → ℝ} {V : ℝ} {L : ℝ≥0∞ → ℝ} (P : Predicts d Y Q V L)
    (mQ : Measurable Q) (hQ : ∀ x, |Q x| ≤ B) (cQ : ∀ᵐ x ∂Limit.pairLaw d, ContinuousAt Q x.1) :
    RefreshForecast d Y Q :=
  refresh_forecast hd mQ hQ cQ fun h t => P.infinite ▸ (P.norm h ∞ t).1

/-- **Fixed refresh for a test of countably many statistics**, under the hypotheses of `count_prediction`. -/
theorem count_refresh {Γ J : Type} [Fintype Γ] [Countable J] {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}
    (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) {a : J → Γ} {s : J → Statistic}
    (ok : ∀ j, (s j).Fits (v (a j))) (hd : 1 < (d:ℝ)) {Y : (J → ℝ) → ℝ} (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
    (cY : ∀ᵐ x ∂Limit.pairLaw d, ∀ᵐ y ∂(splitLimit d v a s (fun _ => (0 : Fin 1)) (fun _ _ => 0) x.1 : Measure (J → ℝ)),
      ContinuousAt Y y) :
    RefreshForecast d (fun n A => Y fun j => (s j).graph d z (a j) n A) (testMean d v a s Y) :=
  refresh_predicts hd (count_prediction S ok hd mY hB cY) (testMean_measurable S ok mY) (testMean_bound hB)
    (testMean_continuousAt S ok mY hB cY)

/-- **Fixed refresh for a test of the windows**, under the hypotheses of `edge_prediction`. -/
theorem refresh_windows {Γ J : Type} [Fintype Γ] [Countable J] {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}
    (S : ∀ (ι : Type) [Fintype ι], Splits (ι := ι) d v z D) (C : Critical d v z D (Fin 1)) (hd : 1 < (d:ℝ)) {a : J → Γ}
    {q : J → View} (ok : ∀ j, ViewFits (v (a j)) (q j)) {Y : (J → ℝ) → ℝ} (mY : Measurable Y) (hB : ∀ y, |Y y| ≤ B)
    (cY : ∀ᵐ x ∂experiment d v D, ContinuousWithinAt Y (attainable d v z a q) (readAll d a q x.1.1 x.2)) :
    RefreshForecast d (fun n A => Y (observe d z a q n A)) (forecast d v D a q Y) := by
  obtain ⟨P, c⟩ := predicts_within S C ok (attainable_full a q) hd (attainable_graph a q) mY hB cY
  have e := testMean_views S C ok mY
  exact refresh_predicts hd P (e ▸ testMean_measurable S ok mY) (e ▸ testMean_bound hB) c

end SparseEdge.Prediction
