module

public import SparseEdge.Prediction.WindowsCountable
public import SparseEdge.Prediction.Statement
public import SparseEdge.Assembly.Products
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! # General facts on convergence in law

The means of a bounded function converge if it is continuous at almost every point of the limit (`law_mean`). A change
which tends to zero in probability does not change the limit (`law_change`, `law_change_first`), and it changes a bounded
function which is almost surely continuous by o(1) in L² (`law_agree`). Bounded random vectors converge in law if all
their mixed moments converge. The limiting moments determine the limit among all laws (`law_of_moments`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

private lemma clamp {C x : ℝ} (h : |x| ≤ C) : max (-C) (min C x) = x := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- **Mapping theorem.** Convergence in law gives the convergence of the means of a bounded function which is continuous
at almost every point of the limit. -/
theorem law_mean {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {X : ∀ n, Ω n → E} {Y : Ω' → E} (h : TendstoInDistribution X atTop Y P Q) {f : E → ℝ} (mf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (cf : ∀ᵐ y ∂Q, ContinuousAt f (Y y)) :
    Tendsto (fun n => ∫ x, f (X n x) ∂P n) atTop (𝓝 (∫ y, f (Y y) ∂Q)) := by
  have cf := (ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt f)).2 cf
  have key : TendstoInDistribution (fun n => f ∘ X n) atTop (f ∘ Y) P Q := by
    refine ⟨fun n => mf.comp_aemeasurable (h.forall_aemeasurable n), mf.comp_aemeasurable h.aemeasurable_limit,
      tendsto_of_forall_isClosed_limsup_le' fun K hK => ?_⟩
    simp only [ProbabilityMeasure.coe_mk, ← AEMeasurable.map_map_of_aemeasurable mf.aemeasurable h.aemeasurable_limit,
      ← AEMeasurable.map_map_of_aemeasurable mf.aemeasurable (h.forall_aemeasurable _),
      Measure.map_apply mf hK.measurableSet]
    refine (limsup_le_limsup (.of_forall fun _ => measure_mono subset_closure)).trans
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto isClosed_closure).trans (measure_mono_ae ?_))
    filter_upwards [cf] with z hz hj
    by_contra hn
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hj _ (hz.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hn))
    exact hw hw'
  let c : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => max (-C) (min C x)) (by fun_prop) |C| fun x => by
    rw [Real.norm_eq_abs, abs_le]
    grind
  have B := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ key.forall_aemeasurable
    key.aemeasurable_limit).1 key c
  simpa [c, clamp (hC _)] using B

/-- **A change which tends to zero in probability** does not change the limit in law. -/
theorem law_change {E : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X X' : ∀ n, Ω n → E} {Y : Ω' → E} (h : TendstoInDistribution X atTop Y P Q) (mX : ∀ n, Measurable (X n))
    (mX' : ∀ n, Measurable (X' n)) (mY : Measurable Y)
    (small : Tendsto (fun x : Σ n, Ω n => X' x.1 x.2-X x.1 x.2) (inProbability P atTop) (𝓝 0)) :
    TendstoInDistribution X' atTop Y P Q := by
  refine limit_of_lipschitz mX' mY fun F L hL => ?_
  have t := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable h.aemeasurable_limit).1 h F
  have int {Z : ∀ n, Ω n → E} (hZ : ∀ n, Measurable (Z n)) (n) : Integrable (fun x => F (Z n x)) (P n) :=
    .of_bound (F.continuous.measurable.comp (hZ n)).aestronglyMeasurable ‖F‖ (.of_forall fun _ => F.norm_coe_le_norm _)
  suffices s : Tendsto (fun n => ∫ x, (F (X' n x)-F (X n x)) ∂P n) atTop (𝓝 0) by
    refine (zero_add (∫ y, F (Y y) ∂Q) ▸ s.add t).congr fun n => ?_
    rw [integral_sub (int mX' n) (int mX n), sub_add_cancel]
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  have ev := eventually_inProbability.1 (Metric.tendsto_nhds.1 small (ε/(2*(L+1))) (by positivity))
  have lim := (ev.const_mul (2*‖F‖)).const_add (ε/2)
  rw [mul_zero, add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (half_lt_self he))] with n hn
  let S := {x : Ω n | ¬ dist (X' n x-X n x) 0 < ε/(2*(L+1))}
  have mS : MeasurableSet S := (measurableSet_lt (((mX' n).sub (mX n)).dist measurable_const) measurable_const).compl
  rw [dist_zero_right]
  refine ((norm_integral_le_integral_norm _).trans (integral_mono (f := fun x => ‖F (X' n x)-F (X n x)‖)
    ((int mX' n).sub (int mX n)).norm
    ((integrable_const (ε/2)).add ((integrable_const (2*‖F‖)).indicator mS)) fun x => ?_)).trans_lt
      ((le_of_eq ?_).trans_lt hn)
  · by_cases hx : x ∈ S
    · simp only [Pi.add_apply, indicator_of_mem hx]
      linarith [norm_sub_le (F (X' n x)) (F (X n x)), F.norm_coe_le_norm (X' n x), F.norm_coe_le_norm (X n x)]
    · simp only [Pi.add_apply, indicator_of_notMem hx, add_zero]
      have a := hL.dist_le_mul (X' n x) (X n x)
      have b : dist (X' n x) (X n x) < ε/(2*(L+1)) := by simpa [S, dist_eq_norm] using hx
      change dist (F (X' n x)) (F (X n x)) ≤ _
      refine a.trans ((mul_le_mul_of_nonneg_left b.le L.coe_nonneg).trans ?_)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [he]
  · rw [integral_add' (integrable_const _) ((integrable_const _).indicator mS), integral_indicator_const _ mS]
    simp [S, mul_comm]

/-- The same for finitely many of the variables of a countable family. -/
theorem law_change_first {K J : Type} [Fintype K] [Countable J] {U U' : ∀ n, Ω n → K → ℝ} {V : ∀ n, Ω n → J → ℝ}
    {Y : Ω' → (K → ℝ) × (J → ℝ)} (h : TendstoInDistribution (fun n x => (U n x, V n x)) atTop Y P Q)
    (mU : ∀ n, Measurable (U n)) (mU' : ∀ n, Measurable (U' n)) (mV : ∀ n, Measurable (V n)) (mY : Measurable Y)
    (small : ∀ k, Tendsto (fun x : Σ n, Ω n => U' x.1 x.2 k-U x.1 x.2 k) (inProbability P atTop) (𝓝 0)) :
    TendstoInDistribution (fun n x => (U' n x, V n x)) atTop Y P Q := by
  refine countable_limit (fun n => (mU' n).prodMk (mV n)) mY fun I _ w => ?_
  refine law_change (X := fun n x => (U n x, fun i => V n x (w i)))
    (h.continuous_comp (g := fun x : (K → ℝ) × (J → ℝ) => (x.1, fun i => x.2 (w i))) (by fun_prop))
    (fun n => by fun_prop) (fun n => by fun_prop) (by fun_prop) ?_
  have t := (tendsto_pi_nhds.2 small).prodMk_nhds (tendsto_const_nhds (x := (0 : I → ℝ)))
  refine (tendsto_congr fun x => ?_).1 t
  exact Prod.ext rfl (funext fun i => (sub_self (V x.1 x.2 (w i))).symm)

/-- If two real variables converge jointly to the same variable, then a bounded function which is almost surely
continuous at the limit has the same values at both, up to o(1) in L². -/
theorem law_agree {U V : ∀ n, Ω n → ℝ} {p : Ω' → ℝ}
    (h : TendstoInDistribution (fun n x => (U n x, V n x)) atTop (fun y => (p y, p y)) P Q) {f : ℝ → ℝ} (mf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (cf : ∀ᵐ y ∂Q, ContinuousAt f (p y)) :
    Tendsto (fun n => ∫ x, (f (U n x)-f (V n x))^2 ∂P n) atTop (𝓝 0) := by
  have t := law_mean h (f := fun u => (f u.1-f u.2)^2) (by fun_prop) (C := (C+C)^2) (fun u => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) 2) (by
    filter_upwards [cf] with y hy
    exact ((ContinuousAt.comp (g := f) (x := (p y, p y)) hy continuousAt_fst).sub
      (ContinuousAt.comp (g := f) (x := (p y, p y)) hy continuousAt_snd)).pow 2)
  simpa using t

/-! ### Mixed moments -/

section moments
variable {K : Type*} [Fintype K] {C : ℝ}

/-- The vectors with entries at most `C`. -/
abbrev box (K : Type*) [Fintype K] (C : ℝ) : Set (K → ℝ) := Metric.closedBall 0 C

private lemma mem_box (C0 : 0 ≤ C) {y : K → ℝ} : y ∈ box K C ↔ ∀ k, |y k| ≤ C := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg C0]; rfl

section one
variable {ρ : Measure (K → ℝ)} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ y ∂ρ, y ∈ box K C)
include hρ

private lemma box_integrable {F : (K → ℝ) → ℝ} (hF : Continuous F) : Integrable F ρ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : K → ℝ) C).exists_bound_of_continuousOn hF.continuousOn
  exact .of_bound hF.aestronglyMeasurable B (hρ.mono hB)

private lemma box_poly (p : MvPolynomial K ℝ) :
    ∫ y, MvPolynomial.eval y p ∂ρ = ∑ m ∈ p.support, p.coeff m*∫ y, ∏ k, y k^m k ∂ρ := by
  simp only [MvPolynomial.eval_eq']
  rw [integral_finsetSum _ fun m _ => box_integrable hρ (by fun_prop)]
  simp only [integral_const_mul]

private lemma box_near {F : (K → ℝ) → ℝ} (hF : Continuous F) {p : MvPolynomial K ℝ} {ε : ℝ}
    (hp : ∀ y ∈ box K C, |MvPolynomial.eval y p-F y| < ε) : |∫ y, MvPolynomial.eval y p ∂ρ-∫ y, F y ∂ρ| ≤ ε := by
  rw [← integral_sub (box_integrable hρ (MvPolynomial.continuous_eval p)) (box_integrable hρ hF)]
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := fun y => MvPolynomial.eval y p-F y)
    (hρ.mono fun y hy => (hp y hy).le)
end one

/-- Two laws on a box with the same mixed moments are equal. -/
private lemma box_ext {μ ν : ProbabilityMeasure (K → ℝ)} (hμ : ∀ᵐ y ∂(μ : Measure (K → ℝ)), y ∈ box K C)
    (hν : ∀ᵐ y ∂(ν : Measure (K → ℝ)), y ∈ box K C) {m : (K → ℕ) → ℝ} (mμ : HasMoments μ m) (mν : HasMoments ν m) :
    ν = μ := by
  suffices e : (ν : Measure (K → ℝ)) = μ from Subtype.ext e
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => eq_of_forall_dist_le fun ε he => ?_
  obtain ⟨p, hp⟩ := Assembly.polynomial_dense F.continuous C (half_pos he)
  have a := box_near hμ F.continuous hp
  have b := box_near hν F.continuous hp
  rw [box_poly hμ] at a
  rw [box_poly hν] at b
  simp only [(mμ _).2, (mν _).2] at a b
  rw [Real.dist_eq]
  grind

/-- A law whose moments are bounded by those of a box is supported in the box. -/
private lemma box_of_moments (C0 : 0 ≤ C) {μ ν : ProbabilityMeasure (K → ℝ)}
    (hμ : ∀ᵐ y ∂(μ : Measure (K → ℝ)), y ∈ box K C) {m : (K → ℕ) → ℝ} (mμ : HasMoments μ m) (mν : HasMoments ν m) :
    ∀ᵐ y ∂(ν : Measure (K → ℝ)), y ∈ box K C := by
  classical
  simp only [mem_box C0] at hμ ⊢
  refine ae_all_iff.2 fun k => ?_
  have pow (y : K → ℝ) (j : ℕ) : ∏ i, y i^(Pi.single k (2*j) : K → ℕ) i = |y k|^(2*j) := by
    rw [Finset.prod_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
    simp [pow_mul]
  have outside (R : ℝ) (hR : C < R) : ∀ᵐ y ∂(ν : Measure (K → ℝ)), |y k| < R := by
    have R0 := C0.trans_lt hR
    have le (j : ℕ) : (ν : Measure (K → ℝ)).real {y | R ≤ |y k|} ≤ ((C/R)^2)^j := by
      obtain ⟨i, e⟩ := mν (Pi.single k (2*j))
      have e' := (mμ (Pi.single k (2*j))).2
      simp only [pow] at i e e'
      have u : m (Pi.single k (2*j)) ≤ C^(2*j) := by
        rw [← e']
        have t := norm_integral_le_of_norm_le_const (μ := (μ : Measure (K → ℝ))) (f := fun y => |y k|^(2*j))
          (hμ.mono fun y hy => by
            rw [norm_pow, Real.norm_eq_abs, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy k) _)
        simpa using (le_abs_self _).trans t
      have t := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y => pow_nonneg (abs_nonneg (y k)) (2*j)) i (R^(2*j))
      rw [e] at t
      rw [← pow_mul, div_pow, le_div_iff₀ (by positivity), mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) (by positivity)) (t.trans u)
      exact pow_le_pow_left₀ R0.le hy _
    have z : (ν : Measure (K → ℝ)).real {y | R ≤ |y k|} = 0 :=
      le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) ((div_lt_one R0).2 hR) two_ne_zero)) le) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at z
    simpa [ae_iff] using z
  filter_upwards [ae_all_iff.2 fun j : ℕ => outside (C+1/(j+1)) (lt_add_of_pos_right _ (by positivity))] with y hy
  exact ge_of_tendsto' (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add C) fun j => (hy j).le

/-- **Mixed moments.** Bounded random vectors converge in law if all their mixed moments converge. The limit has the
limiting moments, and it is the only law with these moments. -/
theorem law_of_moments {X : ∀ n, Ω n → K → ℝ} (mX : ∀ n, Measurable (X n)) (hC : ∀ n x k, |X n x k| ≤ C)
    {m : (K → ℕ) → ℝ} (h : ∀ e : K → ℕ, Tendsto (fun n => ∫ x, ∏ k, X n x k^e k ∂P n) atTop (𝓝 (m e))) :
    ∃ μ : ProbabilityMeasure (K → ℝ), HasMoments μ m ∧ (∀ ν, HasMoments ν m → ν = μ) ∧
      TendstoInDistribution X atTop id P (μ : Measure (K → ℝ)) := by
  let R := |C|
  have R0 : 0 ≤ R := abs_nonneg C
  let ν n : ProbabilityMeasure (K → ℝ) := ⟨(P n).map (X n),
    (Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).2 inferInstance⟩
  have cl : IsClosed (box K R) := Metric.isClosed_closedBall
  have inb n : ∀ᵐ y ∂(ν n : Measure (K → ℝ)), y ∈ box K R :=
    (ae_map_iff (mX n).aemeasurable cl.measurableSet).2 (.of_forall fun x =>
      (mem_box R0).2 fun k => (hC n x k).trans (le_abs_self C))
  have e n {F : (K → ℝ) → ℝ} (hF : Continuous F) : ∫ y, F y ∂(ν n : Measure (K → ℝ)) = ∫ x, F (X n x) ∂P n :=
    integral_map (mX n).aemeasurable hF.aestronglyMeasurable
  have conv {F : (K → ℝ) → ℝ} (hF : Continuous F) : CauchySeq fun n => ∫ y, F y ∂(ν n : Measure (K → ℝ)) := by
    refine Metric.cauchySeq_iff'.2 fun ε he => ?_
    obtain ⟨p, hp⟩ := Assembly.polynomial_dense hF R (by positivity : 0 < ε/4)
    have t := tendsto_finsetSum p.support fun (s : K →₀ ℕ) _ => (h fun k => s k).const_mul (p.coeff s)
    have c := (t.congr fun n => ((box_poly (inb n) p).trans (Finset.sum_congr rfl fun s _ => by
      rw [e n (F := fun y => ∏ k, y k^s k) (by fun_prop)])).symm).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 c (ε/4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    have := box_near (inb n) hF hp
    have := box_near (inb N) hF hp
    rw [Real.dist_eq] at *
    grind
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (K → ℝ)) : Measure (K → ℝ)) | μ ∈ range ν} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ => ⟨_, isCompact_closedBall (0 : K → ℝ) R, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (le_of_eq (mem_ae_iff.1 (inb n))).trans zero_le
  obtain ⟨μ, _, s, hs, t⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq
    (x := ν) fun n => subset_closure (mem_range_self n)
  have law : TendstoInDistribution X atTop id P (μ : Measure (K → ℝ)) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n => (mX n).aemeasurable)
      aemeasurable_id).2 fun F => ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (conv F.continuous)
    have u := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t F
    exact tendsto_nhds_unique (hy.comp hs.tendsto_atTop) u ▸ hy.congr fun n => e n F.continuous
  have hμ : ∀ᵐ y ∂(μ : Measure (K → ℝ)), y ∈ box K R := by
    have l := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto t cl
    have one n : ((ν ∘ s) n : Measure (K → ℝ)) (box K R) = 1 :=
      (prob_compl_eq_zero_iff cl.measurableSet).1 (mem_ae_iff.1 (inb (s n)))
    simp only [one, limsup_const] at l
    exact (prob_compl_eq_zero_iff cl.measurableSet).2 (le_antisymm prob_le_one l)
  have mμ : HasMoments μ m := fun j => by
    refine ⟨box_integrable hμ (by fun_prop), ?_⟩
    let c (y : K → ℝ) (k : K) : ℝ := max (-R) (min R (y k))
    have cc : Continuous c := by fun_prop
    have cb y : c y ∈ box K R := (mem_box R0).2 fun k => abs_le.2 (by grind)
    have ce {y : K → ℝ} (hy : y ∈ box K R) : c y = y := funext fun k => clamp ((mem_box R0).1 hy k)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : K → ℝ) R).exists_bound_of_continuousOn
      (f := fun y : K → ℝ => ∏ k, y k^j k) (by fun_prop)
    have g := law_mean law (f := fun y => ∏ k, c y k^j k) (by fun_prop) (fun y => hB _ (cb y))
      (.of_forall fun y => (by fun_prop : Continuous fun y => ∏ k, c y k^j k).continuousAt)
    simp only [ce ((mem_box R0).2 fun k => (hC _ _ k).trans (le_abs_self C)), id] at g
    refine Eq.trans (integral_congr_ae (hμ.mono fun y hy => ?_)) (tendsto_nhds_unique g (h j))
    simp only [ce hy]
  exact ⟨μ, mμ, fun ν hν => box_ext hμ (box_of_moments R0 hμ mμ hν) mμ hν, law⟩

end moments

end SparseEdge.Prediction
