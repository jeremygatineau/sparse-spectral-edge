module

public import SparseEdge.Prediction.WindowsSplits
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section


/-! # The windows of the completions at all times

The restriction h_n ≤ T = n^(1/16) in `completions_early` is removed. For h_n → H < ∞ it holds eventually. Let h_n → ∞
and h'_n = min(h_n, T). The limiting copies at H = ∞ are independent, so the variance of the conditional mean of any
bounded continuous function of the views tends to zero along h'_n. This variance decreases in time, so it also tends to
zero along h_n. The characteristic function of the views of all copies then factorizes in the limit, with the same
factors at h_n and h'_n, since each completion has the law of the graph at every time (`completions_long`).

`critical_of_splits` collects all parts of `Critical`. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open MicroLaw.Closing MicroLaw.Process Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent Perron
open MicroLaw MicroLaw.Drift
open SingularValues (bernoulliMatrix edgeProb)


/-! ### Products over the completions -/

private lemma unit_prod_diff {ι : Type*} (s : Finset ι) {f g : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i-∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      show ∀ x y u v : ℂ, x*u-y*v = (x-y)*u+y*(u-v) from fun _ _ _ _ => by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf i
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hg a)).trans ih

section finite
variable {n : ℕ} {ι : Type*} [Fintype ι] {d : ℝ≥0} {h : ℝ≥0∞}

/-- The variance of the conditional mean given the retained graph. -/
def condVar (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) (f : Sample n → ℝ) : ℝ :=
  ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n)-(∫ A, f A ∂graphLaw d n)^2

private lemma condVar_eq (f : Sample n → ℝ) :
    condVar d h n f = Var[condMean d h n f; bernoulliMatrix n (keep d h n)] := by
  rw [variance_eq_sub (.of_discrete), condMean_mean]; rfl

private lemma condVar_dist (f : Sample n → ℝ) :
    ∫ B, |condMean d h n f B-∫ A, f A ∂graphLaw d n| ∂bernoulliMatrix n (keep d h n) ≤ √(condVar d h n f) := by
  have e := (condVar_eq (d := d) (h := h) f).symm
  have a := variance_nonneg (fun B => |condMean d h n f B-∫ A, f A ∂graphLaw d n|) (bernoulliMatrix n (keep d h n))
  rw [variance_eq_sub (.of_discrete)] at a
  rw [variance_eq_integral (.of_discrete), condMean_mean] at e
  simp only [Pi.pow_apply, sq_abs, e] at a
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **The mean of a product over the completions** differs from the product of the means by at most the sum of the
standard deviations of the conditional means. -/
private lemma product_split {f : ι → Sample n → ℂ} (hf : ∀ i A, ‖f i A‖ ≤ 1) :
    ‖∫ ω, ∏ i, f i (completion i ω) ∂copiesLaw d h ι n-∏ i, ∫ A, f i A ∂graphLaw d n‖ ≤
      ∑ i, (√(condVar d h n fun A => (f i A).re)+√(condVar d h n fun A => (f i A).im)) := by
  let Φ (i : ι) (B : Sample n) : ℂ := ∫ C, f i (fill B C) ∂bernoulliMatrix n (fresh (keep d h n) (edgeProb d n))
  have e : ∫ ω, ∏ i, f i (completion i ω) ∂copiesLaw d h ι n = ∫ B, ∏ i, Φ i B ∂bernoulliMatrix n (keep d h n) := by
    rw [copiesLaw, integral_prod _ .of_finite]
    exact integral_congr_ae (.of_forall fun B => integral_fintype_prod_eq_prod fun i C => f i (fill B C))
  have b {μ : Measure (Sample n)} [IsProbabilityMeasure μ] {g : Sample n → ℂ} (hg : ∀ A, ‖g A‖ ≤ 1) :
      ‖∫ A, g A ∂μ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hg)
  have c : ∏ i, ∫ A, f i A ∂graphLaw d n = ∫ _, ∏ i, ∫ A, f i A ∂graphLaw d n ∂bernoulliMatrix n (keep d h n) := by simp
  rw [e, c, ← integral_sub .of_finite .of_finite]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono .of_finite .of_finite fun B =>
    unit_prod_diff Finset.univ (fun i => b fun A => hf i _) fun i => b (hf i)).trans ?_)
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine Finset.sum_le_sum fun i _ => (integral_mono .of_finite .of_finite fun B =>
    Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [integral_add .of_finite .of_finite]
  have r {μ : Measure (Sample n)} [IsProbabilityMeasure μ] (g : Sample n → ℂ) :
      (∫ A, g A ∂μ).re = ∫ A, (g A).re ∂μ ∧ (∫ A, g A ∂μ).im = ∫ A, (g A).im ∂μ :=
    ⟨(Complex.reCLM.integral_comp_comm .of_finite).symm, (Complex.imCLM.integral_comp_comm .of_finite).symm⟩
  refine add_le_add ((integral_congr_ae (.of_forall fun B => ?_)).trans_le (condVar_dist _))
    ((integral_congr_ae (.of_forall fun B => ?_)).trans_le (condVar_dist _))
  · exact congrArg abs (congrArg₂ (·-·) (r _).1 (r _).1)
  · exact congrArg abs (congrArg₂ (·-·) (r _).2 (r _).2)

/-- With two completions the variance is a difference of means over the completions. -/
private lemma condVar_pair {i i' : ι} (ne : i ≠ i') (f : Sample n → ℝ) : condVar d h n f =
    ∫ ω, f (completion i ω)*f (completion i' ω) ∂copiesLaw d h ι n-(∫ ω, f (completion i ω) ∂copiesLaw d h ι n)^2 := by
  classical
  have p := completion_prod (d := d) (h := h) (fun _ => 1) (fun j : ι => if j = i ∨ j = i' then f else fun _ => 1)
  have e (j : ι) (B : Sample n) : condMean d h n (if j = i ∨ j = i' then f else fun _ => 1) B =
      if j = i ∨ j = i' then condMean d h n f B else 1 := by split_ifs <;> simp [condMean_const]
  have two (g : ι → ℝ) : ∏ j, (if j = i ∨ j = i' then g j else 1) = g i*g i' := by
    rw [← Finset.prod_filter, show (Finset.univ.filter fun j => j = i ∨ j = i') = {i, i'} by ext; simp,
      Finset.prod_pair ne]
  simp only [e, ite_apply, two, one_mul] at p
  rw [condVar, p, ← (completion_law d h n i).map_eq, integral_map (completion_law d h n i).aemeasurable (by fun_prop)]
  simp only [sq]

end finite

/-! ### Two copies in the limit -/

private lemma two_law {Γ ι E : Type*} [Fintype Γ] [Fintype ι] [MeasurableSpace E] (μ : Γ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {i i' : ι} (ne : i ≠ i') :
    MeasurePreserving (fun x : Γ → ι → E => ((fun r => x r i), fun r => x r i'))
      (Measure.pi fun r => Measure.pi fun _ : ι => μ r) ((Measure.pi μ).prod (Measure.pi μ)) := by
  refine (measurePreserving_arrowProdEquivProdArrow E E Γ μ μ).comp (measurePreserving_pi _ _ fun r =>
    (⟨by fun_prop, ?_⟩ : MeasurePreserving (fun y : ι → E => (y i, y i')) _ _))
  have ind := (iIndepFun_pi (μ := fun _ : ι => μ r) (X := fun _ => id) fun _ => aemeasurable_id).indepFun ne
  refine ((indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply i').aemeasurable).1 ind).trans ?_
  exact congrArg₂ Measure.prod (measurePreserving_eval _ i).map_eq (measurePreserving_eval _ i').map_eq

/-- Two copies are uncorrelated under a product law. -/
private lemma pair_product_mean {Γ ι E : Type*} [Fintype Γ] [Fintype ι] [MeasurableSpace E] (μ : Γ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {i i' : ι} (ne : i ≠ i') {g : (Γ → E) → ℝ} (mg : Measurable g) :
    ∫ x, g (fun r => x r i)*g (fun r => x r i') ∂Measure.pi (fun r => Measure.pi fun _ : ι => μ r) =
      (∫ x, g (fun r => x r i) ∂Measure.pi (fun r => Measure.pi fun _ : ι => μ r))^2 := by
  have law := two_law μ ne
  have l := measurePreserving_fst.comp law
  have one := integral_map (f := g) l.aemeasurable mg.aestronglyMeasurable
  have two := integral_map (f := fun x : (Γ → E) × (Γ → E) => g x.1*g x.2) law.aemeasurable (by fun_prop)
  rw [l.map_eq] at one
  rw [law.map_eq, integral_prod_mul g g, ← sq, one] at two
  exact two.symm

private lemma own_mean_limit {E Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω'] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ∀ n, Ω n → E} {Y : Ω' → E}
    (T : TendstoInDistribution X atTop Y P Q) (G : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, G (X n x) ∂P n) atTop (𝓝 (∫ y, G (Y y) ∂Q)) := by
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 T.tendsto G
  simp only [ProbabilityMeasure.coe_mk] at t
  rw [integral_map T.aemeasurable_limit G.continuous.measurable.aestronglyMeasurable] at t
  exact t.congr fun n => integral_map (T.forall_aemeasurable n) G.continuous.measurable.aestronglyMeasurable

/-- The mean of a function of finitely many independent variables depends only on the laws of what it reads. -/
private lemma read_congr {Γ E J : Type*} [Fintype Γ] [MeasurableSpace E] {ρ ρ' : Γ → Measure E}
    [∀ r, IsProbabilityMeasure (ρ r)] [∀ r, IsProbabilityMeasure (ρ' r)] {R : Γ → E → J → ℝ}
    (mR : ∀ r, Measurable (R r))
    (h : ∀ r, (ρ r).map (R r) = (ρ' r).map (R r)) (a : J → Γ) {F : (J → ℝ) → ℝ} (mF : Measurable F) :
    ∫ x, F (fun j => R (a j) (x (a j)) j) ∂Measure.pi ρ = ∫ x, F (fun j => R (a j) (x (a j)) j) ∂Measure.pi ρ' := by
  have e (ρ : Γ → Measure E) [∀ r, IsProbabilityMeasure (ρ r)] : ∫ x, F (fun j => R (a j) (x (a j)) j) ∂Measure.pi ρ =
      ∫ u, F (fun j => u (a j) j) ∂Measure.pi fun r => (ρ r).map (R r) := by
    have prob (r) := (Measure.isProbabilityMeasure_map_iff (μ := ρ r) (mR r).aemeasurable).2 inferInstance
    rw [← Measure.pi_map_pi fun r => (mR r).aemeasurable, integral_map (φ := fun (x : Γ → E) r => R r (x r))
      (f := fun u : Γ → J → ℝ => F fun j => u (a j) j)
      (Measurable.of_eval fun r => (mR r).comp (measurable_pi_apply r)).aemeasurable
      (mF.comp (by fun_prop)).aestronglyMeasurable]
  rw [e, e, funext h]

/-! ### Characters -/

/-- The character of a finite family of reals. -/
private def chr {I : Type*} [Fintype I] (s y : I → ℝ) : ℂ := Complex.exp ((∑ i, s i*y i : ℝ)*Complex.I)

private lemma chr_law {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → I → ℝ}
    (m : AEMeasurable X P) (t : EuclideanSpace ℝ I) :
    charFun (P.map fun x => WithLp.toLp 2 (X x)) t = ∫ x, chr t.ofLp (X x) ∂P := by
  have c : Continuous (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by fun_prop
  rw [charFun_apply, integral_map (φ := fun x => WithLp.toLp 2 (X x)) (c.measurable.comp_aemeasurable m) (by fun_prop)]
  simp [chr, PiLp.inner_apply]

/-! ### Long times -/

variable {Γ ι : Type} [Fintype Γ] [Fintype ι] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks}
  (S : ∀ {Γ : Type} [Fintype Γ] {v : Γ → ℂ} {z : ℕ → Γ → ℂ}, Directions v z → Splits (ι := ι) d v z D)
include S

/-- At τ = ∞ the windows of the copies may be replaced by independent windows. -/
private lemma top_mean {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι)
    (ok : ∀ j, ViewFits (v (a j)) (q j)) {F : (J → ℝ) → ℝ} (mF : Measurable F) :
    ∫ x, F (fun j => (q j).read d 0 (x.2 (a j) (k j))) ∂experimentCopies d v D ∞ =
      ∫ x, F (fun j => (q j).read d 0 (x (a j) (k j))) ∂Measure.pi fun r => Measure.pi fun _ : ι =>
        (joint (Limit.symmetry_cases (v r)) D : Measure Window) := by
  classical
  let Q (r : Γ) (j : J) := if a j = r then q j else View.trace 1 one_pos
  have okQ (r j) : (Q r j).allowed (symmetry (v r)) := by
    unfold Q; split_ifs with e
    · exact e ▸ valid (ok j)
    · exact trivial
  have t := read_congr (fun r => .of_eval fun j => ((Q r j).continuous d 0).measurable.comp (measurable_pi_apply (k j)))
    (fun r => gaussian_independence S (Limit.symmetry_cases _) (Q r) k (okQ r) 0) a mF
  simp only [Q, ↓reduceIte] at t
  refine (integral_fun_snd (μ := Limit.pairLaw d) fun x : Γ → ι → Window =>
    F fun j => (q j).read d 0 (x (a j) (k j))).trans ?_
  rw [probReal_univ, one_smul]
  exact t

variable (dir : Directions v z) (hd : 1 < (d:ℝ)) {h : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hh : Tendsto h atTop (𝓝 H))
include dir hd hh

private lemma early_mean {J : Type} [Countable J] (top : H = ∞) (le : ∀ n, h n ≤ ENNReal.ofReal (time n)) (a : J → Γ)
    (q : J → View) (k : J → ι) (ok : ∀ j, ViewFits (v (a j)) (q j)) (own : ∀ j, OwnView (q j)) (G : (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (fun j => observe d z a q n (completion (k j) ω) j) ∂copiesLaw d (h n) ι n) atTop
      (𝓝 (∫ x, G (fun j => (q j).read d 0 (x (a j) (k j))) ∂Measure.pi fun r => Measure.pi fun _ : ι =>
        (joint (Limit.symmetry_cases (v r)) D : Measure Window))) := by
  have sc : scaled d H = ∞ := top ▸ ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  have t := own_mean_limit (completions_early S dir hd k ok hh le own) G
  rwa [sc, top_mean S a q k ok G.continuous.measurable] at t

/-- **Conditional means of own views lose their variance** if h_n → ∞. -/
private lemma own_variance_small {i i' : ι} (ne : i ≠ i') {J : Type} [Countable J] (top : H = ∞) (a : J → Γ) (q : J → View)
    (ok : ∀ j, ViewFits (v (a j)) (q j)) (own : ∀ j, OwnView (q j)) (F : (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => condVar d (h n) n fun A => F (observe d z a q n A)) atTop (𝓝 0) := by
  let h' n := min (h n) (ENNReal.ofReal (time n))
  have big : Tendsto (fun n => ENNReal.ofReal (time n)) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp time_large
  have hh' : Tendsto h' atTop (𝓝 H) := by simpa [top] using hh.min big
  refine squeeze_zero (fun n => (variance_nonneg _ _).trans_eq (condVar_eq _).symm) (g := fun n =>
    condVar d (h' n) n fun A => F (observe d z a q n A))
    (fun n => sub_le_sub_right (condMean_sq_anti d n _ (min_le_left (h n) _)) _) ?_
  have le n : h' n ≤ ENNReal.ofReal (time n) := min_le_right _ _
  let μ (r : Γ) : Measure Window := joint (Limit.symmetry_cases (v r)) D
  let g (y : Γ → Window) : ℝ := F (readAll d a q 0 y)
  have mg : Measurable g := F.continuous.measurable.comp
    (.of_eval fun j => ((q j).continuous d 0).measurable.comp (measurable_pi_apply (a j)))
  have one : Tendsto (fun n => ∫ ω, F (observe d z a q n (completion i ω)) ∂copiesLaw d (h' n) ι n) atTop
      (𝓝 (∫ x, g (fun r => x r i) ∂Measure.pi fun r => Measure.pi fun _ : ι => μ r)) :=
    early_mean S dir hd hh' top le a q (fun _ => i) ok own F
  let P (l : Fin 2) : C(J × Fin 2 → ℝ, J → ℝ) := ⟨fun u j => u (j, l), by fun_prop⟩
  have two : Tendsto (fun n => ∫ ω, F (observe d z a q n (completion i ω))*F (observe d z a q n (completion i' ω))
      ∂copiesLaw d (h' n) ι n) atTop
      (𝓝 (∫ x, g (fun r => x r i)*g (fun r => x r i') ∂Measure.pi fun r => Measure.pi fun _ : ι => μ r)) :=
    early_mean S dir hd hh' top le (fun s : J × Fin 2 => a s.1) (fun s => q s.1)
      (fun s => if s.2 = 0 then i else i') (fun s => ok s.1) (fun s => own s.1)
      (F.compContinuous (P 0)*F.compContinuous (P 1))
  have t := two.sub (one.pow 2)
  rw [pair_product_mean μ ne mg, sub_self] at t
  exact t.congr fun n => (condVar_pair ne _).symm

/-- **The characteristic function of the views of all completions factorizes**, with factors independent of h. -/
private lemma chr_split [DecidableEq ι] {I : Type} [Fintype I] (top : H = ∞) (a : I → Γ) (q : I → View) (k : I → ι)
    (ok : ∀ i, ViewFits (v (a i)) (q i)) (own : ∀ i, OwnView (q i)) (t : I → ℝ) : Tendsto (fun n =>
      ∫ ω, chr t (fun j => observe d z a q n (completion (k j) ω) j) ∂copiesLaw d (h n) ι n-
        ∏ i, ∫ A, chr (fun j => if k j = i then t j else 0) (observe d z a q n A) ∂graphLaw d n) atTop (𝓝 0) := by
  let f (n : ℕ) (i : ι) (A : Sample n) := chr (fun j => if k j = i then t j else 0) (observe d z a q n A)
  have e (n : ℕ) (ω : Sample n × (ι → Sample n)) :
      chr t (fun j => observe d z a q n (completion (k j) ω) j) = ∏ i, f n i (completion i ω) := by
    simp only [f, chr, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [Finset.sum_comm]
    simp
  have b n i A : ‖f n i A‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  simp_rw [e]
  cases subsingleton_or_nontrivial ι with
  | inl s =>
    refine tendsto_const_nhds.congr fun n => (sub_eq_zero.2 ?_).symm
    cases isEmpty_or_nonempty ι with
    | inl => simp
    | inr w =>
      obtain ⟨i⟩ := w
      have u (g : ι → ℂ) : ∏ i, g i = g i := Fintype.prod_subsingleton _ i
      simp only [u]
      rw [← (completion_law d (h n) n i).map_eq, integral_map (completion_law d (h n) n i).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]
  | inr =>
    refine squeeze_zero_norm (fun n => product_split (b n)) ?_
    have key (i : ι) (F : ℝ → ℝ) (cF : Continuous F) (hF : ∀ x, ‖F x‖ ≤ 1) :
        Tendsto (fun n => √(condVar d (h n) n fun A =>
        F (∑ j, (if k j = i then t j else 0)*observe d z a q n A j))) atTop (𝓝 0) := by
      obtain ⟨i', ne⟩ := exists_ne i
      let G : (I → ℝ) →ᵇ ℝ := .ofNormedAddCommGroup (fun y => F (∑ j, (if k j = i then t j else 0)*y j))
        (by fun_prop) 1 fun _ => hF _
      have x := (own_variance_small S dir hd hh ne.symm top a q ok own G).sqrt
      rwa [Real.sqrt_zero] at x
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [← add_zero (0:ℝ)]
    simp only [f, chr, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact (key i Real.cos Real.continuous_cos Real.abs_cos_le_one).add
      (key i Real.sin Real.continuous_sin Real.abs_sin_le_one)

/-- Finite families of own views at h_n → ∞. -/
private lemma finite_long {I : Type} [Fintype I] (top : H = ∞) (a : I → Γ) (q : I → View) (k : I → ι)
    (ok : ∀ i, ViewFits (v (a i)) (q i)) (own : ∀ i, OwnView (q i)) : TendstoInDistribution
    (fun n ω j => observe d z a q n (completion (k j) ω) j) atTop (fun x j => (q j).read d 0 (x.2 (a j) (k j)))
    (fun n => copiesLaw d (h n) ι n) (experimentCopies d v D (scaled d H)) := by
  classical
  let h' n := min (h n) (ENNReal.ofReal (time n))
  have big : Tendsto (fun n => ENNReal.ofReal (time n)) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp time_large
  have hh' : Tendsto h' atTop (𝓝 H) := by simpa [top] using hh.min big
  have T := completions_early S dir hd k ok hh' (fun n => min_le_right _ _) own
  have c : Continuous (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by fun_prop
  have mX n : Measurable fun (ω : Sample n × (ι → Sample n)) j => observe d z a q n (completion (k j) ω) j :=
    .of_discrete
  suffices S : TendstoInDistribution (fun n ω => WithLp.toLp 2 fun j => observe d z a q n (completion (k j) ω) j) atTop
      (fun x => WithLp.toLp 2 fun j => (q j).read d 0 (x.2 (a j) (k j))) (fun n => copiesLaw d (h n) ι n)
      (experimentCopies d v D (scaled d H)) from
    S.continuous_comp (g := (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ)) (by fun_prop)
  refine .of_tendsto_charFun (fun n => (c.measurable.comp (mX n)).aemeasurable)
    (c.measurable.comp_aemeasurable T.aemeasurable_limit) fun t => ?_
  have l := (T.continuous_comp c).tendsto_charFun t
  have x := ((chr_split S dir hd hh top a q k ok own t.ofLp).sub
    (chr_split S dir hd hh' top a q k ok own t.ofLp)).add l
  rw [sub_zero, zero_add] at x
  refine x.congr fun n => ?_
  have e := chr_law (P := copiesLaw d (h' n) ι n) (mX n).aemeasurable t
  rw [chr_law (mX n).aemeasurable]
  refine (congrArg _ e).trans ?_
  ring

/-- **Completions at all times**, from each graph's own radius, for every h_n → H in [0,∞]. -/
theorem completions_long {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → ι)
    (ok : ∀ j, ViewFits (v (a j)) (q j)) (own : ∀ j, OwnView (q j)) : TendstoInDistribution
    (fun n ω j => observe d z a q n (completion (k j) ω) j) atTop (fun x j => (q j).read d 0 (x.2 (a j) (k j)))
    (fun n => copiesLaw d (h n) ι n) (experimentCopies d v D (scaled d H)) := by
  by_cases top : H = ∞
  · have mY : Measurable fun (x : Score × (Γ → ι → Window)) j => (q j).read d 0 (x.2 (a j) (k j)) := .of_eval fun j =>
      ((q j).continuous d 0).measurable.comp
        ((measurable_pi_apply (k j)).comp ((measurable_pi_apply (a j)).comp measurable_snd))
    exact (countable_limit (E := Unit) (X := fun n ω => ((), fun j => observe d z a q n (completion (k j) ω) j))
      (fun _ => .of_discrete) (measurable_const.prodMk mY) fun I _ w =>
        (finite_long S dir hd hh top (a ∘ w) (q ∘ w) (k ∘ w) (fun _ => ok _)
          fun _ => own _).continuous_comp (g := fun y => ((), y)) (by fun_prop)).continuous_comp continuous_snd
  · have big : Tendsto (fun n => ENNReal.ofReal (time n)) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp time_large
    have hh' : Tendsto (fun n => min (h n) (ENNReal.ofReal (time n))) atTop (𝓝 H) := by simpa using hh.min big
    have T := completions_early S dir hd k ok hh' (fun n => min_le_right _ _) own
    refine ⟨fun n => (Measurable.of_discrete).aemeasurable, T.aemeasurable_limit, T.tendsto.congr' ?_⟩
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_top_iff_ne_top.2 top)
    filter_upwards [hh.eventually (gt_mem_nhds hb), big.eventually (lt_mem_nhds hb')] with n h1 h2
    have e : min (h n) (ENNReal.ofReal (time n)) = h n := min_eq_left (h1.trans h2).le
    exact Subtype.ext (by simp only [e])

omit hh in
/-- **The limits for completions** follow from the theorem on successive splits. -/
theorem critical_of_splits : Critical d v z D ι where
  gaussian _ kind q k ok p _ _ _ hm ht := gaussian_limits S kind q k ok p hm ht
  equal _ kind := gaussian_equal kind D
  independent _ kind q k ok p := gaussian_independence S kind q k ok p
  completions _ _ k ok own _ _ hh := completions_long S dir hd hh _ _ k ok own
  scores _ _ k ok _ _ hh le := completions_scores S dir hd k ok hh le

end SparseEdge.Prediction
