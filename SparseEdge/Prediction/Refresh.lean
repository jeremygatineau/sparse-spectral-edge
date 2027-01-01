module

public import SparseEdge.Prediction.Model
public import SparseEdge.Walks.PathCouplUniform

@[expose] public section


/-! # The laws of the completions

Each completion of the retained graph has the law of the original graph. Two of them have the law of a graph and its
refresh with the retention probability e^(-h/√n). All maps act on each entry separately, so each statement is an identity for three independent bits. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly
open Walks (PathCoupling.joint)

variable {n : ℕ} {ι : Type*}

/-! ### Entrywise maps -/

section Entries
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private abbrev entries (n : ℕ) (μ : Measure α) : Measure (Fin n → Fin n → α) :=
  Measure.pi fun _ => Measure.pi fun _ => μ

private lemma entries_map {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → β} (h : MeasurePreserving g μ ν) :
    MeasurePreserving (fun A i j => g (A i j)) (entries n μ) (entries n ν) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => h

/-- Two independent arrays with independent entries are one array of independent pairs. -/
lemma entries_zip (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : (Fin n → Fin n → α) × (Fin n → Fin n → β) => fun i j => (x.1 i j, x.2 i j))
      ((Measure.pi fun _ => Measure.pi fun _ => μ).prod (Measure.pi fun _ => Measure.pi fun _ => ν))
      (Measure.pi fun _ => Measure.pi fun _ => μ.prod ν) :=
  (measurePreserving_pi _ _ fun _ => (measurePreserving_arrowProdEquivProdArrow α β (Fin n)
    (fun _ => μ) (fun _ => ν)).symm).comp (measurePreserving_arrowProdEquivProdArrow (Fin n → α) (Fin n → β) (Fin n)
    (fun _ => Measure.pi fun _ => μ) (fun _ => Measure.pi fun _ => ν)).symm

/-- Measures on a finite space with the same integrals are equal. -/
lemma ext_mean [Finite α] [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : α → ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  refine Measure.ext_of_singleton fun a => ?_
  have := h (Set.indicator {a} 1)
  rwa [integral_indicator_one (measurableSet_singleton a), integral_indicator_one (measurableSet_singleton a),
    measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at this

end Entries

private abbrev coin (p : unitInterval) : Measure Bool := bernoulliMeasure true false p

private lemma coin_mean (p : unitInterval) (f : Bool → ℝ) : ∫ b, f b ∂coin p = p*f true+(1-p)*f false := by
  rw [integral_bernoulliMeasure]; simp

private lemma pair_mean (p : unitInterval) {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [Finite α] [MeasurableSingletonClass α] (f : Bool × α → ℝ) :
    ∫ x, f x ∂(coin p).prod μ = p*∫ a, f (true, a) ∂μ+(1-p)*∫ a, f (false, a) ∂μ := by
  rw [integral_prod _ .of_finite, coin_mean]

/-! ### Filling -/

lemma fresh_spec {r p : unitInterval} (h : r ≤ p) : (1-(r:ℝ))*(1-fresh r p) = 1-p := by
  unfold fresh
  split_ifs with c
  · have : (0:ℝ) < 1-r := sub_pos.2 (by exact_mod_cast c.2)
    simp only; field_simp; ring
  · have r1 : r = 1 := le_antisymm r.2.2 (not_lt.1 fun k => c ⟨h, k⟩)
    subst r1
    have : p = 1 := le_antisymm p.2.2 h
    simp [this]

/-- The union of two independent graphs. -/
lemma fill_law {r s p : unitInterval} (h : (1-(r:ℝ))*(1-s) = 1-p) :
    MeasurePreserving (fun x : Sample n × Sample n => fill x.1 x.2)
      ((bernoulliMatrix n r).prod (bernoulliMatrix n s)) (bernoulliMatrix n p) := by
  have bit : MeasurePreserving (fun x : Bool × Bool => x.1 || x.2) ((coin r).prod (coin s)) (coin p) := by
    refine ⟨.of_discrete, ext_mean fun f => ?_⟩
    rw [integral_map (by fun_prop) (by fun_prop), pair_mean r, coin_mean, coin_mean, coin_mean]
    simp only [Bool.true_or, Bool.false_or]
    linear_combination (f false-f true)*h
  exact (entries_map bit).comp (entries_zip (coin r) (coin s))

lemma fill_assoc (A B C : Sample n) : fill (fill A B) C = fill A (fill B C) := by
  funext i j; exact Bool.or_assoc _ _ _

/-- The retained graph and the completed graph are coupled as on common uniforms. -/
lemma fill_joint {r p : unitInterval} (h : r ≤ p) :
    MeasurePreserving (fun x : Sample n × Sample n => (fill x.1 x.2, x.1))
      ((bernoulliMatrix n r).prod (bernoulliMatrix n (fresh r p))) (Walks.PathCoupling.joint n p r) := by
  open Walks.PathCoupling in
  let g (u : unitInterval) := (bit p u, bit r u)
  have mg : Measurable g := (bit_meas p).prodMk (bit_meas r)
  have hr : (r:ℝ) ≤ p := h
  have bits : MeasurePreserving (fun x : Bool × Bool => (x.1 || x.2, x.1)) ((coin r).prod (coin (fresh r p)))
      ((volume : Measure unitInterval).map g) := by
    refine ⟨.of_discrete, ?_⟩
    have := (Measure.isProbabilityMeasure_map_iff (μ := (volume : Measure unitInterval)) mg.aemeasurable).2 inferInstance
    refine ext_mean fun f => ?_
    have low := integral_map (μ := (volume : Measure unitInterval)) (bit_meas r).aemeasurable
      (f := fun b : Bool => if b then (1:ℝ) else 0) (by fun_prop)
    have high := integral_map (μ := (volume : Measure unitInterval)) (bit_meas p).aemeasurable
      (f := fun b : Bool => if b then (1:ℝ) else 0) (by fun_prop)
    rw [bit_map, coin_mean] at low high
    have int (q : unitInterval) : Integrable (fun u => if bit q u then (1:ℝ) else 0) volume :=
      .of_bound ((measurable_of_finite (fun b : Bool => if b then (1:ℝ) else 0)).comp (bit_meas q)).aestronglyMeasurable
        1 (.of_forall fun u => by split_ifs <;> simp)
    have eq (u) : f (g u) = f (false, false)+(f (true, false)-f (false, false))*(if bit p u then (1:ℝ) else 0)
        +(f (true, true)-f (true, false))*(if bit r u then (1:ℝ) else 0) := by
      unfold g bit
      by_cases a : u < r
      · simp [a, a.trans_le h]
      · by_cases b : u < p <;> simp [a, b]
    rw [integral_map (by fun_prop) (by fun_prop), integral_map mg.aemeasurable (by fun_prop)]
    simp_rw [eq]
    rw [integral_add (f := fun u => f (false, false)+(f (true, false)-f (false, false))*(if bit p u then (1:ℝ) else 0))
        ((integrable_const _).add ((int p).const_mul _)) ((int r).const_mul _),
      integral_add (integrable_const _) ((int p).const_mul _), integral_const_mul, integral_const_mul, ← low, ← high,
      pair_mean, coin_mean, coin_mean]
    simp
    linear_combination (f (false, false)-f (true, false))*fresh_spec h
  have := (Measure.isProbabilityMeasure_map_iff (μ := (volume : Measure unitInterval)) mg.aemeasurable).2 inferInstance
  have a := (entries_map (n := n) bits).comp (entries_zip (coin r) (coin (fresh r p)))
  have b := entries_map (n := n) (mg.measurePreserving (volume : Measure unitInterval))
  refine ⟨.of_discrete, ?_⟩
  have split : Measurable fun M : Fin n → Fin n → Bool × Bool =>
      ((fun i j => (M i j).1 : Sample n), (fun i j => (M i j).2 : Sample n)) :=
    .of_discrete
  have a' := congrArg (Measure.map fun M : Fin n → Fin n → Bool × Bool =>
    ((fun i j => (M i j).1 : Sample n), (fun i j => (M i j).2 : Sample n))) (a.map_eq.trans b.map_eq.symm)
  rw [Measure.map_map split a.measurable, Measure.map_map split b.measurable] at a'
  exact a'

/-! ### The entry probabilities -/

variable {d : ℝ≥0} {h h' : ℝ≥0∞}

private lemma keep_value (hd : 0 < d) (hn : (d:ℝ) ≤ n) (hh : h ≠ ∞) : (keep d h n : ℝ) =
    d*Real.exp (-(h.toReal/√n))/(n-d+d*Real.exp (-(h.toReal/√n))) := by
  simp [keep, hh, tilt, show (0:ℝ) < d from hd, hn]

lemma edgeProb_value (hn : (d:ℝ) ≤ n) : (edgeProb d n : ℝ) = d/n := by
  change min ((d:ℝ)/n) 1 = _
  exact min_eq_left (div_le_one_of_le₀ hn (by positivity))

/-- The entry probability of the retained graph decreases in time. -/
lemma keep_anti (d : ℝ≥0) (n : ℕ) : Antitone fun h => keep d h n := by
  intro h h' hh
  change (keep d h' n : ℝ) ≤ keep d h n
  by_cases t : h' = ∞
  · rw [show keep d h' n = 0 by simp [keep, t]]; exact (keep d h n).2.1
  have t' : h ≠ ∞ := ne_top_of_le_ne_top t hh
  by_cases c : 0 < d ∧ (d:ℝ) ≤ n
  · rw [keep_value c.1 c.2 t, keep_value c.1 c.2 t']
    have d0 : (0:ℝ) < d := c.1
    have c2 := sub_nonneg.2 c.2
    have e : Real.exp (-(h'.toReal/√n)) ≤ Real.exp (-(h.toReal/√n)) := by
      have := ENNReal.toReal_mono t hh
      gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg d0.le c2) (sub_nonneg.2 e)]
  · have (s : ℝ) : tilt d s n = 0 := dite_eq_right c
    simp [keep, t, t', this]

lemma keep_zero (hn : (d:ℝ) ≤ n) : keep d 0 n = edgeProb d n := by
  rcases eq_or_ne d 0 with rfl | hd
  · ext; simp [keep, tilt, edgeProb]
  ext
  rw [keep_value (pos_iff_ne_zero.2 hd) hn (by simp), edgeProb_value hn]; simp

lemma keep_le (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) : keep d h n ≤ edgeProb d n := by
  by_cases hn : (d:ℝ) ≤ n
  · rw [← keep_zero hn]; exact keep_anti d n zero_le
  · have : keep d h n = 0 := by unfold keep tilt; split_ifs with a b <;> [rfl; exact (hn b.2).elim; rfl]
    rw [this]; exact unitInterval.nonneg'

/-- The correlation of two completions is e^(-h/√n). -/
lemma retention_spec (hn : (d:ℝ) < n) :
    (keep d h n : ℝ) < 1 ∧ (retention h n : ℝ)*(edgeProb d n*(1-keep d h n)) = keep d h n*(1-edgeProb d n) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : (keep 0 h n : ℝ) = 0 := by simp [keep, tilt]
    simp [this, edgeProb]
  by_cases t : h = ∞
  · simp [keep, retention, t]
  have d0 : (0:ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)
  have c := sub_pos.2 hn
  have n0 : (0:ℝ) < n := d0.trans hn
  rw [keep_value d0 hn.le t, edgeProb_value hn.le]
  simp only [retention, t, ite_false]
  have := Real.exp_pos (-(h.toReal/√n))
  constructor
  · rw [div_lt_one (by positivity)]; linarith
  · field_simp; ring

/-! ### Completions -/

variable [Fintype ι]

private lemma project (i : ι) : MeasurePreserving (fun ω : Sample n × (ι → Sample n) => (ω.1, ω.2 i)) (copiesLaw d h ι n)
    ((bernoulliMatrix n (keep d h n)).prod (bernoulliMatrix n (fresh (keep d h n) (edgeProb d n)))) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval _ i)

/-- **Each completion has the law of the original graph.** -/
theorem completion_law (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) (i : ι) :
    MeasurePreserving (completion (n := n) i) (copiesLaw d h ι n) (graphLaw d n) :=
  (fill_law (fresh_spec (keep_le d h n))).comp (project i)

/-- A completion and the retained graph have the law of the nested graphs on common uniforms. -/
theorem completion_joint (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) (i : ι) :
    MeasurePreserving (fun ω => (completion (n := n) i ω, ω.1)) (copiesLaw d h ι n)
      (Walks.PathCoupling.joint n (edgeProb d n) (keep d h n)) :=
  (fill_joint (keep_le d h n)).comp (project i)

lemma fresh_trans {a b c : unitInterval} (h : a ≤ b) (k : b ≤ c) :
    (1-(fresh a b:ℝ))*(1-fresh b c) = 1-fresh a c := by
  by_cases a1 : a = 1
  · subst a1
    have hb : b = 1 := le_antisymm b.2.2 h
    subst hb
    simp [fresh]
  · have : (0:ℝ) < 1-a := sub_pos.2 (lt_of_le_of_ne a.2.2 fun e => a1 (Subtype.ext e))
    refine mul_left_cancel₀ this.ne' ?_
    rw [← mul_assoc, fresh_spec h, fresh_spec k, fresh_spec (h.trans k)]

/-- **Two completions have the law of a graph and its refresh** with retention probability e^(-h/√n). -/
theorem pair_law (hn : (d:ℝ) < n) :
    (copiesLaw d h (Fin 2) n).map (fun ω => (completion 0 ω, completion 1 ω)) =
      (refreshLaw d (retention h n) n).map (fun ω => (ω.1, refresh ω.1 ω.2.1 ω.2.2)) := by
  obtain ⟨r1, rho⟩ := retention_spec (h := h) hn
  set r := keep d h n
  set p := edgeProb d n
  set s := fresh r p with hs
  set ρ := retention h n
  let f (x : Bool × Bool × Bool) := (x.1 || x.2.1, x.1 || x.2.2)
  let g (x : Bool × Bool × Bool) := (x.1, if x.2.1 then x.2.2 else x.1)
  have bits : ((coin r).prod ((coin s).prod (coin s))).map f =
      ((coin p).prod ((coin (unitInterval.symm ρ)).prod (coin p))).map g := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := (coin r).prod ((coin s).prod (coin s))) (f := f)
      (by fun_prop)).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := (coin p).prod ((coin (unitInterval.symm ρ)).prod
      (coin p))) (f := g) (by fun_prop)).2 inferInstance
    refine ext_mean fun F => ?_
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    simp only [pair_mean, coin_mean, f, g, Bool.true_or, Bool.false_or, ite_true, ite_false, Bool.false_eq_true,
      unitInterval.coe_symm_eq]
    have k := fresh_spec (keep_le d h n)
    change (1-(r:ℝ))*(1-s) = 1-p at k
    have q : (1-(r:ℝ)) ≠ 0 := (sub_pos.2 r1).ne'
    have s' : (s:ℝ) = 1-(1-p)/(1-r) := by field_simp; linear_combination -k
    have e : (p:ℝ)*(1-ρ) = p-r*(1-p)/(1-r) := by field_simp; linear_combination -rho
    have key : (1-(r:ℝ))*(s*(1-s)) = p*(1-ρ)*(1-p) := by rw [e, s']; field_simp; ring
    linear_combination (F (true,false)+F (false,true)-F (true,true)-F (false,false))*key
      +(F (false,false)-F (true,true))*k
  have := (Measure.isProbabilityMeasure_map_iff (μ := (coin r).prod ((coin s).prod (coin s))) (f := f)
      (by fun_prop)).2 inferInstance
  have hf : MeasurePreserving f ((coin r).prod ((coin s).prod (coin s))) _ := ⟨.of_discrete, rfl⟩
  have hg : MeasurePreserving g ((coin p).prod ((coin (unitInterval.symm ρ)).prod (coin p))) _ := ⟨.of_discrete, bits.symm⟩
  have a := (entries_map (n := n) hf).comp ((entries_zip _ _).comp (((MeasurePreserving.id _).prod
    ((entries_zip (coin s) (coin s)).comp (measurePreserving_finTwoArrow (bernoulliMatrix n s))))))
  have b := (entries_map (n := n) hg).comp ((entries_zip _ _).comp (((MeasurePreserving.id _).prod
    (entries_zip (coin (unitInterval.symm ρ)) (coin p)))))
  have split : Measurable fun M : Fin n → Fin n → Bool × Bool =>
      ((fun i j => (M i j).1 : Sample n), (fun i j => (M i j).2 : Sample n)) :=
    .of_discrete
  have c := congrArg (Measure.map fun M : Fin n → Fin n → Bool × Bool =>
    ((fun i j => (M i j).1 : Sample n), (fun i j => (M i j).2 : Sample n))) (a.map_eq.trans b.map_eq.symm)
  rw [Measure.map_map split a.measurable, Measure.map_map split b.measurable] at c
  exact c

end SparseEdge.Prediction
