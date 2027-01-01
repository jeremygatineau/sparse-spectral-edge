module

public import SparseEdgeSolution.NoiseSensitivity.Times

@[expose] public section


/-! # The limits for redrawn copies and completions -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (keep retention copiesLaw coupled experimentCopies scaled OwnView)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

variable {𝓔 : Family}
variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {D : Disks}

/-! ### The limiting experiment -/

lemma symmetry_eq (w : ℂ) : Closing.symmetry w = (fieldAt w).noise := by
  unfold Closing.symmetry fieldAt; split_ifs <;> rfl

lemma view_fits (w : ℂ) (C : Circle) (q : ℕ × Bool) : ViewFits w (view (fieldAt w) C q) := by
  obtain ⟨j, b⟩ := q
  cases b
  · trivial
  · unfold fieldAt
    split_ifs with h
    · trivial
    · exact h

lemma view_own (K : Field) (q : ℕ × Bool) : OwnView (view K .effective q) := by
  obtain ⟨j, b⟩ := q
  cases b <;> cases K <;> rfl

/-- The limiting windows of the library. -/
def pullAll (v : Γ → ℂ) {k : ℕ} (y : Γ → Fin k → Stored) (s : Γ) (i : Fin k) : Window := toWindow (fieldAt (v s)) (y s i)

lemma all_good (v : Γ → ℂ) (D : Disks) (k : ℕ) (τ : ℝ≥0∞) :
    ∀ᵐ y ∂(Measure.pi fun s => (coupled (Closing.symmetry (v s)) D (Fin k) τ : Measure (Fin k → Stored))),
      ∀ s i, Good (fieldAt (v s)) (y s i) :=
  ae_all_iff.2 fun s => (measurePreserving_eval (fun s => (coupled (Closing.symmetry (v s)) D (Fin k) τ :
    Measure (Fin k → Stored))) s).quasiMeasurePreserving.ae (by rw [symmetry_eq]; exact coupled_good _ D _ τ)

lemma experiment_all_good (v : Γ → ℂ) (D : Disks) (k : ℕ) (τ : ℝ≥0∞) :
    ∀ᵐ x ∂experimentCopies (ι := Fin k) (d : ℝ) v D τ, ∀ s i, Good (fieldAt (v s)) (x.2 s i) :=
  Measure.quasiMeasurePreserving_snd.ae (all_good v D k τ)

def pullLimit (v : Γ → ℂ) {k : ℕ} (x : Score × (Γ → Fin k → Stored)) : ℝ × (Γ → Fin k → Window) := (x.1.1, pullAll v x.2)

lemma pullLimit_measurable (v : Γ → ℂ) (D : Disks) (k : ℕ) (τ : ℝ≥0∞) :
    AEMeasurable (pullLimit v) (experimentCopies (ι := Fin k) (d : ℝ) v D τ) :=
  measurable_fst.fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun s => aemeasurable_pi_iff.2 fun i =>
    toWindow_measurable _ ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp measurable_snd))
      ((experiment_all_good v D k τ).mono fun _ g => g s i))

/-- The limiting experiment as an image, if the critical laws are images. -/
lemma limitLaw_image (hd : 1 < d) (k : ℕ) (h : ℝ≥0∞) {Ω : Type} [MeasurableSpace Ω] {κ : Γ → Measure Ω}
    [∀ s, IsProbabilityMeasure (κ s)] {f : Γ → Ω → Fin k → Window} (mf : ∀ s, AEMeasurable (f s) (κ s))
    (e : ∀ s, (𝓔 k (fieldAt (v s)) (h / ENNReal.ofReal √((d : ℝ) / (d - 1))) : Measure (Fin k → Window)) = (κ s).map (f s)) :
    limitLaw 𝓔 d v k h = ((Limit.pairLaw (d : ℝ)).prod (Measure.pi κ)).map fun x => (x.1.1, fun s => f s (x.2 s)) := by
  have d1 : 1 < (d : ℝ) := by exact_mod_cast hd
  let T (y : Γ → Ω) (s : Γ) : Fin k → Window := f s (y s)
  have mp : AEMeasurable T (Measure.pi κ) := aemeasurable_pi_iff.2 fun s =>
    (mf s).comp_quasiMeasurePreserving (measurePreserving_eval κ s).quasiMeasurePreserving
  have right : (Measure.pi fun s => (𝓔 k (fieldAt (v s)) (h / ENNReal.ofReal √((d : ℝ) / (d - 1))) :
      Measure (Fin k → Window))) = (Measure.pi κ).map T :=
    (congrArg Measure.pi (funext e)).trans (Measure.pi_map_pi mf).symm
  have left : gaussianReal 0 (1 / (d - 1)) = (Limit.pairLaw (d : ℝ)).map Prod.fst := by
    rw [Limit.pairLaw, MicroLaw.Closing.gaussPair_fst d1]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by have := sub_pos.2 d1; positivity)]
    push_cast [NNReal.coe_sub hd.le]
    rfl
  rw [limitLaw, right, left, Measure.map_congr mp.ae_eq_mk, Measure.map_prod_map _ _ measurable_fst mp.measurable_mk]
  refine Measure.map_congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := Limit.pairLaw (d : ℝ)) (ν := Measure.pi κ)).ae mp.ae_eq_mk] with x hx
  exact Prod.ext rfl hx.symm

/-- The limiting experiment of the statement is the image of the one of the library. -/
theorem limitLaw_eq (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (D : Disks) (k : ℕ) (h : ℝ≥0∞) :
    limitLaw 𝓔 d v k h = (experimentCopies (ι := Fin k) (d : ℝ) v D (scaled d h)).map (pullLimit v) := by
  refine limitLaw_image hd k h (f := fun s y => pull (fieldAt (v s)) (Fin k) y) (fun s => ?_) fun s => ?_
  · rw [symmetry_eq]; exact pull_measurable (coupled_good _ D _ _)
  · rw [family_eq h𝓔 D, symmetry_eq]; rfl

lemma limit_integral (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (D : Disks) {k : ℕ} {h : ℝ≥0∞}
    {g : ℝ × (Γ → Fin k → Window) → ℝ} (mg : Measurable g) :
    ∫ x, g x ∂limitLaw 𝓔 d v k h = ∫ x, g (pullLimit v x) ∂experimentCopies (ι := Fin k) (d : ℝ) v D (scaled d h) := by
  rw [limitLaw_eq hd h𝓔 D, integral_map (pullLimit_measurable v D k _) mg.aestronglyMeasurable]

/-! ### Reading many windows -/

/-- The readings of all copies in all directions. -/
def traces {A B : Type} (w : A → B → Window) : (A × B) × ℕ × Bool → ℝ := trace fun p => w p.1 p.2

lemma inducing_traces (A B : Type) : IsInducing (traces (A := A) (B := B)) := by
  have left : Function.LeftInverse (fun (w : A × B → Window) a b => w (a, b)) fun w p => w p.1 p.2 := fun w => rfl
  exact (embedding_trace (A × B)).isInducing.comp (left.isEmbedding (by fun_prop) (by fun_prop)).isInducing

omit [Fintype Γ] in
lemma dirs (hz : Directions v z) : Prediction.Directions v fun n s => z s n where
  unit s := by
    have := (hz.tendsto s).norm
    simp only [hz.unit] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  distinct := hz.distinct
  norm n s := hz.unit s n
  lim := hz.tendsto
  real := hz.real

/-- The views of the copies. -/
abbrev views (v : Γ → ℂ) (C : Circle) (A : Type) (j : (A × Γ) × ℕ × Bool) : View := view (fieldAt (v j.1.2)) C j.2

omit [Fintype Γ] in
lemma observe_traces (hd : 1 < d) (hz : Directions v z) (C : Circle) {A : Type} {n : ℕ} (G : A → Graph n) :
    (fun j => Prediction.observe d (fun n s => z s n) (fun j => j.1.2) (views v C A) n (G j.1.1) j) =
      traces fun a s => graphWindow d C (fieldAt (v s)) (z s n) (G a) :=
  trace_gather fun p => gather_actual hd C (fieldAt (v p.2)) (fun n s => z s n) p.2 (hz.unit _ _) (G p.1)

omit [Fintype Γ] in
lemma limit_traces (C : Circle) {k : ℕ} {x : Score × (Γ → Fin k → Stored)} (g : ∀ s i, Good (fieldAt (v s)) (x.2 s i)) :
    (fun j => (views v C (Fin k) j).read d x.1.1 (x.2 j.1.2 j.1.1)) = traces (limitWindows d C (pullLimit v x)) :=
  trace_gather fun p => by
    refine (gather_read (g p.2 p.1) d C x.1.1).trans ?_
    rw [limit_place]; rfl

/-! ### Measurability of the limiting windows -/

lemma shifted_continuous {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (cf : Continuous f) (sf : HasCompactSupport f) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {e : ℂ → E} (ce : Continuous e) : Continuous fun t => ∫ x, f (x + e t) ∂μ := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨R, hR⟩ := sf.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall t₀ 1).exists_bound_of_continuousOn ce.continuousOn
  have c := continuousOn_integral_of_compact_support (μ := μ) (f := fun t x => f (x + e t)) (s := closedBall t₀ 1)
    (isCompact_closedBall (0 : E) (R + M)) (by unfold Function.uncurry; fun_prop) fun t x ht hx => by
      by_contra k
      have a := mem_closedBall_zero_iff.1 (hR (subset_tsupport f k))
      have b := norm_sub_le (x + e t) (e t)
      rw [add_sub_cancel_right] at b
      exact hx (mem_closedBall_zero_iff.2 (by linarith [hM t ht]))
  exact c.continuousAt (closedBall_mem_nhds t₀ one_pos)

lemma measurable_move : Measurable fun x : ℂ × Window => x.2.move x.1 := by
  refine measurable_inducing inducing (measurable_pi_iff.2 fun j => ?_)
  let g (t : ℂ) (w : Window) : ℝ × ℝ := (∫ x, probe j (x + t) ∂w.1.1, ∫ x, probe₂ j (x + (t, t, 0)) ∂w.1.2)
  have e : (fun x : ℂ × Window => readings (x.2.move x.1) j) = Function.uncurry g := funext fun x =>
    Prod.ext (move_fst _ _ _) ((move_snd _ _ _).trans (by simp only [Function.uncurry, g, Prod.add_def, add_zero]))
  rw [e]
  refine measurable_uncurry_of_continuous_of_measurable (fun w => ?_) fun t => ?_
  · have := w.2.1
    have := w.2.2
    exact (shifted_continuous (probe j).continuous (probe_smooth j).2 _ continuous_id).prodMk
      (shifted_continuous (probe₂ j).continuous (probe₂_smooth j).2 _ (by fun_prop))
  · have a := (probe_smooth j).2.comp_homeomorph (Homeomorph.addRight t)
    have b := (probe₂_smooth j).2.comp_homeomorph (Homeomorph.addRight ((t, t, 0) : ℂ × ℂ × ℂ))
    exact (continuous_window ⟨⟨_, (probe j).continuous.comp (Homeomorph.addRight t).continuous⟩, a⟩
      ⟨⟨_, (probe₂ j).continuous.comp (Homeomorph.addRight ((t, t, 0) : ℂ × ℂ × ℂ)).continuous⟩, b⟩).measurable

lemma measurable_place (d : ℝ≥0) (C : Circle) : Measurable fun x : ℝ × Window => place d C x.1 x.2 := by
  cases C
  · exact measurable_snd
  · have m : Measurable fun x : ℝ × Window => (((x.1 / (2 * √((d : ℝ) / (d - 1))) : ℝ) : ℂ), x.2) :=
      Measurable.prodMk (by fun_prop) measurable_snd
    simp only [place]
    have := measurable_move.comp m
    simpa only [Function.comp_def] using this

omit [Fintype Γ] in
lemma measurable_limitWindows (d : ℝ≥0) (C : Circle) {k : ℕ} :
    Measurable (limitWindows (Γ := Γ) (k := k) d C) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun s => ?_
  simp only [limit_place]
  have m : Measurable fun x : ℝ × (Γ → Fin k → Window) => x.2 s i :=
    (measurable_pi_apply (X := fun _ : Fin k => Window) i).comp
      ((measurable_pi_apply (X := fun _ : Γ => Fin k → Window) s).comp measurable_snd)
  have c := (measurable_place d C).comp (measurable_fst.prodMk m)
  simpa only [Function.comp_def] using c

/-! ### Times -/

/-- Times with the library's bound for all n. -/
lemma exists_early (hr : Critical r h) {θ : ℝ} (hθ : θ < 1 / 16)
    (early : ∀ᶠ n : ℕ in atTop, √(n : ℝ) * (1 - (r n : ℝ)) ≤ (n : ℝ) ^ θ) (d : ℝ≥0) :
    ∃ H : ℕ → ℝ≥0∞, Tendsto H atTop (𝓝 h) ∧ (∀ n, H n ≤ ENNReal.ofReal (Closing.time n)) ∧
      ∀ᶠ n in atTop, H n = when (d / n) (r n) n := by
  have N : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop N
  have lim := when_tendsto hr (.of_forall fun n => by positivity) hp
  have one : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) := by
    have a : Tendsto (fun n : ℕ => (n : ℝ) ^ (θ - 1 / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - θ by linarith)).comp N
      simpa only [neg_sub, Function.comp_def] using this
    have b : Tendsto (fun n => 1 - (r n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
        (.of_forall fun n => sub_nonneg.2 (r n).2.2) ?_
      filter_upwards [early, N.eventually_gt_atTop 0] with n h n0
      rw [Real.rpow_sub n0, ← Real.sqrt_eq_rpow, le_div_iff₀ (Real.sqrt_pos.2 n0)]
      linarith
    simpa using b.const_sub 1
  have two : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < r n * (1 - d / n) :=
    (show Tendsto (fun n : ℕ => (r n : ℝ) * (1 - d / n)) atTop (𝓝 1) by simpa using one.mul (hp.const_sub 1)
      ).eventually_const_lt one_half_lt_one
  have big : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ θ ≤ Closing.time n := by
    have := ((tendsto_rpow_atTop (show 0 < 1 / 16 - θ by linarith)).comp N).eventually_ge_atTop 2
    filter_upwards [this, N.eventually_gt_atTop 0] with n h n0
    simp only [Function.comp_apply, Real.rpow_sub n0] at h
    rw [le_div_iff₀ (by positivity)] at h
    exact h.trans (le_max_right _ _)
  have ok : ∀ᶠ n : ℕ in atTop, when (d / n) (r n) n ≤ ENNReal.ofReal (Closing.time n) := by
    filter_upwards [early, two, big, hp.eventually_lt_const one_pos] with n a b c e
    have q : 0 < 1 - (d : ℝ) / n := by linarith
    have r0 : 0 < (r n : ℝ) := by
      by_contra k
      nlinarith [(r n).2.1]
    have s0 : 0 ≤ √(n : ℝ) * (1 - (r n : ℝ)) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 (r n).2.2)
    rw [when, ite_eq_right r0.ne']
    refine ENNReal.ofReal_le_ofReal ((lag_le e r0 (r n).2.2).trans ?_)
    rw [div_le_iff₀ (mul_pos r0 q)]
    have t0 : 0 ≤ Closing.time n := by linarith
    nlinarith
  refine ⟨fun n => if when (d / n) (r n) n ≤ ENNReal.ofReal (Closing.time n) then when (d / n) (r n) n else 0,
    lim.congr' (ok.mono fun n h => (ite_eq_left h).symm), fun n => ?_, ok.mono fun n h => ite_eq_left h⟩
  beta_reduce
  split_ifs with h
  · exact h
  · exact zero_le

lemma copies_eq (hd : 1 < d) (r : unitInterval) (k : ℕ) {n : ℕ} (hn : (d : ℝ) < n) :
    copiesLaw d (when (d / n) r n) (Fin k) n = completionLaw d r k n := by
  have d0 : 0 < d := zero_lt_one.trans hd
  rw [copiesLaw, completionLaw, keep_when d0 hn]
  have := fresh_when d0 hn r
  exact congrArg (fun p => (SingularValues.bernoulliMatrix n (r * edgeProb d n)).prod (Measure.pi fun _ : Fin k => SingularValues.bernoulliMatrix n p)) this

end SparseEdge.NoiseSensitivity
