module

public import SparseEdgeSolution.NoiseSensitivity.Laws

@[expose] public section


/-! # Existence, uniqueness and structure of the critical laws -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (Consistent coupled)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

variable {K : Field} {ι : Type} [Fintype ι] {τ : ℝ≥0∞}

lemma exists_critical (τ : ℝ≥0∞) : ∃ ρ : ℕ → unitInterval, Critical ρ τ := by
  by_cases h : τ = ∞
  · subst h
    refine ⟨fun _ => 0, ?_⟩
    have := ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact this.congr fun m => by simp
  · refine ⟨fun m => ⟨max 0 (1 - τ.toReal / √m), le_max_left _ _, max_le zero_le_one (by
      have : 0 ≤ τ.toReal / √m := by positivity
      linarith)⟩, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    have r : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [r.eventually_gt_atTop 0, r.eventually_ge_atTop τ.toReal] with m h0 h1
    have : τ.toReal / √m ≤ 1 := (div_le_one h0).2 h1
    rw [max_eq_right (by linarith), sub_sub_cancel, mul_div_cancel₀ _ h0.ne', ENNReal.ofReal_toReal h]

lemma critical_unique {μ ν : ProbabilityMeasure (ι → Window)} (hμ : IsCriticalLaw K τ μ) (hν : IsCriticalLaw K τ ν) :
    μ = ν := by
  obtain ⟨ρ, hρ⟩ := exists_critical τ
  have := μ.2
  have := ν.2
  exact Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure (ι → Window))) (ν := ν)
    fun F => tendsto_nhds_unique (hμ ρ hρ F) (hν ρ hρ F))

theorem critical_law_exists (K : Field) (ι : Type) [Fintype ι] (τ : ℝ≥0∞) :
    ∃! μ : ProbabilityMeasure (ι → Window), IsCriticalLaw K τ μ := by
  obtain ⟨D⟩ := disks_exist
  exact ⟨critLaw K D ι τ, critLaw_critical K D ι τ, fun ν h => critical_unique h (critLaw_critical K D ι τ)⟩

variable {𝓔 : Family}

lemma family_eq (h𝓔 : IsCriticalFamily 𝓔) (D : Disks) (k : ℕ) (K : Field) (τ : ℝ≥0∞) :
    𝓔 k K τ = critLaw K D (Fin k) τ := critical_unique (h𝓔 k K τ) (critLaw_critical K D (Fin k) τ)

/-- The law of the window of one copy. -/
def single (K : Field) (D : Disks) : Measure Window := (joint K.kind D : Measure Stored).map (toWindow K)

instance (K : Field) (D : Disks) : IsProbabilityMeasure (single K D) :=
  (Measure.isProbabilityMeasure_map_iff (toWindow_measurable K measurable_id (joint_good K D))).2 inferInstance

/-- The readings of the copies. -/
def reads (K : Field) (x : ι → Stored) (q : ι × ℕ × Bool) : ℝ := (view K .effective q.2).read (2 : ℝ≥0) 0 (x q.1)

omit [Fintype ι] in
lemma trace_pull {x : ι → Stored} (h : ∀ i, Good K (x i)) : trace (pull K ι x) = reads K x :=
  (trace_gather fun i => gather_read (h i) 2 .effective 0).symm

/-- The copies at infinite time are independent. -/
theorem critLaw_top (K : Field) (D : Disks) (ι : Type) [Fintype ι] :
    (critLaw K D ι ∞ : Measure (ι → Window)) = Measure.pi fun _ => single K D := by
  have g : ∀ᵐ x ∂(Measure.pi fun _ : ι => (joint K.kind D : Measure Stored)), ∀ i, Good K (x i) :=
    ae_all_iff.2 fun i => (measurePreserving_eval _ i).quasiMeasurePreserving.ae (joint_good K D)
  have mp := toWindow_measurable K measurable_id (joint_good K D)
  have e : (Measure.pi fun _ : ι => single K D) =
      (Measure.pi fun _ : ι => (joint K.kind D : Measure Stored)).map (pull K ι) :=
    (Measure.pi_map_pi fun _ => mp).symm
  have mt := (embedding_trace ι).continuous.measurable
  refine map_injective (embedding_trace ι).isInducing ?_
  rw [e]
  change ((coupled K.noise D ι ∞ : Measure (ι → Stored)).map (pull K ι)).map trace = _
  rw [AEMeasurable.map_map_of_aemeasurable mt.aemeasurable (pull_measurable (coupled_good K D ι ∞)),
    AEMeasurable.map_map_of_aemeasurable mt.aemeasurable (pull_measurable g),
    Measure.map_congr ((coupled_good K D ι ∞).mono fun x h => show (trace ∘ pull K ι) x = reads K x from trace_pull h),
    Measure.map_congr (g.mono fun x h => show (trace ∘ pull K ι) x = reads K x from trace_pull h)]
  exact (laws D ι).independent K.noise K.kind (fun q => view K .effective q.2) Prod.fst (fun q => view_allowed K .effective q.2) 0

/-- The law of one copy does not depend on the time. -/
theorem critLaw_marginal (K : Field) (D : Disks) (ι : Type) [Fintype ι] (τ : ℝ≥0∞) (i : ι) :
    (critLaw K D ι τ : Measure (ι → Window)).map (· i) = single K D := by
  let f (x : Stored) (q : ℕ × Bool) : ℝ := (view K .effective q).read (2 : ℝ≥0) 0 x
  have mf : Measurable f := measurable_pi_iff.2 fun q => ((view K .effective q).continuous _ _).measurable
  have me : Measurable fun x : ι → Stored => x i := measurable_pi_apply i
  have T τ := ((laws D ι).gaussian K.noise K.kind (view K .effective) (fun _ => i) (view_allowed K .effective) 0 id (fun _ => τ) τ
    tendsto_id tendsto_const_nhds).1
  have e τ m : (Prediction.finiteCopies K.noise D ι τ m : Measure (ι → Stored)).map (fun x => f (x i)) =
      (finite K.noise D m : Measure Stored).map f := by
    rw [← Prediction.copies_marginal D τ m i, Measure.map_map mf me]; rfl
  have u := tendsto_nhds_unique (T τ).tendsto ((T ∞).tendsto.congr fun n => Subtype.ext ((e ∞ n).trans (e τ n).symm))
  have r : (coupled K.noise D ι τ : Measure (ι → Stored)).map (fun x => f (x i)) = (joint K.kind D : Measure Stored).map f := by
    refine (congrArg Subtype.val u).trans (((laws D ι).independent K.noise K.kind (view K .effective) (fun _ => i)
      (view_allowed K .effective) 0).trans ?_)
    change (Measure.pi fun _ : ι => (joint K.kind D : Measure Stored)).map (f ∘ fun x => x i) = _
    rw [← Measure.map_map mf me, (measurePreserving_eval (fun _ : ι => (joint K.kind D : Measure Stored)) i).map_eq]
  have mt := continuous_readings.measurable
  have mp : AEMeasurable (toWindow K) (joint K.kind D : Measure Stored) := toWindow_measurable K measurable_id (joint_good K D)
  have g := coupled_good K D ι τ
  have mi := toWindow_measurable K me (g.mono fun x h => h i)
  refine map_injective inducing ?_
  change (((coupled K.noise D ι τ : Measure (ι → Stored)).map (pull K ι)).map _).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable (pull_measurable g)]
  change ((coupled K.noise D ι τ : Measure (ι → Stored)).map fun x => toWindow K (x i)).map readings = _
  rw [AEMeasurable.map_map_of_aemeasurable mt.aemeasurable mi, single,
    AEMeasurable.map_map_of_aemeasurable mt.aemeasurable mp,
    Measure.map_congr (g.mono fun x h => show (readings ∘ fun x => toWindow K (x i)) x = (gather ∘ fun x => f (x i)) x from (gather_read (h i) 2 .effective 0).symm),
    Measure.map_congr ((joint_good K D).mono fun x h => show (readings ∘ toWindow K) x = (gather ∘ f) x from (gather_read h 2 .effective 0).symm),
    ← Measure.map_map continuous_gather.measurable (show Measurable fun x : ι → Stored => f (x i) from mf.comp me),
    ← Measure.map_map continuous_gather.measurable mf]
  exact congrArg _ r

theorem critLaw_zero (K : Field) (D : Disks) (ι : Type) [Fintype ι] :
    ∀ᵐ w ∂(critLaw K D ι 0 : Measure (ι → Window)), ∀ i j, w i = w j := by
  have m : MeasurableSet {w : ι → Window | ∀ i j, w i = w j} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun j => (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  refine (ae_map_iff (pull_measurable (coupled_good K D ι 0)) m).2 ?_
  filter_upwards [(laws D ι).equal K.noise K.kind] with x hx i j
  exact congrArg (toWindow K) (hx i j)

theorem critLaw_ae (K : Field) (D : Disks) (ι : Type) [Fintype ι] (τ : ℝ≥0∞) {p : Window → Prop}
    (hp : ∀ x, Good K x → p (toWindow K x)) : ∀ᵐ w ∂(critLaw K D ι τ : Measure (ι → Window)), ∀ i, p (w i) := by
  have g := coupled_good K D ι τ
  have c : ContinuousOn (fun x : ι → Stored => pull K ι x) {x | ∀ i, Good K (x i)} :=
    continuousOn_pi.2 fun i => (toWindow_continuousOn K).comp (continuous_apply i).continuousOn fun x h => h i
  exact ae_image c g (pull_measurable g) (p := fun w => ∀ i, p (w i)) fun x h i => hp _ (h i)

theorem critical_law_proper (h𝓔 : IsCriticalFamily 𝓔) (k : ℕ) (K : Field) :
    (∀ τ, ∀ᵐ w ∂(𝓔 k K τ : Measure (Fin k → Window)), ∀ i, w i ∈ configurations K ∧
      (K = .complex → ∀ a, (w i).1.1 {a} ≤ 1)) ∧
    (∀ τ i, (𝓔 k K τ : Measure (Fin k → Window)).map (· i) = (𝓔 1 K 0 : Measure (Fin 1 → Window)).map (· 0)) ∧
    (∀ᵐ w ∂(𝓔 k K 0 : Measure (Fin k → Window)), ∀ i j, w i = w j) ∧
    (𝓔 k K ∞ : Measure (Fin k → Window)) =
      Measure.pi fun _ => (𝓔 1 K 0 : Measure (Fin 1 → Window)).map (· 0) := by
  obtain ⟨D⟩ := disks_exist
  simp only [family_eq h𝓔 D, critLaw_marginal]
  refine ⟨fun τ => critLaw_ae K D _ τ (p := fun w => w ∈ configurations K ∧ (K = .complex → ∀ a, w.1.1 {a} ≤ 1))
    fun x h => ⟨toWindow_mem h, ?_⟩, fun _ _ => trivial, critLaw_zero K D _, critLaw_top K D _⟩
  rintro rfl
  exact toWindow_simple h

end SparseEdge.NoiseSensitivity
