module

public import SparseEdge.Noise.Frame
public import SparseEdge.Process.Mixture

@[expose] public section


/-! # The limit of the rescaled singular values of the sparse matrices

This is the limit theorem without a rate, from the trace tests
(`SparseTests`) proved in `Rate/Process`. `sparse_process` is the joint convergence
of the configurations at all shifts and the score. On the original scale a coordinate x > 0 is the point s = √(1/x-1).
The first point is a continuous function of a nonempty configuration, and the limiting configurations are not empty.
Hence the least singular values converge jointly to the first points (`sparse_first`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Process
open SingularValues Resolvent Drift Replace

/-! ### Points on the original scale -/

/-- The point s with (1+s²)⁻¹ = x. -/
def radius (x : ℝ) : ℝ := √(x⁻¹-1)

lemma radius_comp (s : ℝ) : radius (comp s) = |s| := by
  rw [radius, comp, inv_inv, add_sub_cancel_left, Real.sqrt_sq_eq_abs]

/-- Vanishes at the coordinate 0, which carries no point. -/
def onPoints (φ : ℝ → ℝ) (x : ℝ) : ℝ := if x = 0 then 0 else φ (radius x)

namespace Cloud

/-- The first point. It is only meaningful for a nonempty configuration. -/
def first (w : Cloud) : ℝ := radius (w.pt 0)

lemma first_continuousAt {w : Cloud} (h : 0 < w.pt 0) : ContinuousAt first w :=
  (((continuous_pt 0).continuousAt.inv₀ h.ne').sub continuousAt_const).sqrt

lemma first_pos {w : Cloud} (h0 : 0 < w.pt 0) (h1 : w.pt 0 < 1) : 0 < w.first :=
  Real.sqrt_pos.2 (sub_pos.2 ((one_lt_inv₀ h0).2 h1))

/-- With no point at zero the sum of s_j⁻² is finite. -/
lemma summable_inv_sq (w : Cloud) (h : w.pt 0 < 1) : Summable fun j => onPoints (fun s => (s^2)⁻¹) (w.pt j) := by
  have e (j) : onPoints (fun s => (s^2)⁻¹) (w.pt j) = w.pt j/(1-w.pt j) := by
    unfold onPoints
    split_ifs with q
    · simp [q]
    · have x0 : 0 < w.pt j := (w.pt_nonneg j).lt_of_ne' q
      beta_reduce
      rw [radius, Real.sq_sqrt (sub_nonneg.2 ((one_le_inv₀ x0).2 (w.pt_le j)))]
      field_simp
  have le (j) : 1-w.pt 0 ≤ 1-w.pt j := sub_le_sub_left (w.pt_anti j.zero_le) 1
  simp only [e]
  exact .of_nonneg_of_le (fun j => div_nonneg (w.pt_nonneg j) ((sub_pos.2 h).le.trans (le j)))
    (fun j => div_le_div_of_nonneg_left (w.pt_nonneg j) (sub_pos.2 h) (le j)) (w.pt_summable.div_const (1-w.pt 0))

end Cloud

/-- The least singular value is the first point of the configuration. -/
lemma cloud_first {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) : (cloud Q).first = ⨅ i, singularValues Q i := by
  have nn (i) : 0 ≤ singularValues Q i := Real.sqrt_nonneg _
  rcases m.eq_zero_or_pos with rfl | hm
  · have : (cloud Q).pt 0 = 0 := by rw [cloud, config_pt, ordered_zero _ le_rfl]
    simp [Cloud.first, this, radius, Real.sqrt_eq_zero_of_nonpos]
  · let x (i : Fin m) : ℝ := -comp (singularValues Q i)
    let i := Tuple.sort x ⟨0, hm⟩
    have : Nonempty (Fin m) := ⟨i⟩
    have e : (cloud Q).pt 0 = comp (singularValues Q i) := by simp [cloud, config_pt, ordered, hm, i, x]
    rw [Cloud.first, e, radius_comp, abs_of_nonneg (nn i)]
    refine le_antisymm (le_ciInf fun j => ?_) (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact nn j⟩ i)
    obtain ⟨k, rfl⟩ := (Tuple.sort x).surjective j
    have := neg_le_neg_iff.1 (Tuple.monotone_sort x (show (⟨0, hm⟩ : Fin m) ≤ k from Nat.zero_le _))
    exact (pow_le_pow_iff_left₀ (nn _) (nn _) two_ne_zero).1
      (le_of_add_le_add_left ((inv_le_inv₀ (by positivity) (by positivity)).1 this))

/-- Continuous mapping for a map that is continuous on an open set of full limit measure. -/
theorem tendsto_map_of_open {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν)) {f : X → Y}
    (hf : Measurable f) {U : Set X} (hU : IsOpen U) (hc : ContinuousOn f U) (full : ∀ᵐ x ∂(ν : Measure X), x ∈ U) :
    Tendsto (fun n => (μ n).map f) atTop (𝓝 (ν.map f)) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hG.measurableSet]
  calc (ν : Measure X) (f ⁻¹' G) ≤ (ν : Measure X) (U ∩ f ⁻¹' G) := measure_mono_ae (full.mono fun x hx hg => ⟨hx, hg⟩)
    _ ≤ _ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (hc.isOpen_inter_preimage hU hG)
    _ ≤ _ := liminf_le_liminf (.of_forall fun n => measure_mono Set.inter_subset_right)

/-! ### The sparse matrices -/
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The law of a function of the sparse matrix. -/
def sparseLaw (d : ℝ) (n : ℕ) {E : Type*} [MeasurableSpace E] (X : (Fin n → Fin n → Bool) → E) : ProbabilityMeasure E :=
  ⟨(bernoulliMatrix n (edgeProb d.toNNReal n)).map X, inferInstance⟩

/-- The matrix a⁻¹(X-z) at the shift r. -/
def scaled (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (r : Γ) (w : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ :=
  ((a n : ℂ)⁻¹) • shifted d (z r n) w

/-- The configurations at all shifts together with the score. -/
def sparseState (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (w : Fin n → Fin n → Bool) : State Γ :=
  (fun r => cloud (scaled d a z n r w), score d (d/n) w)

/-- **Convergence of the smooth compactly supported trace tests**, for all finite families of widths. -/
def SparseTests (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℝ) (Z : Γ → Noise) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ), Good η F g →
    Tendsto (sparseTest d a z (fun _ => η) F g) atTop
      (𝓝 (∫ p, g p.2*∏ r, limitA (Z r) η (F r) (p.1-o r) (d/(d-1)) ∂(gaussPair (1/(d-1)) (1/√d))))

variable {d : ℝ} {a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {o : Γ → ℝ} {Z : Γ → Noise} {ϑ : Γ → ℝ}

lemma ratio_pos (hd : 1 < d) : 0 < d/(d-1) := div_pos (by linarith) (by linarith)

/-- The limit law of the configurations and the score. -/
def sparseLimit (o : Γ → ℝ) (h : ∀ r, Kind (Z r) (ϑ r)) (hd : 1 < d) : ProbabilityMeasure (State Γ) :=
  mixture o h (ratio_pos hd) (1/(d-1)) (1/√d)

/-- **Joint convergence in law** of the configurations at all shifts and the score. -/
theorem sparse_process (h : ∀ r, Kind (Z r) (ϑ r)) (hd : 1 < d) (t : SparseTests d a z o Z) :
    Tendsto (fun n => sparseLaw d n (sparseState d a z n)) atTop (𝓝 (sparseLimit o h hd)) := by
  refine tendsto_of_tests fun J _ _ η F g hg => ?_
  rw [sparseLimit, mixture_test o h (ratio_pos hd) _ _ hg]
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  refine (t J η F g hg).congr fun n => ?_
  rw [← hφ]
  refine Eq.trans ?_ (integral_map (Measurable.of_discrete (f := sparseState d a z n)).aemeasurable
    φ.continuous.aestronglyMeasurable).symm
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [hφ, test, sparseState, cloud_trace _ (hg.pos _), scaled]

/-- **The limiting configurations are genuine**: almost surely no mass escapes to infinity, there is a first point, it
is positive, and the sum of the inverse squares is finite. -/
theorem sparseLimit_ae (h : ∀ r, Kind (Z r) (ϑ r)) (hd : 1 < d) :
    ∀ᵐ y ∂(sparseLimit o h hd : Measure (State Γ)), ∀ r, (y.1 r).loss = 0 ∧ 0 < (y.1 r).pt 0 ∧ 0 < (y.1 r).first ∧
      Summable fun j => onPoints (fun s => (s^2)⁻¹) ((y.1 r).pt j) := by
  filter_upwards [mixture_ae o h (ratio_pos hd) (1/(d-1)) (1/√d)] with y hy r
  obtain ⟨p, q, s⟩ := hy r
  exact ⟨p, q, Cloud.first_pos q s, (y.1 r).summable_inv_sq s⟩

/-- **Convergence of the least singular values**, jointly over the shifts and with the score. The limit is the vector of
first points of the limiting configurations. -/
theorem sparse_first (h : ∀ r, Kind (Z r) (ϑ r)) (hd : 1 < d) (t : SparseTests d a z o Z) :
    Tendsto (fun n => sparseLaw d n fun w =>
      ((fun r => ⨅ j, singularValues (scaled d a z n r w) j, score d (d/n) w) : (Γ → ℝ) × ℝ)) atTop
      (𝓝 ((sparseLimit o h hd).map fun y => (fun r => (y.1 r).first, y.2))) := by
  have pc (r) : Continuous fun y : State Γ => y.1 r := (continuous_apply r).comp continuous_fst
  have open_ : IsOpen {y : State Γ | ∀ r, 0 < (y.1 r).pt 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((Cloud.continuous_pt 0).comp (pc r))
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  have m : Measurable fun y : State Γ => ((fun r => (y.1 r).first, y.2) : (Γ → ℝ) × ℝ) :=
    (Measurable.of_eval fun r => mf.comp (pc r).measurable).prodMk measurable_snd
  refine (tendsto_map_of_open (sparse_process h hd t) m open_ (fun y hy => ?_)
    ((sparseLimit_ae h hd).mono fun y hy r => (hy r).2.1)).congr fun n => ?_
  · exact ((continuousAt_pi.2 fun r => ContinuousAt.comp (f := fun y : State Γ => y.1 r)
      (Cloud.first_continuousAt (hy r)) (pc r).continuousAt).prodMk continuousAt_snd).continuousWithinAt
  · refine Subtype.ext ((Measure.map_map m (Measurable.of_discrete (f := sparseState d a z n))).trans ?_)
    simp only [Function.comp_def, sparseState, cloud_first]; rfl

end SparseEdge.MicroLaw.Process
