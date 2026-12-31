module

public import SparseEdge.Limit.EdgeWindowSeparation
public import SparseEdge.Limit.Main

@[expose] public section


/-! # The limiting process in the original pencil coordinates -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.EdgeWindow
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Own

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}

abbrev law (d : ℝ) (v : Γ → ℂ) :=
  (gaussPair (1/(d-1)) (1/√d)).prod (edgeProduct v)

def factor (d : ℝ) (v : ℂ) : ℂ := (√(d/(d-1)) : ℝ)*v

def affine (d : ℝ) (v : ℂ) (p : ℝ) (y : ℂ) : ℂ :=
  factor d v * (y + (p/(2*√(d/(d-1))) : ℝ))

def process (d : ℝ) (v : Γ → ℂ) (i : Γ) (x : (ℝ × ℝ) × (Γ → Configuration)) :=
  (points (x.2 i)).map (affine d (v i) x.1.1)

variable (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
include hd hv

omit [Fintype Γ] [DecidableEq Γ] in
lemma nonzero (i : Γ) : factor d (v i) ≠ 0 := by
  have c : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr c).ne')
    (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))

omit [Fintype Γ] [DecidableEq Γ] in
lemma finite (i : Γ) (x) : IsLocallyFiniteMeasure (process d v i x) := by
  let e := (Homeomorph.addRight ((x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ) : ℂ)).trans
    (Homeomorph.mulLeft₀ _ (nonzero hd hv i))
  refine ⟨fun y => ⟨closedBall y 1, closedBall_mem_nhds _ one_pos, ?_⟩⟩
  change (points (x.2 i)).map e _ < _
  rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall]
  exact (e.isCompact_preimage.2 (isCompact_closedBall _ _)).measure_lt_top

omit [DecidableEq Γ] in
lemma simple (i : Γ) (hi : (v i).im ≠ 0)
    (hs : ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration), ∀ y, points x {y} ≤ 1) :
    ∀ᵐ x ∂law d v, ∀ y, process d v i x {y} ≤ 1 := by
  have h : ∀ᵐ x ∂(edgeLaw (symmetry (v i)) : Measure Configuration), ∀ y, points x {y} ≤ 1 := by
    simpa [symmetry,hi] using hs
  have t := (Measure.quasiMeasurePreserving_eval
    (μ := fun j => (edgeLaw (symmetry (v j)) : Measure Configuration)) i).ae h
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (μ := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)))).ae t] with x hx y
  let e := (Homeomorph.addRight ((x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ) : ℂ)).trans
    (Homeomorph.mulLeft₀ _ (nonzero hd hv i))
  change (points (x.2 i)).map e {y} ≤ 1
  rw [Measure.map_apply e.continuous.measurable (measurableSet_singleton _)]
  exact (measure_mono (fun a ha => show a ∈ ({e.symm y} : Set ℂ) from
    e.injective ((show e a = y from ha).trans (e.apply_symm_apply y).symm))).trans (hx _)

variable (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include distinct hz lim real

lemma graph_limit (i : Γ) :
    TestLimit (fun n A => pencilZeros (graphPencil d (z n) n i A) (graphSlope n i))
      (graphLaw d) (law d v) (process d v i) := by
  intro k f tf
  let g (j : Fin k) (y : ℂ) := f j (factor d (v i)*y)
  have tg (j) : Test (g j) := by simpa only [g,add_zero] using (tf j).affine (nonzero hd hv i) 0
  have h := (joint_universality hd hv distinct z hz lim real (fun _ => measurable_points)
    (fun _ => points_finite) (fun r => edge_limit (symmetry_cases (v r))) (fun _ => i) g tg).continuous_comp
      continuous_snd
  have e (x : (ℝ × ℝ) × (Γ → Configuration)) (j) :
      (∫ w, f j w ∂process d v i x) =
        ∫ y, g j (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂points (x.2 i) := by
    unfold process
    have ma : Measurable (affine d (v i) x.1.1) := by unfold affine; fun_prop
    rw [integral_map ma.aemeasurable
      (tf j).smooth.continuous.aestronglyMeasurable]
    rfl
  simp_rw [e]
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable,h.aemeasurable_limit,h.tendsto.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have c : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have he (A : Sample n) (j) : statistic (g j) (orientedPoints d (v i) (z n i) A) =
      statistic (f j) (pencilZeros (graphPencil d (z n) n i A) (graphSlope n i)) := by
    rw [oriented_points hd (z n) v hn, statistic]
    congr 2
    funext w
    unfold g factor
    congr 1
    have u : v i * conj (v i) = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]; norm_num
    have ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr c).ne'
    field_simp
    linear_combination w * u
  exact Subtype.ext (congrArg (fun F => (graphLaw d n).map F) (funext fun A => funext (he A)))

end SparseEdge.Limit.EdgeWindow
