module

public import SparseEdge.Process.Firsts
public import SparseEdge.Limit.PathRoundData

@[expose] public section


/-! # Random radii for moving directions, including the least singular values -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks MicroLaw MicroLaw.Process MicroLaw.Closing SingularValues
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ} {v : Γ → ℂ}
  {μ : ProbabilityMeasure Marks} {z : ℕ → Γ → ℂ}

def graph (d : ℝ) (n : ℕ) : ProbabilityMeasure (Sample n) :=
  ⟨bernoulliMatrix n (edgeProb d.toNNReal n), inferInstance⟩

def shifted (d : ℝ) (z : ℕ → Γ → ℂ) (n : ℕ) (p : ℝ) (A : Sample n) (r : Γ) :=
  cloud (edgeMatrix d ((√(1+p/√n) : ℝ)*z n r) A)

def perronMark (x : Marks) := x.1.1
def growthMark (k : ℕ) (x : Marks) := x.2.2 k
lemma perron_cont : Continuous perronMark := continuous_fst.fst
lemma growth_cont (k : ℕ) : Continuous (growthMark k) :=
  (continuous_apply k).comp continuous_snd.snd

lemma shifted_joint (joint : Joint d v μ) (hz : ∀ n r, ‖z n r‖ = 1)
    (conv : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (p : ℝ) :
    Tendsto (fun n => (graph d n).map fun A => (marks d n A, shifted d z n p A)) atTop
      (𝓝 (fixed μ perron_cont (clouds_continuous d v (fun _ => 0)) p)) := by
  let u (r : Γ) (n : ℕ) := (√(1+p/√n) : ℝ)*z n r
  have hu (r) : Tendsto (u r) atTop (𝓝 (v r)) := by
    have a := shiftAt_tendsto (fun _ : Γ => (1:ℂ)) p r
    change Tendsto (fun n : ℕ => (√(1+p/√n) : ℝ) * (1:ℂ)) atTop (𝓝 1) at a
    simp only [mul_one] at a
    simpa only [one_mul] using a.mul (conv r)
  have off (r) : Tendsto (fun n : ℕ => √n*(‖u r n‖^2-1)) atTop (𝓝 p) := by
    refine (shiftAt_offset (v := fun _ : Γ => (1:ℂ)) (fun _ => norm_one) p r).congr fun n => ?_
    simp [offset, shiftAt, u, hz]
  have e : limit d v (fun _ => p) μ = fixed μ perron_cont (clouds_continuous d v (fun _ => 0)) p := by
    apply Subtype.ext
    have hcloud (x : Marks) : clouds d v (fun _ => 0) (perronMark x - p) = clouds d v (fun _ => p) x.1.1 := by
      unfold perronMark clouds
      simp only [sub_zero]
      rfl
    unfold limit fixed mix
    simp only [hcloud]
  rw [← e]
  exact joint u hu (fun r h n => by simp [u, real r h n]) (fun _ => p) off

abbrev Tuple (Γ : Type*) := Marks × ℝ × (Γ → Cloud)
def withFirst (x : Tuple Γ) := (x, fun r => (x.2.2 r).first)

def finalLaw (d : ℝ) (v : Γ → ℂ) (μ : ProbabilityMeasure Marks) :=
  (target μ perron_cont (clouds_continuous d v (fun _ => 0))).map withFirst

def observed (d : ℝ) (z : ℕ → Γ → ℂ) (S : Marks → ℝ) (δ : ℝ) (n : ℕ) :=
  sparseLaw d n fun A =>
    let x := marks d n A
    let p := rounded δ (S x)
    ((x,S x,shifted d z n p A), fun r => ⨅ j, singularValues
      (edgeMatrix d ((√(1+p/√n) : ℝ)*z n r) A) j)

lemma retain_first {I : Type*} {l : Filter I} {S : I → Marks → ℝ} {δ : I → ℝ} {n : I → ℕ}
    (h : Tendsto (fun i => law (graph d) (marks d) (shifted d z) (S i) (δ i) (n i)) l
      (𝓝 (target μ perron_cont (clouds_continuous d v (fun _ => 0))))) :
    Tendsto (fun i => observed d z (S i) (δ i) (n i)) l (𝓝 (finalLaw d v μ)) := by
  let ρ := target μ perron_cont (clouds_continuous d v (fun _ => 0))
  have hc : Continuous fun x : Tuple Γ => x.2.2 := continuous_snd.snd
  have m : Measurable (withFirst (Γ := Γ)) := measurable_with_firsts hc
  have full : ∀ᵐ x ∂(ρ : Measure (Tuple Γ)), ∀ r, 0 < (x.2.2 r).pt 0 := by
    unfold ρ
    rw [target_eq, ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff (measurable_fst.prodMk ((perron_cont.measurable.comp measurable_fst).prodMk
      measurable_snd)).aemeasurable (open_nonempty_clouds hc).measurableSet).mpr ?_
    simp only [ae_all_iff]
    intro r
    exact (Measure.quasiMeasurePreserving_snd (μ := (μ : Measure Marks))).ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun i => (ginibreEdge (symmetry (v i))
        ((0-0)/√(d/(d-1))) : Measure Cloud)) r).ae (gaussLaw_nonempty (symmetry_kind (v r)) one_pos _))
  have c : ContinuousAt (fun a : ProbabilityMeasure (Tuple Γ) => a.map withFirst) ρ :=
    continuousAt_with_firsts hc full
  refine (c.tendsto.comp h).congr fun i => ?_
  refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
  simp only [Function.comp_def, withFirst, shifted, cloud_first]
  rfl

variable (joint : Joint d v μ) (hz : ∀ n r, ‖z n r‖ = 1)
    (conv : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (ha : NullSingletonClass ((μ : Measure Marks).map perronMark))
    (hat : ∀ k, NullSingletonClass ((μ : Measure Marks).map (growthMark k)))
    (hc : TendstoInMeasure (μ : Measure Marks) growthMark atTop perronMark)

include joint hz conv real ha

theorem model_exact :
    Tendsto (fun t : ℝ × ℕ => observed d z perronMark t.1 t.2)
      ((𝓝[>] 0).curry atTop) (𝓝 (finalLaw d v μ)) := by
  refine retain_first (S := fun _ => perronMark) (δ := Prod.fst) (n := Prod.snd) ?_
  exact exact_iterated (graph d) (marks d) (shifted d z) perron_cont
    (clouds_continuous d v (fun _ => 0)) (shifted_joint joint hz conv real) ha

theorem model_exact_diagonal :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => observed d z perronMark (δ n) n) atTop (𝓝 (finalLaw d v μ)) :=
  exact_diagonal (model_exact joint hz conv real ha)

include hat hc

theorem model_finite :
    Tendsto (fun t : ℝ × ℕ × ℕ => observed d z (growthMark t.2.1) t.1 t.2.2)
      ((𝓝[>] 0).curry (atTop.curry atTop)) (𝓝 (finalLaw d v μ)) := by
  refine retain_first (S := fun t : ℝ × ℕ × ℕ => growthMark t.2.1)
    (δ := Prod.fst) (n := fun t => t.2.2) ?_
  exact finite_iterated (graph d) (marks d) (shifted d z) perron_cont
    (clouds_continuous d v (fun _ => 0)) (shifted_joint joint hz conv real) ha
    growth_cont (fun k _ => hat k) hc

theorem model_finite_diagonal :
    ∃ (δ : ℕ → ℝ) (κ : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto κ atTop atTop ∧ Tendsto (fun n => observed d z (growthMark (κ n)) (δ n) n)
        atTop (𝓝 (finalLaw d v μ)) :=
  finite_diagonal (model_finite joint hz conv real ha hat hc)

end SparseEdge.Limit.PathRound
