module

public import SparseEdge.Limit.JointLaw
public import SparseEdge.Assembly.Model

@[expose] public section


/-! # Moving shifts with the Perron fluctuation, score, clouds and first points -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open SingularValues Walks MicroLaw MicroLaw.Process MicroLaw.Closing Perron Assembly

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ} {w : Γ → ℝ}

/-- Add the first points to the state and put the two scalar coordinates together. -/
def withFirst (x : ℝ × State Γ) : (ℝ × ℝ) × (Γ → Cloud) × (Γ → ℝ) :=
  ((x.1,x.2.2), x.2.1, fun r => (x.2.1 r).first)

private lemma joint_states [Nonempty Γ] (hd : 1 < (d:ℝ)) (Y : ∀ n, Sample n → Γ → Cloud)
    (hs : Tendsto (fun n => sparseLaw d n fun A => (Y n A, graphScore d n A)) atTop
      (𝓝 (randomEdgeJoint d v w)))
    (hp : Tendsto (fun n => sparseLaw d n fun A => (Y n A, perron d A)) atTop
      (𝓝 (randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ))))) :
    Tendsto (fun n => sparseLaw d n fun A => (perron d A, Y n A, graphScore d n A))
      atTop (𝓝 (jointEdge d v w)) := by
  refine jointEdge_of_marginals v w hd (hs.congr fun n => ?_) (hp.congr fun n => ?_)
  · symm; exact Subtype.ext (Measure.map_map measurable_snd .of_discrete)
  · symm; exact Subtype.ext (Measure.map_map ((measurable_fst.comp measurable_snd).prodMk measurable_fst) .of_discrete)

/-- Forget a single auxiliary cloud at 1. This keeps the singular-value
theorem independent of any eigenvalue-window limit. -/
private lemma empty_edge [IsEmpty Γ] (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (w : Γ → ℝ)
    (Y : ∀ n, Sample n → Γ → Cloud) :
    Tendsto (fun n => sparseLaw d n fun A => (perron d A, Y n A, graphScore d n A))
      atTop (𝓝 (jointEdge d v w)) := by
  let z : Unit → ℕ → ℂ := fun _ _ => 1
  let u : Unit → ℂ := fun _ => 1
  have hu : ∀ i, ‖u i‖ = 1 := fun _ => norm_one
  have sep : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ conj (u j) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have off : ∀ i, Tendsto (fun n : ℕ => √n*(‖z i n‖^2-1)) atTop (𝓝 0) := by simp [z]
  have t := joint_states (w := fun _ => 0) hd (fun n A i => cloud (MicroLaw.Closing.edgeMatrix d (z i n) A))
    (C09_ginibre_joint hd z u hu (fun _ => tendsto_const_nhds) sep (by simp [z]) off).1
    (perron_edge hd z hu (fun _ => tendsto_const_nhds) sep (by simp [z]) off)
  let add (p : ℝ × ℝ) : ℝ × State Γ := (p.1,fun i => isEmptyElim i,p.2)
  have c : Continuous add := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  let drop (x : ℝ × State Unit) := add (x.1,x.2.2)
  have cd : Continuous drop := c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have e : (jointEdge d u (fun _ => 0)).map drop = jointEdge d v w := by
    refine Subtype.ext ?_
    change Measure.map (add ∘ fun x : ℝ × State Unit => (x.1,x.2.2)) (jointEdge d u (fun _ => 0) : Measure (ℝ × State Unit)) = _
    rw [← Measure.map_map c.measurable (by fun_prop), jointEdge_pair, ← jointEdge_pair d v w,
      Measure.map_map c.measurable (by fun_prop)]
    exact (Measure.map_congr (Filter.Eventually.of_forall fun x =>
      show add (x.1,x.2.2) = id x from Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))).trans Measure.map_id
  rw [← e]
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cd).congr fun n => ?_
  refine Subtype.ext ((Measure.map_map cd.measurable .of_discrete).trans ?_)
  exact Measure.map_congr (.of_forall fun A => Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

/-- A common last step for the graph and for a random principal block.
The marginal convergence inputs are needed only for nonempty families. -/
theorem joint_edge_of_states (hd : 1 < (d:ℝ)) {k : ∀ n, Sample n → ℕ}
    (Q : ∀ n (A : Sample n), Γ → Matrix (Fin (k n A)) (Fin (k n A)) ℂ)
    (hs : Nonempty Γ → Tendsto (fun n => sparseLaw d n fun A =>
      ((fun r => cloud (Q n A r), graphScore d n A) : State Γ)) atTop (𝓝 (randomEdgeJoint d v w)))
    (hp : Nonempty Γ → Tendsto (fun n => sparseLaw d n fun A =>
      ((fun r => cloud (Q n A r), perron d A) : State Γ)) atTop
      (𝓝 (randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ))))) :
    Tendsto (fun n => sparseLaw d n fun A =>
      ((perron d A, graphScore d n A), fun r => cloud (Q n A r), fun r => ⨅ j, singularValues (Q n A r) j))
      atTop (𝓝 ((jointEdge d v w).map withFirst)) := by
  have t : Tendsto (fun n => sparseLaw d n fun A =>
      (perron d A, fun r => cloud (Q n A r), graphScore d n A)) atTop (𝓝 (jointEdge d v w)) := by
    rcases isEmpty_or_nonempty Γ with h | h
    · exact empty_edge hd v w _
    exact joint_states hd _ (hs h) (hp h)
  have pc (r) : Continuous fun x : ℝ × State Γ => x.2.1 r :=
    (continuous_apply r).comp (continuous_fst.comp continuous_snd)
  have op : IsOpen {x : ℝ × State Γ | ∀ r, 0 < (x.2.1 r).pt 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((Cloud.continuous_pt 0).comp (pc r))
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  have m : Measurable (withFirst (Γ := Γ)) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk <|
      (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun r => mf.comp (pc r).measurable)
  refine (tendsto_map_of_open t m op (fun x hx => ?_)
    ((jointEdge_ae v w hd).mono fun x hx r => (hx r).2.1)).congr fun n => ?_
  · exact ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.prodMk <|
      (continuous_fst.comp continuous_snd).continuousAt.prodMk (continuousAt_pi.2 fun r =>
        ContinuousAt.comp (f := fun x : ℝ × State Γ => x.2.1 r) (Cloud.first_continuousAt (hx r))
          (pc r).continuousAt)).continuousWithinAt
  · refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
    simp only [Function.comp_def, withFirst, cloud_first]; rfl

/-- Moving deterministic shifts, with Pₙ, Hₙ, the clouds and all least
singular values in one law. The family may be empty. -/
theorem joint_singular_limit (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) :
    Tendsto (fun n => sparseLaw d n fun A =>
      ((perron d A, graphScore d n A), fun r => cloud (MicroLaw.Closing.edgeMatrix d (z r n) A),
        fun r => ⨅ j, singularValues (MicroLaw.Closing.edgeMatrix d (z r n) A) j)) atTop
      (𝓝 ((jointEdge d v w).map withFirst)) :=
  joint_edge_of_states hd (k := fun n _ => n) (fun n A r => MicroLaw.Closing.edgeMatrix d (z r n) A)
    (fun _ => (C09_ginibre_joint hd z v hv converges distinct real lim).1)
    (fun _ => perron_edge hd z hv converges distinct real lim)

end SparseEdge.Limit
