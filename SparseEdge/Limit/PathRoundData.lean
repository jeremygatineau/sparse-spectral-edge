module

public import SparseEdge.Rate.Ginibre
public import SparseEdge.Limit.PathRound
public import SparseEdge.Perron.Statement
public import SparseEdge.Walks.RecenteringJoint

@[expose] public section


/-! # The joint path law at deterministic shifts -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks MicroLaw MicroLaw.Process MicroLaw.Closing
open SingularValues
set_option linter.unusedSectionVars false

abbrev Marks := (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

def marks (d : ℝ) (n : ℕ) (A : Sample n) : Marks :=
  ((Perron.perron d A, MicroLaw.score d (d/n) A), fun i => walkTerm d i ⟨n,A⟩,
    fun i => growth d (i+1) A)

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

def clouds (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) (p : ℝ) : ProbabilityMeasure (Γ → Cloud) :=
  ⟨Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((p-w r)/√(d/(d-1))) : Measure Cloud), inferInstance⟩

set_option maxHeartbeats 800000 in
lemma clouds_continuous (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) : Continuous (clouds d v w) := by
  have e (p : ℝ) : clouds d v w p = (MicroLaw.Process.piece (fun r => symmetry (v r))
      (fun r => w r/√(d/(d-1))) 1 (p/√(d/(d-1)),0)).map Prod.fst := by
    refine Subtype.ext (Eq.symm ?_)
    change Measure.map Prod.fst ((Measure.pi fun r => (ginibreEdge (symmetry (v r))
      (p/√(d/(d-1))-w r/√(d/(d-1))) : Measure Cloud)).prod (Measure.dirac (0:ℝ))) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    change Measure.pi _ = Measure.pi (fun r => (ginibreEdge (symmetry (v r)) ((p-w r)/√(d/(d-1))) : Measure Cloud))
    apply congrArg Measure.pi
    funext r
    rw [sub_div]
  rw [show clouds d v w = _ from funext e]
  exact (ProbabilityMeasure.continuous_map continuous_fst).comp
    ((piece_continuous _ (fun r => symmetry_kind (v r)) one_pos).comp
      ((continuous_id.div_const _).prodMk continuous_const))

def limit (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) (μ : ProbabilityMeasure Marks) :
    ProbabilityMeasure (Marks × (Γ → Cloud)) :=
  mix μ (fun x => (diracProba x).prod (clouds d v w x.1.1))
    (measurable_of_weak (ProbabilityMeasure.continuous_prod.comp
      (continuous_diracProba.prodMk ((clouds_continuous d v w).comp continuous_fst.fst))))

def Joint (d : ℝ) (v : Γ → ℂ) (μ : ProbabilityMeasure Marks) : Prop :=
  ∀ (z : Γ → ℕ → ℂ), (∀ r, Tendsto (z r) atTop (𝓝 (v r))) →
    (∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0) →
    ∀ w : Γ → ℝ, (∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) →
    Tendsto (fun n => sparseLaw d n fun A =>
      (marks d n A, fun r => cloud (edgeMatrix d (z r n) A))) atTop (𝓝 (limit d v w μ))

end SparseEdge.Limit.PathRound
