module

public import SparseEdge.Bulk.EdgeCanonical

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeCanonical
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil

abbrev aux (a : ℕ → ℕ) (n : ℕ) (_ : Index (a n) → ℝ) : Unit → ℝ := 0

lemma compare {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    CompareCounts (fun n => law (a n)) (fun n => law (b n))
      (fun n (_ : Unit) => edgeMatrix complexNoise (a n)) (fun n (_ : Unit) => edgeMatrix complexNoise (b n))
      (fun n _ => edgeSlope (a n)) (fun n _ => edgeSlope (b n)) (aux a) (aux b) := by
  intro A _ w κ hk G
  have h : complexNoise = complexNoise ∨ complexNoise = realNoise := .inl rfl
  exact (edge_same h ha hb).merge (edge_input h ha) (edge_input h hb) w κ hk
    (G.compContinuous ⟨fun x => (0,x.2), continuous_const.prodMk continuous_snd⟩)

variable {I : Type*} [Fintype I] (D : I → TestData)

def vector (m : ℕ) (g : Index m → ℝ) (i : I) := (D i).eval m g

omit [Fintype I] in
lemma measurable_vector (m : ℕ) : Measurable (vector D m) :=
  measurable_pi_iff.mpr fun i => (D i).measurable m

set_option maxHeartbeats 800000 in
theorem cauchy (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    CauchySeq fun m => ∫ g, F (vector D m g) ∂law m := by
  rcases isEmpty_or_nonempty I with empty | nonempty
  · have e (m) (g : Index m → ℝ) : vector D m g = 0 := Subsingleton.elim _ _
    simp only [e,integral_const,probReal_univ,one_smul]
    exact cauchySeq_const (β := ℕ) (F 0)
  refine cauchy_of_pairs fun a b ha hb => ?_
  have h : complexNoise = complexNoise ∨ complexNoise = realNoise := .inl rfl
  let f (i : I) (x : Record Unit Unit) := markedTest (D i).g (D i).R (x.2 ())
  exact transfer_tests (edge_input h ha) (edge_input h hb)
    (X := aux a) (X' := aux b) (fun _ => measurable_const) (fun _ => measurable_const)
    (compare ha hb) f (fun n i => (D i).measurable (a n)) (fun n i => (D i).measurable (b n))
    (fun i => (markedTest_window _ (D i).cont (D i).sym).readable ()
      (good (D i).pos (D i).clear ha) (good (D i).pos (D i).clear hb)) F hF
end SparseEdge.Bulk.EdgeCanonical
