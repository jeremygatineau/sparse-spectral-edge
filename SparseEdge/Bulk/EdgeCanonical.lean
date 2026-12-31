module

public import SparseEdge.Bulk.EdgeSimple
public import SparseEdge.Limit.WindowTransfer

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeCanonical
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil

abbrev Index (m : ℕ) := Fin m × Fin m × Fin complexNoise.c
abbrev law (m : ℕ) := std (Index m)
def window (m : ℕ) (g : Index m → ℝ) : WindowPencil :=
  ⟨m,edgeMatrix complexNoise m g,edgeSlope m⟩

def Clear (R : ℝ) := ∀ᵐ x ∂(edgeLaw complexNoise : Measure Configuration), points x (sphere 0 R) = 0

lemma matrix_measurable (m : ℕ) : Measurable (edgeMatrix complexNoise m) :=
  (edge_input (N := complexNoise) (.inl rfl) tendsto_id).measurable_pencil m ()

lemma zero_limit : TestLimit (fun m g => (window m g).roots) law
    (edgeLaw complexNoise : Measure Configuration) := by
  intro k f tf
  have t := edge_process (N := complexNoise) (.inl rfl) tf
  have m (n : ℕ) : Measurable fun (g : Index n → ℝ) i => statistic (f i) (window n g).roots :=
    Measurable.of_eval fun i => measurable_roots (matrix_measurable n) (measurable_const (a := edgeSlope n)) _ (tf i)
  refine ⟨fun n => (m n).aemeasurable,t.aemeasurable_limit,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_⟩
  intro F
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t.tendsto F).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (integral_map (t.forall_aemeasurable n) F.continuous.aestronglyMeasurable).trans
    ((edge_mean (N := complexNoise) hn tf F).symm.trans
      (integral_map (m n).aemeasurable F.continuous.aestronglyMeasurable).symm)

lemma good {R : ℝ} (hr : 0 < R) (clear : Clear R) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Probable (fun n => law (a n)) (fun n => window (a n)) R := by
  refine probable (edge_input (N := complexNoise) (.inl rfl) ha) () hr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := separation zero_limit edgeLaw_simple hr clear he
  exact ⟨δ,hδ,ha.eventually h⟩

structure TestData where
  R : ℝ
  pos : 0 < R
  clear : Clear R
  g : MarkFamily
  cont : ∀ k, Continuous (g k)
  sym : SymmetricMarks g
  bound : ℝ
  bd : ∀ k x, |g k x| ≤ bound

def TestData.eval (D : TestData) (m : ℕ) (g : Index m → ℝ) :=
  markedTest D.g D.R (window m g)

lemma TestData.measurable (D : TestData) (m : ℕ) : Measurable (D.eval m) :=
  measurable_markedTest D.R D.cont (matrix_measurable m) (measurable_const (a := edgeSlope m))

lemma TestData.le (D : TestData) (m : ℕ) (g : Index m → ℝ) : |D.eval m g| ≤ D.bound :=
  D.bd (diskSize D.R (window m g)) _

end SparseEdge.Bulk.EdgeCanonical
