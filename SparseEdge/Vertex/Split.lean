module

public import SparseEdge.Matrix.CenteredList
public import SparseEdge.Resolvent.TwoWidths
public import SparseEdge.Resolvent.Vertex

@[expose] public section


/-! # The deleted vertex in the centred matrix

Delete the vertex `k` of a matrix with centred entries `(b-p)/√d`. The entries split into independent groups: the
minor, the column `y` of `k` (incoming), and the loop together with the row of `k` (outgoing, the "fresh" bits).

* Algebra: in terms of these groups the numbers of `Resolvent/Deletion` are the quadratic forms `outForm` and `inForm`
  in one list each, and the two linear forms `errTerm`, `errDot` in the fresh bits. The coefficients of the linear
  forms depend on the minor and on `y` only.
* Probability (`centered_split` and `Fine.Site.minor_law`, from `vertex_split` in `Matrix/Lists`): the law of the
  matrix is the product of the laws of the groups, and the minor has the law of a matrix of size `n` with the same
  edge probability.

So the fresh bits can be integrated first, and both linear forms have mean zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped NNReal ComplexConjugate
namespace SparseEdge.Green.Micro
open SingularValues Resolvent

/-! ### The forms -/

variable {n : ℕ} (d : ℝ≥0) (p : unitInterval)

/-- The column of the deleted vertex, as a vector on both copies of the minor. -/
def inCol (y : Fin n → Bool) : Matrix (Copy n) Unit ℂ :=
  Matrix.of fun j _ => Sum.elim (fun i => (coord d p i y : ℂ)) (fun _ => 0) j

variable (H : Matrix (Copy n) (Copy n) ℂ) (η : ℝ)

/-- The quadratic form of the outgoing list. -/
def outForm := quadratic d p (imagBlock H η Sum.inr) η

/-- The quadratic form of the incoming list. -/
def inForm := quadratic d p (imagBlock H η Sum.inl) η

/-- The difference between `z` and the mixed entry, as a linear form in the fresh bits. -/
def errTerm (y : Fin n → Bool) :=
  withLoop d p 1 (fun j => -(G H η * inCol d p y) (.inr j) ())

/-- The mixed insertion, as a linear form in the fresh bits. -/
def errDot (y : Fin n → Bool) :=
  withLoop d p 0 (fun j => (-(η:ℂ) * Complex.I) *
    (G H η * G H η * inCol d p y) (.inr j) ())

/-- The incoming form is the Schur input of the incoming column. -/
lemma inCol_input (y : Fin n → Bool) :
    schurInput H η (inCol d p y) () = inForm d p H η y := by
  rw [schurInput, Matrix.mul_assoc, Matrix.mul_apply]
  simp [inCol, Matrix.mul_apply, Fintype.sum_sum_type, Complex.im_sum, mul_sum,
    inForm, quadratic, imagBlock]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-! ### The random model -/

section Model
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℝ≥0} (M : BernoulliModel P d)
  (k : Fin (n+1))

/-- The bits of the minor in the random model. -/
def minorBits (ω : Ω) := cutBits k (M.A _ ω)

/-- The loop and the outgoing list in the random model. -/
def freshBits (ω : Ω) := (M.A _ ω k k, outgoing M k ω)

private lemma model_split : MeasurePreserving (fun ω => (minorBits M k ω, incoming M k ω, freshBits M k ω)) P
    ((bernoulliMatrix n (edgeProb d (n+1))).prod
      ((bitLaw (Fin n) (edgeProb d (n+1))).prod (fresh n (edgeProb d (n+1))))) :=
  (vertex_split k _).comp ⟨M.measurable _, M.law _⟩

/-- The minor has the Bernoulli product law with the original edge probability. -/
theorem Fine.Site.minor_law (k : Fin (n+1)) :
    MeasurePreserving (minorBits M k) P (bernoulliMatrix n (edgeProb d (n+1))) :=
  measurePreserving_fst.comp (model_split M k)

/-- Integrate the fresh bits first, then the incoming list, then the minor. -/
theorem centered_split [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (f : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → E) :
    let p := edgeProb d (n+1)
    (∫ ω, f (minorBits M k ω) (incoming M k ω) (freshBits M k ω) ∂P) =
      ∫ b, ∫ y, ∫ x, f b y x ∂fresh n p ∂bitLaw (Fin n) p ∂P.map (minorBits M k) := by
  intro p
  let g (q : Sample n × (Fin n → Bool) × Bool × (Fin n → Bool)) := f q.1 q.2.1 q.2.2
  rw [(Fine.Site.minor_law M k).map_eq]
  refine ((integral_map (model_split M k).measurable.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable).symm.trans ?_)
  rw [(model_split M k).map_eq, integral_prod _ Integrable.of_finite]
  exact integral_congr_ae (ae_of_all _ fun b => integral_prod _ Integrable.of_finite)

end Model
end SparseEdge.Green.Micro
