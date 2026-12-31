module

public import Mathlib.Probability.Distributions.Bernoulli
public import SparseEdge.Resolvent.Rank
public import SparseEdge.Tools.BoundedDifferences
public import SparseEdge.Tools.Coordinates

@[expose] public section


/-! # The random matrix and its resolvent trace

`BernoulliModel` puts the adjacency matrices of all sizes on one probability space. The `n × n` matrix `A`
has independent entries, which are one with probability `d/n`. For the matrix `Q = A/√d - z` (`shifted`) the
array `singular` lists the singular values `sⱼ`, and the statistic of the coarse law is

  `mₙ(η) = n⁻¹ ∑ⱼ η/(sⱼ² + η²)`  (`resolventMean`).

* `sum_imagDiag`: the sum is the trace over one half of the resolvent of the Hermitization. So `mₙ(η)` is
  `normTrace n η Q` (`resolventMean_eq`), and the other files pass to the resolvent by this identity.
* `variance_rows`: a change of one row moves the sum by at most `1/η`, hence `Var mₙ(η) ≤ 1/(n η²)` if the rows are
  independent, whatever their laws. -/
open Filter Topology MeasureTheory Real ProbabilityTheory Matrix
open scoped NNReal
noncomputable section
namespace SparseEdge.SingularValues
open Resolvent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℝ≥0}

/-! ### The matrix and its singular values -/

/-- A 0-1 matrix: the adjacency matrix of a directed graph. -/
abbrev _root_.SparseEdge.Sample (n : ℕ) := Fin n → Fin n → Bool

/-- The number `n+1` of vertices of a matrix in which one vertex is distinguished. A matrix with `n` vertices that is
obtained by deleting a vertex keeps the normalization `size n`. -/
def _root_.SparseEdge.size (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)

lemma _root_.SparseEdge.size_pos (n : ℕ) : 0 < size n := by unfold size; positivity
lemma _root_.SparseEdge.le_size (n : ℕ) : (n:ℝ) ≤ size n := by unfold size; push_cast; linarith

/-- `B - z` for the 0-1 matrix `a`, with `B = a/√d`. -/
def shifted (d : ℝ) (z : ℂ) {n : ℕ} (a : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (((if a i j then 1 else 0 : ℝ) / √d : ℝ) : ℂ) - if i = j then z else 0

/-- The entries between the vertices other than `k`. -/
def _root_.SparseEdge.cutBits {n : ℕ} (k : Fin (n+1)) (A : Sample (n+1)) : Sample n :=
  fun i j => A (k.succAbove i) (k.succAbove j)

lemma deleted_shifted {n : ℕ} (k : Fin (n+1)) (A : Sample (n+1)) (d : ℝ) (z : ℂ) :
    deleted k (shifted d z A) = shifted d z (cutBits k A) := by
  ext i j
  simp [shifted, cutBits, Fin.succAbove_right_injective.eq_iff]; rfl

/-- Squared singular values: the eigenvalues of `QᴴQ`, with multiplicity. -/
def gramEigenvalues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  (isHermitian_conjTranspose_mul_self Q).eigenvalues j

/-- The singular values of `Q`, with multiplicity and in mathlib's order of the eigenvalues of `QᴴQ`. -/
def singularValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  √(gramEigenvalues Q j)

lemma gramEigenvalues_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ gramEigenvalues Q j :=
  eigenvalues_conjTranspose_mul_self_nonneg Q j

lemma singularValues_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    singularValues Q j ^ 2 = gramEigenvalues Q j :=
  Real.sq_sqrt (gramEigenvalues_nonneg Q j)

/-- **The trace formula** for the resolvent of the Hermitization, in terms of the singular values. -/
theorem sum_imagDiag {n : ℕ} {η : ℝ} (hη : 0 < η) (Q : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, imagDiag η Q j = ∑ j, η/(singularValues Q j^2+η^2) := by
  refine mul_left_cancel₀ hη.ne' ?_
  rw [← reg_diag hη, reg_eigen hη, Finset.mul_sum]
  simp only [singularValues_sq, ← mul_div_assoc, ← sq]
  rfl

/-! ### The trace statistic as a function of the matrix -/

/-- `mₙ(η) = n⁻¹ ∑ η/(sⱼ² + η²)` for the array `s`. -/
def resolventMean (s : (n : ℕ) → Ω → Fin n → ℝ) (η : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  1 / (n : ℝ) * ∑ j, η / (s n ω j ^ 2 + η ^ 2)

omit [MeasurableSpace Ω] in
lemma resolventMean_nonneg (s : (n : ℕ) → Ω → Fin n → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (n : ℕ) (ω : Ω) : 0 ≤ resolventMean s η n ω := by
  unfold resolventMean
  positivity

/-- `Var mₙ(η) ≤ 1/(n η²)` when the rows of the 0-1 matrix are independent, with any row laws. -/
theorem variance_rows (d : ℝ) (z : ℂ) {η : ℝ} (hη : 0 < η) {n : ℕ} {A : Ω → Sample n} (hA : Measurable A)
    (ρ : Fin n → Measure (Fin n → Bool)) [∀ i, IsProbabilityMeasure (ρ i)] (law : P.map A = Measure.pi ρ) :
    variance (fun ω => normTrace n η (shifted d z (A ω))) P ≤ 1/(n*η^2) := by
  change variance ((fun a : Sample n => normTrace n η (shifted d z a)) ∘ A) P ≤ _
  rw [← variance_map (measurable_of_finite _).aemeasurable hA.aemeasurable, law]
  refine (ProductVariance.variance_pi_le (c := 1/(n*η)) _ _ fun k x y h => ?_).trans_eq ?_
  · rw [normTrace, normTrace, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*η)]
    exact div_le_div_of_nonneg_right (reg_row hη (k := k) fun i hi => by ext j; simp [shifted, h i hi]) (by positivity)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · field_simp

/-! ### The model -/

/-- The law of an `n × n` matrix with independent Bernoulli(`p`) entries, loops included. Each entry is `true` with
probability `p`. -/
def bernoulliMatrix (n : ℕ) (p : unitInterval) : Measure (Fin n → Fin n → Bool) :=
  Measure.pi fun _ => Measure.pi fun _ => bernoulliMeasure true false p

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (bernoulliMatrix n p) := by
  unfold bernoulliMatrix; infer_instance

/-- The entry probability `d/n`, capped at `1`. Its value at `n = 0` is irrelevant: there are no entries. -/
def edgeProb (d : ℝ≥0) (n : ℕ) : unitInterval :=
  ⟨min ((d : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

/-- The law of the adjacency matrix with `n` vertices and mean degree `d`. -/
abbrev matrixLaw (d : ℝ≥0) (n : ℕ) : Measure (Sample n) := bernoulliMatrix n (edgeProb d n)

/-- Adjacency matrices of every size on one probability space. At size `n` the entries are independent
Bernoulli(`d/n`), with the probability capped at `1` for `n < d`. No relation between different sizes is assumed. -/
structure BernoulliModel (P : Measure Ω) (d : ℝ≥0) where
  A : (n : ℕ) → Ω → Fin n → Fin n → Bool
  measurable : ∀ n, Measurable (A n)
  law : ∀ n, P.map (A n) = bernoulliMatrix n (edgeProb d n)

/-- The model exists for every `d`. -/
theorem exists_bernoulliModel (d : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ Nonempty (BernoulliModel P d) :=
  ⟨(n : ℕ) → Sample n, inferInstance, Measure.infinitePi (matrixLaw d), inferInstance,
    ⟨⟨fun n ω => ω n, fun n => measurable_pi_apply n, fun n => infinitePi_eval (matrixLaw d) n⟩⟩⟩

variable (M : BernoulliModel P d) (z : ℂ)

namespace BernoulliModel

/-- The singular values of `Bₙ - z`. -/
def singular (n : ℕ) (ω : Ω) (j : Fin n) : ℝ :=
  singularValues (shifted d z (M.A n ω)) j

/-- The coarse statistic of the model is the trace per vertex of the resolvent. -/
lemma resolventMean_eq {η : ℝ} (hη : 0 < η) (n : ℕ) (ω : Ω) :
    resolventMean (M.singular z) η n ω = normTrace n η (shifted d z (M.A n ω)) := by
  rw [normTrace_diag hη, sum_imagDiag hη, resolventMean, one_div_mul_eq_div]; rfl

/-- The singular values of the model are nonnegative. -/
theorem singular_nonneg (n : ℕ) (ω : Ω) (j : Fin n) : 0 ≤ M.singular z n ω j :=
  Real.sqrt_nonneg _

end BernoulliModel

end SparseEdge.SingularValues
