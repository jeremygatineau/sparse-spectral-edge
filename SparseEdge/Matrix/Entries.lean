module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Matrix.Model

@[expose] public section


/-! # The mean of the resolvent trace as the mean of one entry

The law of the random matrix does not depend on the names of the vertices (`entries_exchange`, `relabel_law`). So a
statistic of a vertex that commutes with relabelling has the same mean at all vertices, and this is the mean of its
average (`vertex_average`). For the diagonal of the resolvent the average is the normalized trace
(`BernoulliModel.integral_resolventMean`). -/
open Filter Topology MeasureTheory Real ProbabilityTheory Matrix
open scoped NNReal
noncomputable section
namespace SparseEdge.SingularValues
open Resolvent

variable {n : ℕ}

/-- Relabel the vertices of a 0-1 matrix. -/
def relabel (σ : Equiv.Perm (Fin n)) (a : Sample n) : Sample n :=
  fun i j => a (σ i) (σ j)

lemma shifted_relabel (d : ℝ) (z : ℂ) (σ : Equiv.Perm (Fin n)) (a : Sample n) :
    shifted d z (relabel σ a) = (shifted d z a).submatrix σ σ := by
  ext i j
  simp only [shifted, relabel, submatrix_apply, of_apply]
  simp only [σ.injective.eq_iff]
  rfl

/-- A matrix of independent entries with the same law is invariant under permutations of the entries. -/
lemma entries_exchange (ν : Measure Bool) [SigmaFinite ν] (e : Equiv.Perm (Fin n × Fin n)) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν).map (fun a i j => a (e (i, j)).1 (e (i, j)).2) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν := by
  refine Measure.ext_of_singleton fun a => ?_
  have h : (fun (a : Sample n) i j => a (e (i, j)).1 (e (i, j)).2) ⁻¹' {a} =
      {fun i j => a (e.symm (i, j)).1 (e.symm (i, j)).2} := by
    ext b
    constructor <;> rintro rfl <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), h]
  simp only [Measure.pi_singleton, ← Fintype.prod_prod_type (f := fun p => ν {a (e.symm p).1 (e.symm p).2}),
    ← Fintype.prod_prod_type (f := fun p => ν {a p.1 p.2})]
  exact e.symm.prod_comp fun p => ν {a p.1 p.2}

/-- A product of identical entry laws is invariant under relabelling. -/
lemma pi_pi_map_relabel (ν : Measure Bool) [SigmaFinite ν] (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν).map (relabel σ) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν :=
  entries_exchange ν (σ.prodCongr σ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℝ≥0}

/-- The law of the matrix is invariant under relabelling. -/
lemma relabel_law (p : unitInterval) (σ : Equiv.Perm (Fin n)) :
    (bernoulliMatrix n p).map (relabel σ) = bernoulliMatrix n p :=
  pi_pi_map_relabel _ σ

/-- For a law invariant under relabelling, the mean of a covariant statistic at one vertex is the mean of its average
over the vertices. -/
theorem vertex_average {μ : Measure (Sample n)} [IsFiniteMeasure μ] (inv : ∀ σ, μ.map (relabel σ) = μ)
    (X : Sample n → Fin n → ℝ) (cov : ∀ σ A i, X (relabel σ A) i = X A (σ i)) (j : Fin n) :
    ∫ A, (∑ i, X A i)/(n : ℝ) ∂μ = ∫ A, X A j ∂μ := by
  have eq (i : Fin n) : ∫ A, X A i ∂μ = ∫ A, X A j ∂μ := by
    have h := integral_map (μ := μ) (φ := relabel (Equiv.swap i j)) (f := fun A => X A i)
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    simpa only [inv, cov, Equiv.swap_apply_left] using h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  mean_simp [eq]
  simp [field]

/-- A mean over the model at one size is a mean over a finite space. -/
lemma _root_.SparseEdge.Green.model_mean (M : BernoulliModel P d) (F : Sample n → ℝ) :
    ∫ ω, F (M.A n ω) ∂P = ∫ A, F A ∂matrixLaw d n := by
  rw [matrixLaw, ← M.law, integral_map (M.measurable _).aemeasurable (measurable_of_finite F).aestronglyMeasurable]

/-- The mean of the normalized trace is the mean of the diagonal entry at any vertex. -/
theorem BernoulliModel.integral_resolventMean [IsProbabilityMeasure P] (M : BernoulliModel P d) (z : ℂ) {η : ℝ}
    (hη : 0 < η) (j : Fin n) :
    ∫ ω, resolventMean (M.singular z) η n ω ∂P = ∫ ω, imagDiag η (shifted d z (M.A n ω)) j ∂P := by
  simp only [M.resolventMean_eq z hη, normTrace_diag hη]
  rw [Green.model_mean M fun A => (∑ i, imagDiag η (shifted d z A) i)/(n:ℝ),
    Green.model_mean M fun A => imagDiag η (shifted d z A) j]
  exact vertex_average (relabel_law _) (fun A => imagDiag η (shifted d z A))
    (fun σ A i => by rw [shifted_relabel, imagDiag_submatrix]) j

end SparseEdge.SingularValues
