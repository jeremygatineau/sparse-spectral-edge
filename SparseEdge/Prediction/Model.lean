module

public import SparseEdge.Bulk.JointFixed
public import SparseEdge.Bulk.JointCompare

@[expose] public section


/-! # Completions of a retained graph, and correlated Ginibre matrices

This file has only definitions, for the two theorems on edge removal.

*Graphs.* `keep d h n` is the entry probability p_h with odds e^(-h/√n) d/(n-d), and p_∞ = 0. A completion of the
retained graph keeps its edges and fills each other entry independently with probability (p_0-p_h)/(1-p_h). For the
finitely many n ≤ d the values are a convention, on which no limit depends. The sample
space of several completions is the product of the retained graph and the independent fillings (`copiesLaw`,
`completion`).

*Ginibre matrices.* The copies are √ρ G_0 + √(1-ρ) G_i with independent Gaussian matrices. Two of them have the
correlation ρ at each entry. At the size m and the time τ the correlation is √m/(√m+τ), and 0 for τ = ∞. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Bulk.EdgeIndependent


/-! ### Graphs -/

/-- The entry probability of the retained graph after the time h. -/
def keep (d : ℝ) (h : ℝ≥0∞) (n : ℕ) : unitInterval := if h = ∞ then 0 else tilt d h.toReal n

/-- The probability with which an empty entry is filled to pass from density r to density p. -/
def fresh (r p : unitInterval) : unitInterval :=
  if h : r ≤ p ∧ r < 1 then ⟨((p:ℝ)-r)/(1-r), div_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 r.2.2),
    (div_le_one (sub_pos.2 (by exact_mod_cast h.2))).2 (by linarith [p.2.2])⟩ else 0

variable {ι : Type*} {n : ℕ}

/-- The union of two graphs. -/
def fill (A B : Sample n) : Sample n := fun i j => A i j || B i j

/-- The i-th completion of the retained graph ω.1. -/
def completion (i : ι) (ω : Sample n × (ι → Sample n)) : Sample n := fill ω.1 (ω.2 i)

variable [Fintype ι]

/-- The retained graph at the time h and independent fillings, one for each copy. -/
def copiesLaw (d : ℝ≥0) (h : ℝ≥0∞) (ι : Type*) [Fintype ι] (n : ℕ) : Measure (Sample n × (ι → Sample n)) :=
  (bernoulliMatrix n (keep d h n)).prod
    (Measure.pi fun _ : ι => bernoulliMatrix n (fresh (keep d h n) (edgeProb d n)))

instance (d : ℝ≥0) (h : ℝ≥0∞) (n : ℕ) : IsProbabilityMeasure (copiesLaw d h ι n) := by
  unfold copiesLaw; infer_instance

/-- The graph obtained from A by replacing the entries with a mark in B by those of C. -/
def refresh (A B C : Sample n) : Sample n := fun i j => if B i j then C i j else A i j

/-- A graph, the marks of the entries to be drawn again, each with probability 1-r, and an independent graph. -/
def refreshLaw (d : ℝ≥0) (r : unitInterval) (n : ℕ) : Measure (Sample n × Sample n × Sample n) :=
  (graphLaw d n).prod ((bernoulliMatrix n (unitInterval.symm r)).prod (graphLaw d n))

/-- The retention probability e^(-h/√n) of an entry, zero at h = ∞. -/
def retention (h : ℝ≥0∞) (n : ℕ) : unitInterval :=
  if h = ∞ then 0 else ⟨Real.exp (-(h.toReal/√n)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩

/-! ### Ginibre matrices -/

/-- The correlation √m/(√m+τ) of two copies of size m, zero at τ = ∞. -/
def correlation (m : ℕ) (τ : ℝ≥0∞) : ℝ := if τ = ∞ then 0 else √m/(√m+τ.toReal)

variable {N : Noise} {m : ℕ}

/-- The noises of the copies: a common one and one for each copy. -/
abbrev Shared (N : Noise) (ι : Type*) (m : ℕ) := Option ι → space N m

/-- The i-th copy at correlation ρ. -/
def copy (ρ : ℝ) (i : ι) (g : Shared N ι m) : space N m := √ρ • g none+√(1-ρ) • g (some i)

abbrev sharedLaw (N : Noise) (ι : Type*) [Fintype ι] (m : ℕ) : Measure (Shared N ι m) :=
  Measure.pi fun _ : Option ι => distLaw N m

/-- The windows of all copies on one probability space. -/
def windows (N : Noise) (D : Disks) (m : ℕ) (ρ : ℝ) (g : Shared N ι m) (i : ι) : Window :=
  sample N D m (copy ρ i g)

omit [Fintype ι] in
lemma measurable_copy (ρ : ℝ) (i : ι) : Measurable (copy (N := N) (m := m) ρ i) := by
  unfold copy; fun_prop

omit [Fintype ι] in
lemma measurable_windows (D : Disks) (ρ : ℝ) : Measurable (windows (ι := ι) N D m ρ) :=
  measurable_pi_iff.2 fun i => (sample_meas N D m).comp (measurable_copy ρ i)

/-- The joint law of the windows of the copies at size m and time τ. -/
def finiteCopies (N : Noise) (D : Disks) (ι : Type*) [Fintype ι] (τ : ℝ≥0∞) (m : ℕ) : ProbabilityMeasure (ι → Window) :=
  ⟨(sharedLaw N ι m).map (windows N D m (correlation m τ)),
    (Measure.isProbabilityMeasure_map_iff (measurable_windows D _).aemeasurable).2 inferInstance⟩

end SparseEdge.Prediction
