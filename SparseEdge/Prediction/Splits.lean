module

public import SparseEdge.Prediction.PencilData

@[expose] public section


/-! # Completions which separate at several times

This file has only definitions. Finitely many completions i, j, ... of a graph are given by the times h_ij at which they
separate: down to the time h_ij the completions i and j are equal, and given that graph they are filled independently.
Such an array comes from a rooted tree if and only if h_ij ≤ max(h_ik, h_kj) (`SplitTimes`).

*Graphs.* A set S of completions is one branch of the tree between the times `outside h S`, at which it separates from
the others, and `within h S`, at which it splits. During this time all i ∈ S get the same new edges. So there is one
independent family of edges for each S, and the completion i is the union over the S which contain i (`splitsLaw`,
`splitCopy`). Sets which are never a branch get no edges.

*Gaussian matrices.* `mixed a` is the family of copies Σ_k a_ik G_k of independent Gaussian matrices G_k. If the rows of a
are unit vectors these are standard Gaussian matrices, and the correlation of two copies is the product of their rows. For
split times the G_k are again indexed by the sets S. The variance of the part S is the loss of correlation along the branch
(`splitCoef`), so that the copies i and j have the correlation C(h_ij), for any decreasing C with C(0) = 1, C(∞) = 0. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {ι K : Type*}

/-- The times at which the leaves of a rooted tree separate. -/
structure SplitTimes (h : ι → ι → ℝ≥0∞) : Prop where
  self : ∀ i, h i i = 0
  symm : ∀ i j, h i j = h j i
  ultra : ∀ i j k, h i j ≤ max (h i k) (h k j)

/-- The time at which the set S splits. It is zero for one completion. -/
def within (h : ι → ι → ℝ≥0∞) (S : Finset ι) : ℝ≥0∞ := ⨆ i ∈ S, ⨆ j ∈ S, h i j

/-- The time at which the set S separates from the other completions. It is infinite for the set of all completions. -/
def outside (h : ι → ι → ℝ≥0∞) (S : Finset ι) : ℝ≥0∞ := ⨅ i ∈ S, ⨅ j ∉ S, h i j

/-! ### Graphs -/

/-- Independent edges for each branch S, filled between the times `outside h S` and `within h S`. -/
def splitsLaw [Fintype ι] (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : Measure (Finset ι → Sample n) :=
  open Classical in
  Measure.pi fun S => bernoulliMatrix n (fresh (keep d (outside h S) n) (keep d (within h S) n))

instance [Fintype ι] (d : ℝ≥0) (h : ι → ι → ℝ≥0∞) (n : ℕ) : IsProbabilityMeasure (splitsLaw d h n) := by
  unfold splitsLaw; infer_instance

open Classical in
/-- The completion i has the edges of all branches which contain i. -/
def splitCopy {n : ℕ} (i : ι) (ω : Finset ι → Sample n) : Sample n := fun x y => decide (∃ S, i ∈ S ∧ ω S x y)

/-! ### Gaussian matrices -/

variable {N : Noise} {m : ℕ}

/-- The Gaussian matrix Σ_k a_ik G_k. -/
def mixed [Fintype K] (a : ι → K → ℝ) (i : ι) (g : K → space N m) : space N m := ∑ k, a i k • g k

/-- The correlation of two copies. -/
def rowCorr [Fintype K] (a : ι → K → ℝ) (i j : ι) : ℝ := ∑ k, a i k*a j k

abbrev partsLaw (N : Noise) (K : Type*) [Fintype K] (m : ℕ) : Measure (K → space N m) := Measure.pi fun _ => distLaw N m

open Classical in
/-- The coefficients for the split times h, if two copies which separate at the time s have the correlation C(s). -/
def splitCoef (C : ℝ≥0∞ → ℝ) (h : ι → ι → ℝ≥0∞) (i : ι) (S : Finset ι) : ℝ :=
  if i ∈ S then √(C (within h S)-C (outside h S)) else 0

/-- The correlation 1 - s/T of copies given the graph retained at T, and zero for s ≥ T. -/
def linearCorr (T : ℝ) (s : ℝ≥0∞) : ℝ := if s = ∞ then 0 else max 0 (1-s.toReal/T)

/-- The mean of a test of all counts of Δ_q + √T Σ_k a_ik G_k. -/
def mixedMean {I : Type*} [Fintype K] {n : ℕ} (N : Noise) (κ : I → ℝ) (F : (ι × I → ℝ) → ℝ) (T : ℝ) (a : ι → K → ℝ)
    (Δ : I → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∫ g, F fun q => Resolvent.reg (κ q.2) (Δ q.2+√T • N.mat (mixed a q.1 g)) ∂partsLaw N K n

/-- The mean of a test of all counts of the Ginibre pencils of size m at the points w_q. -/
def canonicalMixed {I : Type*} [Fintype K] (N : Noise) (κ : I → ℝ) (F : (ι × I → ℝ) → ℝ) (m : ℕ) (a : ι → K → ℝ)
    (w : I → ℂ) : ℝ :=
  ∫ g, F fun q => Resolvent.reg (κ q.2) (Eigen.pencil (Limit.edgeMatrix N m (mixed a q.1 g)) (Limit.edgeSlope m) (w q.2))
    ∂partsLaw N K m

/-! ### Statistics of a window and singular value counts -/

open Bulk.JointEdge

/-- A view of the window, or the number of singular values at the deterministic shift z + w/√n, smoothed at the width κ. -/
inductive Statistic where
  | view (q : View)
  | count (w : ℂ) (κ : ℝ) (pos : 0 < κ)

namespace Statistic

/-- Overlaps are read only at nonreal directions. -/
def Fits (v : ℂ) : Statistic → Prop
  | view q => ViewFits v q
  | count .. => True

/-- The statistic of a graph in the direction r. -/
def graph {Γ : Type*} (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : Γ) (n : ℕ) (A : Sample n) : Statistic → ℝ
  | view q => actual d z r n A q
  | count w κ _ => Resolvent.reg κ ((MicroLaw.Closing.scale n:ℂ)⁻¹ • shifted d (z n r+w/√n) A)

/-- The statistic of a Ginibre matrix of size m at the score p. A count is read at the point (v̄w - p/2)/√c and at the
width κ/c^(1/4), c = d/(d-1). -/
def ginibre (d : ℝ) (v : ℂ) (p : ℝ) (m : ℕ) (g : space N m) : Statistic → ℝ
  | view q => q.observe d p (pencilAt N m g)
  | count w κ _ => Resolvent.reg (κ/√√(d/(d-1)))
      (Eigen.pencil (Limit.edgeMatrix N m g) (Limit.edgeSlope m) (recenter (d/(d-1)) v p w))

end Statistic

end SparseEdge.Prediction
