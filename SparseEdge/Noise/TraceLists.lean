module

public import SparseEdge.Noise.TraceMoment
public import SparseEdge.Noise.TraceSplit
public import SparseEdge.Noise.TraceVertex

@[expose] public section


/-! # Fresh incident lists of bits and Gaussian coordinates -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev t := size n^(-(3/4):ℝ)*√S.intensity

def bits (y : Fin n → Bool) (j : Fin n) : ℂ := (coord d S.p j y : ℂ)
def row (y : ListDraw n S.F) := S.bits y.1 + rowDraw S.F S.t y.2
def col (y : ListDraw n S.F) := S.bits y.1 + rowDraw (conjugated S.F) S.t y.2

abbrev Lists (S : Trial d n L) := ListDraw n S.F × Loop S.F × ListDraw n S.F
abbrev ρ := (listLaw n S.F S.p).prod (freshLaw n S.F S.p)

lemma remove_assembled (k : Fin (n+1)) (M : Draw n S.F) (y : S.Lists) :
    remove S.F k (assemble S.F k (M,y)) = M := congrArg Prod.fst (split_assemble S.F k (M,y))

end SparseEdge.TraceLaw.Noisy.Trial
