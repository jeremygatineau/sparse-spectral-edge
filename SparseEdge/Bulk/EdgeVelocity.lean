module

public import SparseEdge.Bulk.EdgeMixed
public import SparseEdge.Eigen.VelocityScale

@[expose] public section


/-! # Positive semidefiniteness and the conditional velocity law

Closedness of the positive semidefinite cone permits passage to all the
limiting lists simultaneously. Strict positivity of diagonal entries uses
the conditional law of Bourgade and Dubach, proved in `Bulk/BourgadeDubach.lean`. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ComplexConjugate MatrixOrder ComplexOrder
noncomputable section
namespace SparseEdge.Bulk.EdgeMarks
open MicroLaw Eigen Limit Limit.WindowPencil EdgeCanonical EdgePositive

def gram : Set ListSpace := {x | (Matrix.of x.2.2).PosSemidef}

lemma gram_closed : IsClosed gram := by
  refine isClosed_sigma_iff.mpr fun k => ?_
  have c : Continuous (fun x : (Fin k → ℂ) × (Fin k → Fin k → ℂ) => Matrix.of x.2) :=
    continuous_snd.matrixOf
  exact (isClosed_setOfPred_posSemidef (n := Fin k) (R := ℂ)).preimage c

lemma gram_finite (R : ℝ) (A : WindowPencil) : EdgeLists.read R A ∈ gram := by
  let u := diskList R A (diskSize R A)
  let B : Matrix (Fin (diskSize R A)) (Fin A.m × Fin A.m) ℂ :=
    Matrix.of fun i k => A.l⁻¹ * projector A.Q A.l (u i) k.1 k.2
  change (Matrix.of fun i j => A.mark (u i) (u j)).PosSemidef
  suffices e : B * Bᴴ = Matrix.of fun i j => A.mark (u i) (u j) by
    rw [← e]
    exact posSemidef_self_mul_conjTranspose B
  ext i j
  simp only [B,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,conjTranspose_apply,
    Complex.star_def,map_mul,map_inv₀,mark,overlap,Matrix.trace,diag_apply,div_eq_mul_inv,mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem semidefinite (D : Disks) :
    ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i, (Matrix.of (x i).2.2).PosSemidef := by
  obtain ⟨s,hs,h⟩ := EdgeLists.chosen_subseq D.R D.pos D.clear
  refine ae_all_iff.mpr fun i => ?_
  have o : IsOpen {x : Lists | x i ∉ gram} := gram_closed.isOpen_compl.preimage (show Continuous (fun x : Lists => x i) from continuous_apply i)
  refine ae_iff.mpr (nonpos_iff_eq_zero.mp
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h o).trans
    (liminf_le_of_le (by isBoundedDefault) ?_)))
  intro c hc
  obtain ⟨n,hn⟩ := hc.exists
  refine hn.trans ?_
  change ((law (s n)).map (EdgeLists.lists D.R (s n))) {x | x i ∉ gram} ≤ 0
  rw [Measure.map_apply (EdgeLists.measurable_lists _ _) o.measurableSet]
  have e : EdgeLists.lists D.R (s n) ⁻¹' {x | x i ∉ gram} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun g bad => bad (gram_finite _ _))
  rw [e,measure_empty]

theorem strict (D : Disks) :
    ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i, ∀ j, 0 < (x i).2.2 j j := by
  filter_upwards [semidefinite D,positive D] with x hx hp i j
  refine Complex.pos_iff.mpr ⟨hp i j,?_⟩
  have e := congrArg Complex.im ((hx i).isHermitian.apply j j)
  simp only [Complex.star_def,Complex.conj_im,Matrix.of_apply] at e
  linarith

open Velocity in
theorem conditional_covariance (D : Disks) :
    ∀ᵐ x ∂(circularLaw D : Measure Lists), ∀ i,
      let G := Matrix.of (x i).2.2
      let V := draw (Velocity.circular (root G))
      ∀ j k, (∫ g, V g j * conj (V g k) ∂std (Fin (x i).1 × Bool)) = G j k ∧
        (∫ g, V g j * V g k ∂std (Fin (x i).1 × Bool)) = 0 := by
  filter_upwards [semidefinite D] with x hx i
  intro G V j k
  dsimp only [V]
  rw [Velocity.covariance,Velocity.circular_cov,Velocity.root_cov (hx i).nonneg,Velocity.relation,Velocity.circular_rel]
  exact ⟨rfl,rfl⟩

end SparseEdge.Bulk.EdgeMarks
