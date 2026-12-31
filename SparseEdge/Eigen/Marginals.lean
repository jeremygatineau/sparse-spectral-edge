module

public import SparseEdge.Eigen.Transfer
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Arbitrary couplings of families of pencils

A family may be built from a different probability space for each
coordinate. The pullbacks can coincide and the directions may repeat.
-/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Eigen

private lemma pull_mean {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {X : E → F} (law : MeasurePreserving X μ ν)
    {g : F → ℝ} (mg : AEStronglyMeasurable g ν) :
    (∫ ω, g (X ω) ∂μ) = ∫ x, g x ∂ν := by
  rw [← law.map_eq] at mg ⊢
  exact (integral_map law.measurable.aemeasurable mg).symm

variable {ι : Type*} [Finite ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)}
  {S : ι → ℕ → Type*} [∀ i n, MeasurableSpace (S i n)] {μ : ∀ i n, Measure (S i n)}
  [∀ i n, IsProbabilityMeasure (μ i n)]
  {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
  {Q : ∀ i n, S i n → Matrix (N n) (N n) ℂ} {l : ℕ → ι → ℂ}
  {H W : ∀ i n, S i n → ℝ} {z : ι → ℂ} {t : ℕ → ℂ} {a : ℕ → ι → ℂ}

/-- Marginal input estimates suffice for every coupling. The dummy score is zero.
An arbitrary auxiliary vector can be attached later using `zeros_and_counts`. -/
theorem SplitInput.marginals
    (h : ∀ i, SplitInput (μ i) (fun n (_ : Unit) => Q i n) (fun n _ => l n i) (H i)
      (fun n _ => W i n) (fun _ => z i) t (fun n _ => a n i))
    (shift : Tendsto t atTop (𝓝 0))
    {X : ∀ n i, Ω n → S i n} (law : ∀ n i, MeasurePreserving (X n i) (P n) (μ i n)) :
    SplitInput P (fun n i ω => Q i n (X n i ω)) l (fun _ _ => 0)
      (fun n i ω => W i n (X n i ω)) z t a where
  converges i := (h i).converges ()
  measurable_pencil n i := ((h i).measurable_pencil n ()).comp (law n i).measurable
  measurable_score _ := measurable_const
  measurable_weight n i := ((h i).measurable_weight n ()).comp (law n i).measurable
  slope := eventually_all.2 fun i => (h i).slope.mono fun _ g => g ()
  direction i := (h i).direction ()
  shift := shift
  tight_score := fun ε hε => ⟨0, by simp [hε.le]⟩
  weight_nonneg n i ω := (h i).weight_nonneg n () _
  weight_le_one n i ω := (h i).weight_le_one n () _
  weight_one i δ hδ := ((h i).weight_one () δ hδ).congr fun n =>
    ((law n i).measureReal_preimage (measurableSet_le ((h i).measurable_weight n ()) measurable_const).nullMeasurableSet).symm
  tail i κ k1 ρ ε hε := by
    obtain ⟨k, hk⟩ := (h i).tail () κ k1 ρ ε hε
    refine ⟨k, hk.mono fun n hn w hw => ?_⟩
    have u := integrable_tail (P := μ i n) ((h i).measurable_pencil n ()) ((h i).measurable_weight n ())
      ((h i).weight_nonneg n ()) ((h i).weight_le_one n ()) (one_pos.trans_le k1) (l n i) w k
    exact (pull_mean (law n i) u.aestronglyMeasurable).trans_le (hn w hw)
  soft i ρ δ hδ η hη := by
    filter_upwards [(h i).soft () ρ δ hδ η hη] with ε he
    filter_upwards [he] with n hn
    let U := {x | δ < ∫ w in closedBall 0 ρ, pencilPot ε (Q i n x) (l n i) w}
    have le : P n (X n i ⁻¹' U) ≤ μ i n U :=
      (Measure.le_map_apply (law n i).measurable.aemeasurable U).trans_eq (by rw [(law n i).map_eq])
    exact (ENNReal.toReal_mono (measure_ne_top _ _) le).trans hn
  rigid i f tf ε hε := by
    filter_upwards [(h i).rigid () f tf ε hε, eventually_gt_atTop 0] with κ hk κ0
    filter_upwards [hk] with n hn
    have m := (measurable_splitError ((h i).measurable_pencil n ()) κ0 (l n i)
      (u := invShift (a n i) (t n)) (by unfold invShift; fun_prop) tf).norm
    exact (pull_mean (law n i) (((h i).measurable_weight n ()).mul
      (m.min (m.pow_const 2))).aestronglyMeasurable).trans_le hn

end SparseEdge.Eigen
