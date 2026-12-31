module

public import SparseEdge.Bulk.EdgeLists
public import SparseEdge.Limit.MarkMeasGinibre

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Bulk.EdgeLists
open MicroLaw Eigen Limit Limit.WindowPencil EdgeCanonical EdgePositive

open Assembly
open scoped Real
variable {m : ℕ}

def offset (m : ℕ) (z : ℂ) := z - (√m : ℂ)

def diag (z : Fin m → ℂ) (g : Index m → ℝ) (i : Fin m) :=
  (overlap ((((√m)⁻¹ : ℝ) : ℂ) • complexNoise.mat (-g)) 1
    (z i / (√m : ℂ)) (z i / (√m : ℂ))).re

lemma diag_eq (hm : 0 < m) (z : Fin m → ℂ) (g : Index m → ℝ) (i : Fin m) :
    ((window m g).mark (offset m (z i)) (offset m (z i))).re = diag z g i / √m := by
  have hs : (√m : ℂ) ≠ 0 := by exact_mod_cast (show (√m : ℝ) ≠ 0 by positivity)
  unfold window offset diag
  rw [edge_mark hm,Complex.div_ofReal_re,
    show (1 : ℂ) + (z i - √m)/√m = z i / √m by field_simp; ring]

lemma measurable_diag (hm : 0 < m) (z : Fin m → ℂ) : Measurable (diag z) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun g : Index m → ℝ =>
      ((window m g).mark (offset m (z i)) (offset m (z i))).re) :=
    Complex.continuous_re.measurable.comp (measurable_mark (matrix_measurable m)
      (measurable_const (a := edgeSlope m)) measurable_const measurable_const)
  simp_rw [diag_eq hm] at h
  simpa only [div_mul_cancel₀ _ (show (√m : ℝ) ≠ 0 by positivity)] using h.mul_const (√m : ℝ)

lemma roots_eq (hm : 0 < m) (z : Fin m → ℂ) (g : Index m → ℝ)
    (e : eigenvalues (complexNoise.mat (-g)) = ensemblePoints m z) :
    (window m g).roots = Finset.univ.val.map (offset m ∘ z) := by
  have hs : (√m : ℂ) ≠ 0 := by exact_mod_cast (show (√m : ℝ) ≠ 0 by positivity)
  have a := eigenvalues_affine (inv_ne_zero hs) 0 (complexNoise.mat (-g))
  rw [zero_smul,add_zero,e] at a
  have b : (window m g).roots = ginibrePoints complexNoise (-g) := by
    classical
    apply Multiset.ext.mpr
    intro x
    have count (Y : Multiset ℂ) : statistic (fun w => if x = w then 1 else 0) Y = Y.count x := by
      induction Y using Multiset.induction with
      | empty => simp [statistic]
      | cons y Y ih =>
        rw [Multiset.count_cons]
        simp only [statistic,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
        split <;> simp_all only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_comm]
    apply Nat.cast_injective (R := ℝ)
    rw [← count,← count]
    exact edge_zeros hm g _
  rw [b,ginibrePoints,Complex.ofReal_inv,a,ensemblePoints,Multiset.map_map,Multiset.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,offset]
  field_simp
  ring

lemma event_eq (hm : 0 < m) (z : Fin m → ℂ) (g : Index m → ℝ)
    (e : eigenvalues (complexNoise.mat (-g)) = ensemblePoints m z) (R δ : ℝ) :
    read R (window m g) ∈ below δ ↔ diag z g ∈ small z (√m : ℂ) R δ := by
  let A := window m g
  let u := diskList R A (diskSize R A)
  have h (x : ℂ) : (∃ j, u j = x) ↔ (∃ i, offset m (z i) = x) ∧ ‖x‖ ≤ R := by
    have h := diskList_eq R A
    change A.roots.filter (fun w => ‖w‖ ≤ R) = Finset.univ.val.map u at h
    rw [show A.roots = _ from roots_eq hm z g e] at h
    simpa only [Multiset.mem_filter,Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and,
      Function.comp_apply] using (congrArg (fun Y => x ∈ Y) h.symm).to_iff
  have hs : 0 < (√m : ℝ) := by positivity
  change (∃ j, (A.mark (u j) (u j)).re < δ) ↔ _
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨⟨i,hi⟩,hu⟩ := (h _).mp ⟨j,rfl⟩
    rw [← hi] at hu hj
    exact ⟨i,hu,(div_lt_iff₀ hs).mp ((diag_eq hm z g i).symm.trans_lt hj)⟩
  rintro ⟨i,hi,d⟩
  obtain ⟨j,hj⟩ := (h _).mpr ⟨⟨i,rfl⟩,hi⟩
  exact ⟨j,by rw [hj]; exact (diag_eq hm z g i).trans_lt ((div_lt_iff₀ hs).mpr d)⟩

/-- Bourgade–Dubach, arXiv 1801.01219v2, Theorem 2.2 in disintegrated form.
Conditional on the labelled unscaled eigenvalues of the negative noise matrix,
the diagonal overlap at each label has the product law. No conditioning on a
disk, choice of ordering in a disk or asymptotic estimate enters.
`Overlap.disintegration` proves it for every m > 0. -/
def Disintegration (m : ℕ) : Prop :=
  ∃ K : (Fin m → ℂ) → ProbabilityMeasure (Index m → ℝ),
    Measurable (fun z => (K z : Measure (Index m → ℝ))) ∧
    law m = (ensemble m).bind (fun z => (K z : Measure (Index m → ℝ))) ∧
    (∀ᵐ z ∂ensemble m, ∀ᵐ g ∂(K z : Measure (Index m → ℝ)),
      eigenvalues (complexNoise.mat (-g)) = ensemblePoints m z) ∧
    (∀ᵐ z ∂ensemble m, ∀ i,
      (K z : Measure (Index m → ℝ)).map (fun g => diag z g i) =
        (gaussVec (Fin m)).map (EdgePositive.product z i))

theorem finiteLaw (hm : 0 < m) (bd : Disintegration m) (R : ℝ) :
    FiniteLaw m R (diskLaw R m) := by
  obtain ⟨K,mk,mixture,support,marg⟩ := bd
  refine ⟨fun z => (K z).map (diag z),?_,?_⟩
  · filter_upwards [marg] with z hz i
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_pi_apply i) (measurable_diag hm z)]
    exact hz i
  intro δ _
  let E := (fun g => read R (window m g)) ⁻¹' below δ
  have ms := (below_open δ).measurableSet
  have me : MeasurableSet E := measurable_read R m ms
  have h : Measurable (fun z => (K z : Measure (Index m → ℝ)) E) :=
    (Measure.measurable_coe me).comp mk
  change ((law m).map (fun g => read R (window m g))).real (below δ) = _
  rw [measureReal_def,Measure.map_apply (measurable_read R m) ms]
  change (law m E).toReal = _
  rw [mixture,Measure.bind_apply me mk.aemeasurable,
    ← integral_toReal h.aemeasurable (.of_forall fun z => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [support] with z hz
  have sm : MeasurableSet (small z (√m : ℂ) R δ) := by
    unfold small
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro i
    by_cases hi : ‖z i - (√m : ℂ)‖ ≤ R
    · simp only [hi,true_and]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    simp [hi]
  simp only [measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_diag hm z) sm]
  exact congrArg ENNReal.toReal (measure_congr (hz.mono fun g hg => event_eq hm z g hg R δ))

end SparseEdge.Bulk.EdgeLists
