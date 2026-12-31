module

public import SparseEdge.Bulk.OrderedFront
public import SparseEdge.Bulk.SchurAverage
public import SparseEdge.Bulk.Vandermonde

@[expose] public section


/-! # Partial Schur integration for an arbitrary complex Gaussian source

At each step keep the product of the remaining spectral weights. The
new factor is the squared distance from the eigenvalue just extracted.
This gives the Vandermonde on the marked tuple and leaves a single
common Gaussian matrix for all the residual characteristic polynomials. -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Real
namespace SparseEdge.Bulk

variable {n k : ℕ}

lemma measurable_cons_tuple :
    Measurable (fun p : ℂ × (Fin k → ℂ) => (Fin.cons p.1 p.2 : Fin (k+1) → ℂ)) := by
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Function.comp_def]
    using (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0).symm.measurable

lemma lintegral_cons_tuple {F : (Fin (k+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ u : ℂ, ∫⁻ w : Fin k → ℂ, F (Fin.cons u w) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0).symm
  rw [← mp.lintegral_comp hF]
  change (∫⁻ p : ℂ × (Fin k → ℂ),
    F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0).symm p)
    ∂(volume.prod volume)) = _
  refine (lintegral_prod (μ := volume) (ν := volume) (fun p => F ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k+1) => ℂ) 0).symm p)) (hF.comp mp.measurable).aemeasurable).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma orderedMean_empty (M : Square n) (g : (Fin 0 → ℂ) → ℝ≥0∞)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    orderedMean M 0 g h = g Fin.elim0 * residualMean Fin.elim0 h M := by
  simp only [orderedMean, orderedSum, residualMean, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  apply lintegral_const_mul
  simp only [← rootArray_map, Multiset.map_map, Finset.prod_map_val]
  have ha : Measurable (fun G : Fin n → Fin n → ℂ => M + Matrix.of G) :=
    measurable_const.add (Matrix.measurable_of _ _ ℂ)
  exact Finset.measurable_prod _ fun i _ => hh.comp ((measurable_rootArray i).comp ha)

private lemma weighted_swap {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {L : α → ℝ≥0∞} {g : β → ℝ≥0∞} {K : α → β → ℝ≥0∞}
    (hL : Measurable L) (hg : Measurable g) (hK : Measurable (Function.uncurry K)) :
    (∫⁻ x, L x * (∫⁻ w, g w * K x w ∂ν) ∂μ) =
      ∫⁻ w, g w * (∫⁻ x, L x * K x w ∂μ) ∂ν := by
  have eq (x : α) : L x * (∫⁻ w, g w * K x w ∂ν) =
      ∫⁻ w, L x * (g w * K x w) ∂ν :=
    (lintegral_const_mul _ (hg.mul (hK.of_uncurry_left (x := x)))).symm
  simp_rw [eq]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w => ?_
    have hm : Measurable (fun x => L x * K x w) := hL.mul (hK.of_uncurry_right (y := w))
    rw [← lintegral_const_mul (g w) hm]
    exact lintegral_congr fun x => mul_left_comm _ _ _
  · exact ((hL.comp measurable_fst).mul ((hg.comp measurable_snd).mul hK)).aemeasurable

private lemma schur_swap (M : Square (n+(k+1))) (z : ℂ)
    {g : (Fin k → ℂ) → ℝ≥0∞} {h : ℂ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x, ENNReal.ofReal (lineWeight (frontMatrix M) z x) *
      (∫⁻ w, g w * schurAverage (compress (frontMatrix M) x) w h)
        ∂chartLaw (Fin (n+k))) =
    ∫⁻ w, g w * ∫⁻ x, ENNReal.ofReal (lineWeight (frontMatrix M) z x) *
      schurAverage (compress (frontMatrix M) x) w h ∂chartLaw (Fin (n+k)) := by
  have hm := (measurable_compress (ι := Fin (n+k))).comp
    (measurable_prodMk_left (x := frontMatrix M) (β := Fin (n+k) → ℂ))
  have hw := ((measurable_lineWeight (ι := Fin (n+k))).comp
    ((measurable_prodMk_left (x := frontMatrix M) (β := ℂ × (Fin (n+k) → ℂ))).comp
      (measurable_prodMk_left (x := z) (β := Fin (n+k) → ℂ)))).ennreal_ofReal
  refine weighted_swap (K := fun x w => schurAverage (compress (frontMatrix M) x) w h) hw hg ?_
  have hj := (measurable_schurAverage n k hh).comp
    ((hm.comp (measurable_fst (β := Fin k → ℂ))).prodMk measurable_snd)
  exact hj

/-- The ordered factorial integral, allowing any measurable nonnegative
weight on the selected points and a product weight on the residual roots. -/
theorem partial_schur (M : Square (n+k)) {g : (Fin k → ℂ) → ℝ≥0∞}
    {h : ℂ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    orderedMean M k g h = ∫⁻ z, jac n z * g z * schurAverage M z h := by
  induction k generalizing h with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (Fin.elim0 : Fin 0 → ℂ), lintegral_dirac, jac_zero, one_mul,
      schurAverage_zero, orderedMean_empty M g hh]
  | succ k ih =>
    have hs := (measurable_schurAverage n (k+1) hh).comp
      (measurable_prodMk_left (x := M) (β := Fin (k+1) → ℂ))
    have hm : Measurable (fun z => jac n z * g z * schurAverage M z h) :=
      ((measurable_jac n (k+1)).mul hg).mul hs
    rw [orderedMean_succ M hg hh, lintegral_cons_tuple hm]
    apply lintegral_congr
    intro z
    have hd : Measurable (distances z) :=
      ((measurable_const.sub measurable_id).norm.pow_const 2).ennreal_ofReal
    have hg' : Measurable (fun w : Fin k → ℂ => (∏ i, distances z (w i)) * g (Fin.cons z w)) :=
      (Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)).mul
        (hg.comp (measurable_cons_tuple.comp (measurable_const.prodMk measurable_id)))
    have hh₁ : Measurable (fun u => distances z u * h u) := hd.mul hh
    simp_rw [ih _ hg' hh₁]
    have hg'' : Measurable (fun w : Fin k → ℂ => jac n w * ((∏ i, distances z (w i)) * g (Fin.cons z w))) :=
      (measurable_jac n k).mul hg'
    erw [schur_swap M z hg'' hh₁,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro w
    rw [jac_cons, schurAverage_cons M z w hh]
    ac_rfl

end SparseEdge.Bulk
