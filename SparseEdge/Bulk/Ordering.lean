module

public import SparseEdge.Bulk.Ordered

@[expose] public section


/-! # Recursion for ordered Schur tests

The auxiliary parameter records earlier marks. A product weight on the
whole spectrum splits between the selected tuple and the residual spectrum.
-/

noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal
namespace SparseEdge.Bulk

variable {α : Type} [MeasurableSpace α] {k n : ℕ}

private lemma measurable_prepend {z : α → ℂ} {w : α → Fin k → ℂ}
    (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun a => (Fin.cons (z a) (w a) : Fin (k+1) → ℂ)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact hz
  | succ i => simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply i).comp hw

/-- Joint measurability survives selection of any number of occurrences. -/
theorem spectral_orderedSum (k : ℕ) {G : α → (Fin k → ℂ) → ℝ≥0∞} {h : α → ℂ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (hh : Measurable (Function.uncurry h)) :
    SpectralTest (fun a Z => orderedSum k (G a) (h a) Z) := by
  induction k generalizing α with
  | zero =>
    intro m
    simp only [orderedSum, Multiset.map_map, Finset.prod_map_val]
    refine Measurable.mul (hG.comp (measurable_fst.prodMk (measurable_const (a := Fin.elim0)))) ?_
    exact Finset.measurable_prod _ fun i _ =>
      hh.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  | succ k ih =>
    refine SpectralTest.sum_erase (ih (G := fun p : α × ℂ => fun w => G p.1 (Fin.cons p.2 w))
      (h := fun p => h p.1) ?_ ?_)
    · exact hG.comp (measurable_fst.fst.prodMk (measurable_prepend measurable_fst.snd measurable_snd))
    · exact hh.comp (measurable_fst.fst.prodMk measurable_snd)

theorem spectral_head {g : (Fin (k+1) → ℂ) → ℝ≥0∞} {h : ℂ → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    SpectralTest (fun z V => orderedSum k (fun w => g (Fin.cons z w)) h V) :=
  spectral_orderedSum k (G := fun z w => g (Fin.cons z w)) (h := fun _ => h)
    (hg.comp (measurable_prepend measurable_fst measurable_snd)) (hh.comp measurable_snd)

/-- The extra scalar accumulates the weights of the marks already made. -/
private lemma orderedSum_weight_aux (k : ℕ) (g : (Fin k → ℂ) → ℝ≥0∞) (h f : ℂ → ℝ≥0∞)
    (Z : Multiset ℂ) (c : ℝ≥0∞) :
    c * (Z.map f).prod * orderedSum k g h Z =
      orderedSum k (fun z => c * (∏ i, f (z i)) * g z) (fun u => f u * h u) Z := by
  induction k generalizing Z c with
  | zero =>
    simp only [orderedSum, Finset.univ_eq_empty, prod_empty, mul_one, Multiset.prod_map_mul]
    ac_rfl
  | succ k ih =>
    rw [orderedSum, orderedSum, markedSum, markedSum, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
    have split : (Z.map f).prod = f z * ((Z.erase z).map f).prod := by
      rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hz]
    rw [split, ← mul_assoc, ih]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

lemma orderedSum_weight (k : ℕ) (g : (Fin k → ℂ) → ℝ≥0∞) (h f : ℂ → ℝ≥0∞) (Z : Multiset ℂ) :
    (Z.map f).prod * orderedSum k g h Z =
      orderedSum k (fun z => (∏ i, f (z i)) * g z) (fun u => f u * h u) Z := by
  simpa only [one_mul] using orderedSum_weight_aux k g h f Z 1

lemma distances_prod {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) (A : Matrix ι ι ℂ) :
    ((Assembly.eigenvalues A).map (distances z)).prod = ENNReal.ofReal (‖A.charpoly.eval z‖^2) := by
  rw [Assembly.eigenvalues, (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic
    A.charpoly_monic]
  induction A.charpoly.roots using Multiset.induction with
  | empty => simp
  | cons x Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rfl

lemma residualMean_cons (z : ℂ) (w : Fin k → ℂ) (h : ℂ → ℝ≥0∞) (M : Square n) :
    residualMean (Fin.cons z w) h M = residualMean w (fun u => distances z u * h u) M := by
  unfold residualMean
  refine lintegral_congr fun G => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Multiset.prod_map_mul,
    distances_prod]
  ac_rfl

end SparseEdge.Bulk
