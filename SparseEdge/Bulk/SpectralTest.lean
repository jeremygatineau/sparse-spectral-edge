module

public import SparseEdge.Bulk.Roots

@[expose] public section


/-! # Measurable tests of a parameter and a finite spectrum

Test measurability on labelled arrays of each size. The multiset argument
ensures symmetry and retains repeated eigenvalues. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace SparseEdge.Bulk

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

def SpectralTest (F : α → Multiset ℂ → ℝ≥0∞) : Prop :=
  ∀ m : ℕ, Measurable (fun p : α × (Fin m → ℂ) =>
    F p.1 ((univ : Finset (Fin m)).val.map p.2))

namespace SpectralTest
variable {F : α → Multiset ℂ → ℝ≥0∞}

theorem comp (hF : SpectralTest F) {g : β → α} (hg : Measurable g) :
    SpectralTest (fun b Z => F (g b) Z) :=
  fun m => (hF m).comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem sum {w : α → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    SpectralTest (fun a Z => (Z.map (w a)).sum) := by
  intro m
  simp only [Multiset.map_map, Finset.sum_map_val]
  exact Finset.measurable_sum _ fun i _ =>
    hw.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem cons (hF : SpectralTest F) :
    SpectralTest (fun p : α × ℂ => fun Z => F p.1 (p.2 ::ₘ Z)) := by
  intro m
  let v (p : (α × ℂ) × (Fin m → ℂ)) : Fin (m+1) → ℂ := Fin.cons p.1.2 p.2
  have hv : Measurable v := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact measurable_fst.snd
    | succ i => simpa only [v, Fin.cons_succ] using
        (show Measurable (fun p : (α × ℂ) × (Fin m → ℂ) => p.2 i) from
          (measurable_pi_apply i).comp measurable_snd)
  have eq (p : (α × ℂ) × (Fin m → ℂ)) :
      univ.val.map (v p) = p.1.2 ::ₘ univ.val.map p.2 := by
    rw [Fin.univ_succ, cons_val, map_val, Multiset.map_cons, Multiset.map_map]
    congr 1
  simp_rw [← eq]
  exact (hF (m+1)).comp (measurable_fst.fst.prodMk hv)

/-- Erase one occurrence if present. With repeated points, every matching
index gives the same multiset, so the measurable cases may overlap. -/
theorem erase (hF : SpectralTest F) :
    SpectralTest (fun p : α × ℂ => fun Z => F p.1 (Z.erase p.2)) := by
  intro m
  cases m with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero,
      Multiset.erase_zero] using (hF.comp (measurable_fst (β := ℂ))) 0
  | succ m =>
    let P := (α × ℂ) × (Fin (m+1) → ℂ)
    let Z (p : P) := univ.val.map p.2
    let E (i : Fin (m+1)) := {p : P | p.2 i = p.1.2}
    let V (i : Fin (m+1)) (p : P) := p.2 ∘ i.succAboveEmb
    have hE (i) : MeasurableSet (E i) :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_fst.snd
    have hV (i) : Measurable (V i) := measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (i.succAboveEmb j)).comp measurable_snd
    have hit (p : P) (i) (hi : p ∈ E i) : (Z p).erase p.1.2 = univ.val.map (V i p) := by
      change p.2 i = p.1.2 at hi
      unfold Z
      rw [Fin.univ_succAbove m i, cons_val, map_val, Multiset.map_cons, hi,
        Multiset.erase_cons_head, Multiset.map_map]
    have miss (p : P) (h : p ∉ ⋃ i, E i) : (Z p).erase p.1.2 = Z p := by
      apply Multiset.erase_of_notMem
      rintro hp
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hp
      exact h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    intro s hs
    change MeasurableSet {p : P | F p.1.1 ((Z p).erase p.1.2) ∈ s}
    have eq : {p : P | F p.1.1 ((Z p).erase p.1.2) ∈ s} =
        ((⋃ i, E i)ᶜ ∩ {p : P | F p.1.1 (Z p) ∈ s}) ∪
        ⋃ i, E i ∩ {p : P | F p.1.1 (univ.val.map (V i p)) ∈ s} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion]
      constructor
      · intro hp
        by_cases h : p ∈ ⋃ i, E i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
          exact .inr ⟨i, hi, hit p i hi ▸ hp⟩
        · exact .inl ⟨fun he => h (Set.mem_iUnion.mpr he), miss p h ▸ hp⟩
      · rintro (⟨h, hp⟩ | ⟨i, hi, hp⟩)
        · rwa [miss p (fun he => h (Set.mem_iUnion.mp he))]
        · rwa [hit p i hi]
    rw [eq]
    exact ((MeasurableSet.iUnion hE).compl.inter
      (((hF (m+1)).comp (measurable_fst.fst.prodMk measurable_snd)) hs)).union
      (MeasurableSet.iUnion fun i => (hE i).inter
        (((hF m).comp (measurable_fst.fst.prodMk (hV i))) hs))

/-- Sum a test over possible marks, passing the remaining points to the test. -/
theorem sum_erase {G : (α × ℂ) → Multiset ℂ → ℝ≥0∞} (hG : SpectralTest G) :
    SpectralTest (fun a Z => (Z.map fun z => G (a, z) (Z.erase z)).sum) := by
  intro m
  simp only [Multiset.map_map, Finset.sum_map_val]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Measurable (fun p : α × (Fin m → ℂ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (hG.erase m).comp (((measurable_fst.prodMk hi).prodMk hi).prodMk measurable_snd)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_roots (hF : SpectralTest F) :
    Measurable (fun p : α × Matrix ι ι ℂ => F p.1 (Assembly.eigenvalues p.2)) := by
  simp_rw [← rootArray_map]
  exact (hF _).comp (measurable_fst.prodMk
    ((measurable_pi_iff.mpr measurable_rootArray).comp measurable_snd))

theorem measurable_mark {F : ℂ → Multiset ℂ → ℝ≥0∞} (hF : SpectralTest F) :
    Measurable (fun p : Matrix ι ι ℂ × ℂ =>
      F p.2 ((Assembly.eigenvalues p.1).erase p.2)) :=
  (hF.erase.measurable_roots (ι := ι)).comp
    ((measurable_snd.prodMk measurable_snd).prodMk measurable_fst)

end SpectralTest
end SparseEdge.Bulk
