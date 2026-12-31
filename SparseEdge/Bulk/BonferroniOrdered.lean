module

public import SparseEdge.Bulk.Bonferroni
public import Mathlib.Data.Fintype.Perm

@[expose] public section


/-! # Ordered factorial sums over labelled observations -/

noncomputable section
open Finset
namespace SparseEdge.Bulk

private theorem sum_orderings {k n : ℕ} (t : Finset (Fin n)) (ht : t.card = k)
    (g : Fin n → ℝ) :
    (∑ e : Fin k ↪ Fin n with univ.map e = t, ∏ i, g (e i)) =
      (k.factorial : ℝ) * ∏ i ∈ t, g i := by
  let emb (p : Fin k ≃ t) := p.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  have him (p : Fin k ≃ t) : univ.map (emb p) = t := by
    ext x
    rw [mem_map]
    exact ⟨fun ⟨i, _, hi⟩ => hi ▸ (p i).property,
      fun hx => ⟨p.symm ⟨x, hx⟩, mem_univ _, by simp [emb]⟩⟩
  symm
  calc
    _ = ∑ _p : Fin k ≃ t, ∏ i ∈ t, g i := by
      rw [sum_const, card_univ, Fintype.card_equiv (equivFinOfCardEq ht).symm,
        Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      refine sum_bij (fun p _ => emb p) (fun p _ => mem_filter.mpr ⟨mem_univ _, him p⟩)
        ?_ ?_ ?_
      · intro p _ q _ hpq
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact DFunLike.congr_fun hpq i
      · intro e he
        have h := (mem_filter.mp he).2
        let u : Fin k → t := fun i => ⟨e i, h ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
        have hu : Function.Bijective u := by
          apply (Fintype.bijective_iff_injective_and_card u).mpr
          exact ⟨fun i j hij => e.injective (congrArg Subtype.val hij), by simp [ht]⟩
        exact ⟨Equiv.ofBijective u hu, mem_univ _, rfl⟩
      · intro p _
        exact (congrArg (fun s => ∏ i ∈ s, g i) (him p)).symm.trans (prod_map _ _ _)

/-- Order the selected occurrences before evaluation. The labels distinguish
repeated points, and each selection has exactly k! orderings. -/
theorem fterm_eq_ordered (f : ℂ → ℝ) (k : ℕ) {n : ℕ} (z : Fin n → ℂ) :
    fterm f k ((univ : Finset (Fin n)).val.map z) =
      (∑ e : Fin k ↪ Fin n, ∏ i, factor f (z (e i))) / (k.factorial : ℝ) := by
  have h (e : Fin k ↪ Fin n) (_ : e ∈ univ) :
      univ.map e ∈ (univ : Finset (Fin n)).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp⟩
  rw [fterm, Multiset.map_map, esymm_map_val, eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0),
    mul_comm, mul_sum, ← sum_fiberwise_of_maps_to (g := fun e => univ.map e) h]
  exact sum_congr rfl fun t ht =>
    (sum_orderings t (mem_powersetCard.mp ht).2 (factor f ∘ z)).symm

end SparseEdge.Bulk
