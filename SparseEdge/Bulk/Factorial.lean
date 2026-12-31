module

public import SparseEdge.Bulk.Ordered
public import SparseEdge.Bulk.Bonferroni

@[expose] public section


/-! # Ordering the occurrences in a factorial moment -/

noncomputable section
open Finset
open scoped ENNReal
namespace SparseEdge.Bulk

/-- Marking one of the selected occurrences counts each selection of size
`k + 1` exactly `k + 1` times, even at coincident locations. -/
private lemma mark_powersetCard (k : ℕ) (G : Multiset ℂ → ℝ≥0∞) (Z : Multiset ℂ) :
    markedSum (fun z V => ((V.powersetCard k).map (fun S => G (z ::ₘ S))).sum) Z =
      ((k + 1 : ℕ) : ℝ≥0∞) * ((Z.powersetCard (k + 1)).map G).sum := by
  induction Z using Multiset.induction_on generalizing k G with
  | empty => simp [markedSum, Multiset.powersetCard_zero_right]
  | cons a Z ih =>
    cases k with
    | zero => simp [markedSum, Multiset.powersetCard_one, add_comm]
    | succ k =>
      unfold markedSum at *
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      have step := Multiset.map_congr (s := Z) (t := Z) (f := fun z =>
        ((((a ::ₘ Z).erase z).powersetCard (k+1)).map (fun S => G (z ::ₘ S))).sum)
        (g := fun z =>
          (((Z.erase z).powersetCard (k+1)).map (fun S => G (z ::ₘ S))).sum +
          (((Z.erase z).powersetCard k).map (fun S => G (a ::ₘ z ::ₘ S))).sum)
        rfl (by
          intro z hz
          rw [Multiset.erase_cons_tail_of_mem hz, Multiset.powersetCard_cons,
            Multiset.map_add, Multiset.sum_add, Multiset.map_map]
          simp only [Function.comp_def, Multiset.cons_swap z a])
      rw [step, Multiset.sum_map_add, ih (k+1) G, ih k (fun S => G (a ::ₘ S)),
        Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring

/-- A symmetric tuple test can depend on the entire selected multiset.
Unselected occurrences retain their separate product weight. -/
theorem orderedSum_eq_powersetCard (k : ℕ) (g : (Fin k → ℂ) → ℝ≥0∞)
    (G : Multiset ℂ → ℝ≥0∞) (hg : ∀ z, g z = G (univ.val.map z))
    (h : ℂ → ℝ≥0∞) (Z : Multiset ℂ) :
    orderedSum k g h Z = (k.factorial : ℝ≥0∞) *
      ((Z.powersetCard k).map (fun S => G S * ((Z - S).map h).prod)).sum := by
  induction k generalizing Z G with
  | zero => simp [orderedSum, hg]
  | succ k ih =>
    have head (a : ℂ) (w : Fin k → ℂ) :
        g (Fin.cons a w) = G (a ::ₘ univ.val.map w) := by
      rw [hg, Fin.univ_succ, cons_val, map_val, Multiset.map_cons, Multiset.map_map]
      simp
    rw [orderedSum, Nat.factorial_succ, Nat.cast_mul, mul_comm (_ : ℝ≥0∞) (k.factorial : ℝ≥0∞),
      mul_assoc, ← mark_powersetCard, markedSum, markedSum, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    rw [ih _ (fun S => G (a ::ₘ S)) (head a)]
    simp only [Multiset.sub_cons]

theorem orderedSum_of_card_eq (k : ℕ) (g : (Fin k → ℂ) → ℝ≥0∞)
    (G : Multiset ℂ → ℝ≥0∞) (hg : ∀ z, g z = G (univ.val.map z))
    (Z : Multiset ℂ) (hZ : Z.card = k) :
    orderedSum k g (fun _ => 1) Z = (k.factorial : ℝ≥0∞) * G Z := by
  rw [orderedSum_eq_powersetCard k g G hg, show Z.powersetCard k = {Z} by
    rw [← hZ, Multiset.powersetCard_self]]
  simp

theorem orderedSum_prod_eq_esymm (k : ℕ) (g : ℂ → ℝ≥0∞) (Z : Multiset ℂ) :
    orderedSum k (fun z => ∏ i, g (z i)) (fun _ => 1) Z =
      (k.factorial : ℝ≥0∞) * (Z.map g).esymm k := by
  rw [orderedSum_eq_powersetCard _ _ (fun S => (S.map g).prod) (by
    intro z
    simp only [Multiset.map_map, prod_map_val, Function.comp_def])]
  simp [Multiset.esymm, Multiset.powersetCard_map]

private lemma signed_fterm_esymm {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (k : ℕ) (Z : Multiset ℂ) :
    0 ≤ (-1 : ℝ)^k * fterm f k Z ∧
    ENNReal.ofReal ((-1 : ℝ)^k * fterm f k Z) =
      (Z.map (fun z => ENNReal.ofReal (-(factor f z)))).esymm k := by
  induction Z using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [fterm, Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons z Z ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hn : 0 ≤ -(factor f z) :=
        neg_nonneg.mpr (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z))))
      have he : (-1 : ℝ)^(k+1) * fterm f (k+1) (z ::ₘ Z) =
          (-1 : ℝ)^(k+1) * fterm f (k+1) Z + -(factor f z) * ((-1 : ℝ)^k * fterm f k Z) := by
        rw [fterm_cons, pow_succ]
        ring
      rw [he]
      have hp := mul_nonneg hn (ih k).1
      refine ⟨add_nonneg (ih (k+1)).1 hp, ?_⟩
      rw [ENNReal.ofReal_add (ih (k+1)).1 hp, ENNReal.ofReal_mul hn, (ih k).2, (ih (k+1)).2]
      simp only [Multiset.map_cons, Multiset.esymm, Multiset.powersetCard_cons,
        Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
        Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem signed_fterm_nonneg {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (k : ℕ) (Z : Multiset ℂ) :
    0 ≤ (-1 : ℝ)^k * fterm f k Z :=
  (signed_fterm_esymm hf k Z).1

/-- The magnitude of the signed Laplace term is an ordered factorial sum
divided by the number of orderings. -/
theorem ofReal_signed_fterm {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (k : ℕ) (Z : Multiset ℂ) :
    ENNReal.ofReal ((-1 : ℝ)^k * fterm f k Z) =
      orderedSum k (fun z => ∏ i, ENNReal.ofReal (-(factor f (z i)))) (fun _ => 1) Z /
        (k.factorial : ℝ≥0∞) := by
  rw [(signed_fterm_esymm hf k Z).2,
    orderedSum_prod_eq_esymm k (fun z => ENNReal.ofReal (-(factor f z))),
    div_eq_mul_inv, mul_comm (k.factorial : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]

end SparseEdge.Bulk
