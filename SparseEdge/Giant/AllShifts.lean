module

public import SparseEdge.Giant.Outside

@[expose] public section


/-! # All singular values of the giant component, for all shifts at once

Let H be the giant component and L = C log⁴n. With high probability, simultaneously for all d^(-1/4) ≤ |z| ≤ 2 and all a ≥ 0, the
number of singular values of M = A/√d-z which are at most a lies between those numbers for M[H,H] at a and at La, the
second one if La ≤ 1 (`giant_all`). So the k-th smallest singular values s of M and σ of M[H,H] satisfy

    min(1,σ)/L ≤ s ≤ σ,

with σ = ∞ if k > |H| (`giant_ordered`). The proof removes first O and then, from the adjoint, the rest of I. -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d p s a : ℝ} {z : ℂ} {A : Sample n} {H O I : Finset (Fin n)} {k : ℕ}

namespace Outside
variable (o : Outside d s A H O I) (hd : 0 < d) (hz : Annulus d z)
include o

lemma row_zero : ∀ i ∈ univ \ Oᶜ, ∀ j ∈ Oᶜ, shifted d z A i j = 0 := fun i hi j hj => by
  have hi : i ∈ O := by simpa using hi
  exact shifted_closed o.closed i hi j (mem_compl.1 hj)

lemma col_zero : ∀ i ∈ Oᶜ \ H, ∀ j ∈ H, (shifted d z A)ᴴ i j = 0 := fun i hi j hj => by
  rw [o.heart, Finset.mem_sdiff] at hj
  have hi : i ∈ I := by
    by_contra c; rw [o.heart, Finset.mem_sdiff, Finset.mem_sdiff] at hi; exact hi.2 ⟨hi.1, c⟩
  rw [← shifted_adj]; exact shifted_closed o.closed' i hi j hj.2

/-- **From the block to the matrix.** -/
theorem up (ha : 0 ≤ a) (h : SmallOn H (shifted d z A) a k) : Small (lift (shifted d z A)) a k := by
  have sub : H ⊆ Oᶜ := by rw [o.heart]; exact sdiff_subset
  have h1 := (smallOn_adj ha).1 (((smallOn_adj ha).2 h).extend sub o.col_zero)
  exact smallOn_univ.1 (h1.extend (subset_univ _) o.row_zero)

include hd hz
/-- **From the matrix to the block.** -/
theorem down (ha : 0 ≤ a) (small : (2*(1+s*s))^2*a ≤ 1) (h : Small (lift (shifted d z A)) a k) :
    SmallOn H (shifted d z A) ((2*(1+s*s))^2*a) k := by
  have s1 := o.one_le
  have s0 : 0 ≤ s := by linarith
  have rO : univ \ Oᶜ = O := by ext i; simp
  obtain ⟨D, hD⟩ : ∃ D, D = 2*(1+s*s) := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD]; nlinarith
  have sD : 2*s ≤ D := by rw [hD]; nlinarith
  rw [← hD] at small ⊢
  have sm : 2*s*(D*a) ≤ 1 := by
    calc _ ≤ D*(D*a) := by gcongr
      _ = D^2*a := by ring
      _ ≤ 1 := small
  have sub : H ⊆ Oᶜ := by rw [o.heart]; exact sdiff_subset
  have h1 := (smallOn_univ.2 h).restrict (σ := s) (β := s) (subset_univ Oᶜ) o.row_zero ha s0
    (by rw [rO]; exact fun u hu => o.bound.apriori hd s0 hz u hu) s0 (o.norm z hz.2)
    (le_trans (by have : a ≤ D*a := le_mul_of_one_le_left ha D1
                  gcongr) sm)
  rw [← hD] at h1
  have rI : Oᶜ \ H ⊆ I := fun i hi => by
    by_contra c; rw [o.heart, Finset.mem_sdiff, Finset.mem_sdiff] at hi; exact hi.2 ⟨hi.1, c⟩
  have Da : 0 ≤ D*a := by positivity
  have h2 := ((smallOn_adj Da).2 h1).restrict (σ := s) (β := s) sub o.col_zero Da s0
    (by rw [← shifted_adj]; exact fun u hu => (o.bound'.mono (by have := rad_pos hd; positivity) rI).apriori hd s0 hz.conj u hu) s0
    (by rw [← shifted_adj]; exact o.norm' _ hz.conj.2) sm
  rw [← hD, ← mul_assoc, ← sq] at h2
  exact (smallOn_adj (by positivity)).1 h2

end Outside

/-- **All singular values, for all shifts at once.** -/
theorem giant_all (hd : 1 < d) (h : Root d p) : ∃ C, 0 < C ∧ ∀ᶠ x in sparse d, ∀ z, Annulus d z → ∀ a : ℝ, 0 ≤ a →
    count (shifted d z (part x.2 (giant x.2))) a ≤ count (shifted d z x.2) a ∧
    (C*log x.1^4*a ≤ 1 → count (shifted d z x.2) a ≤ count (shifted d z (part x.2 (giant x.2))) (C*log x.1^4*a)) := by
  obtain ⟨C, C0, hC⟩ := outside_likely hd h
  refine ⟨16*C^4, by positivity, ?_⟩
  filter_upwards [hC] with ⟨n, A⟩ ⟨O, I, w, w', _, _, o⟩ z hz a ha
  dsimp only at *
  refine ⟨(small_iff _ ha).1 (o.up ha ((smallOn_part ha).2 le_rfl)), fun sm => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = C*log n := ⟨_, rfl⟩
  rw [← hs] at o
  have s1 := o.one_le
  have le : (2*(1+s*s))^2 ≤ 16*C^4*log n^4 := by
    calc _ ≤ (2*(s*s+s*s))^2 := by gcongr; nlinarith
      _ = _ := by rw [hs]; ring
  have le' := mul_le_mul_of_nonneg_right le ha
  exact ((smallOn_part (by positivity)).1 (o.down (by linarith) hz ha (le'.trans sm) ((small_iff _ ha).2 le_rfl))).trans
    (count_mono _ le')

/-! ### The ordered singular values -/

/-- The singular values in increasing order. -/
def increasing (Q : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ := singularValues Q ∘ Tuple.sort (singularValues Q)

lemma increasing_le (Q : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : increasing Q k ≤ a ↔ k < count Q a := by
  have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := a) (Tuple.monotone_sort (singularValues Q))
  have e : count Q a = #{i | (singularValues Q ∘ Tuple.sort (singularValues Q)) i ≤ a} :=
    (card_equiv (Tuple.sort (singularValues Q)) (by simp)).symm
  rw [e]; exact h.symm

lemma increasing_nonneg (Q : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : 0 ≤ increasing Q k := Real.sqrt_nonneg _

/-- The k-th smallest singular values s of Q and σ of R satisfy min(1,σ)/L ≤ s ≤ σ, where σ = ∞ if k exceeds the size
of R. -/
def Comparable {m : ℕ} (L : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) : Prop := ∀ k : Fin n,
  (∀ hk : k < m, increasing Q k ≤ increasing R ⟨k, hk⟩ ∧ min 1 (increasing R ⟨k, hk⟩) ≤ L*increasing Q k) ∧
    (m ≤ k → 1 ≤ L*increasing Q k)

/-- The same statement in terms of the counts. -/
lemma comparable_of {m : ℕ} {L : ℝ} {Q : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ a, 0 ≤ a → count R a ≤ count Q a ∧ (L*a ≤ 1 → count Q a ≤ count R (L*a))) : Comparable L Q R := by
  intro k
  have down := (h _ (increasing_nonneg Q k)).2
  have big := (increasing_le Q k).1 le_rfl
  refine ⟨fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [increasing_le]
    exact lt_of_lt_of_le ((increasing_le R ⟨k, hk⟩).1 le_rfl) (h _ (increasing_nonneg _ _)).1
  · by_cases c : L*increasing Q k ≤ 1
    · exact (min_le_right _ _).trans ((increasing_le _ ⟨k, hk⟩).2 (big.trans_le (down c)))
    · exact (min_le_left _ _).trans (not_le.1 c).le
  · by_contra c
    have := big.trans_le (down (not_le.1 c).le)
    exact absurd (this.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))) (not_lt.2 hk)

/-- **The ordered singular values, for all shifts at once.** -/
theorem giant_ordered (hd : 1 < d) (h : Root d p) : ∃ C, 0 < C ∧ ∀ᶠ x in sparse d, ∀ z, Annulus d z →
    Comparable (C*log x.1^4) (shifted d z x.2) (shifted d z (part x.2 (giant x.2))) := by
  obtain ⟨C, C0, hC⟩ := giant_all hd h
  exact ⟨C, C0, hC.mono fun x hx z hz => comparable_of (hx z hz)⟩

/-- All sufficiently small ordered values occur in the block, with a common error bound. -/
def SharpOrder {m : ℕ} (g η b : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :=
  ∀ k : Fin n, increasing Q k ≤ b → ∃ hk : k.val < m,
    |increasing R ⟨k.val, hk⟩ - g*increasing Q k| ≤ η*increasing Q k

lemma sharpOrder_of {m : ℕ} {g e b : ℝ} {Q : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin m) (Fin m) ℂ} (eg : e < g)
    (c : ∀ a, 0 ≤ a → a ≤ b → count R ((g-e)*a) ≤ count Q a ∧ count Q a ≤ count R ((g+e)*a)) : SharpOrder g e b Q R := by
  intro k small
  have big := ((increasing_le Q k).1 le_rfl).trans_le (c _ (increasing_nonneg Q k) small).2
  have hk : k.val < m := big.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin m))
  let j : Fin m := ⟨k.val, hk⟩
  have upper := (increasing_le R j).2 big
  have lower : (g-e)*increasing Q k ≤ increasing R j := by
    have ge := sub_pos.2 eg
    rw [mul_comm, ← le_div_iff₀ ge]
    by_contra! bad
    have step := (c _ (div_nonneg (increasing_nonneg R j) ge.le) (bad.le.trans small)).1
    rw [mul_div_cancel₀ _ ge.ne'] at step
    exact bad.not_ge ((increasing_le Q k).2 (((increasing_le R j).1 le_rfl).trans_le step))
  refine ⟨hk, abs_le.2 ?_⟩
  change -(e*increasing Q k) ≤ increasing R j - g*increasing Q k ∧ increasing R j - g*increasing Q k ≤ e*increasing Q k
  constructor <;> linarith

end SparseEdge.Giant
