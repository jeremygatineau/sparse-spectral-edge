module

public import SparseEdge.Gauss.Flow
public import SparseEdge.Gauss.Smooth

@[expose] public section


/-! # The Gaussian means as functions of the list

The mean depends only on the multiset of the weights (`mval_map`). As a function of the time and of this multiset it has
the two properties of `Gauss/Family` (`means_base`): the expansion in several added weights is `weight_series`, and the
time derivative is `mean_time`. So the results of `Gauss/Compare` and `Gauss/Smooth` apply to it. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Added

variable {n m : Type*} {J : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

local instance (S : Multiset ℝ) : DecidableEq S := Classical.decEq _

/-- Two lists with the same multiset of values differ by a bijection of the indices. -/
lemma exists_equiv {b : n → ℝ} {c : m → ℝ} (h : univ.val.map b = univ.val.map c) : ∃ e : n ≃ m, c ∘ e = b := by
  have k : ∀ x, Fintype.card {i // b i = x} = Fintype.card {i // c i = x} := fun x => by
    have := congrArg (Multiset.count x) h
    simpa [Multiset.count_map, Fintype.card_subtype, Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (k x), funext fun i => Equiv.ofFiberEquiv_map _ i⟩

variable (N η F) in
/-- The mean as a function of the time and the multiset of weights. -/
def mval : Fn := fun u S => mean N η F (fun x : S => x.1) u

lemma mval_map (hF : Continuous F) (b : n → ℝ) (u : ℝ) : mean N η F b u = mval N η F u (univ.val.map b) := by
  obtain ⟨e, h⟩ := exists_equiv (b := b) (c := fun x : (univ.val.map b : Multiset ℝ) => x.1)
    (Multiset.map_univ_coe _).symm
  exact (congrArg (mean N η F · u) h.symm).trans (mean_equiv e _ u hF)

lemma map_join (β : ℝ) (s : m → ℝ) (b : n → ℝ) :
    univ.val.map (joinList β s b) = univ.val.map (fun i => (β*s i)^2)+univ.val.map b := by
  rw [← univ_disjSum_univ]
  simp [Finset.disjSum, Multiset.disjSum, joinList, Function.comp_def]

/-- The mean is bounded by the test. -/
lemma mean_bound {A : ℝ} (hA : ∀ r, ‖F r‖ ≤ A) (b : n → ℝ) (u : ℝ) : |mean N η F b u| ≤ A := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => hA _)).trans (le_of_eq (by simp))

/-! ### The two properties -/

/-- The coefficients in the variable w = β², with the value at 0 in the first place. -/
def pinned (v : ℝ) (k : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then v else if i ≤ k then a i else 0

lemma pinned_bound {v C A : ℝ} {k : ℕ} {a : ℕ → ℝ} (C0 : 0 ≤ C) (hv : |v| ≤ A) (ha : ∀ i ≤ k, |a i| ≤ C) (i : ℕ) :
    |pinned v k a i| ≤ C+A := by
  have A0 := (abs_nonneg _).trans hv
  unfold pinned
  split_ifs with h h'
  · linarith
  · linarith [ha i h']
  · rw [abs_zero]; positivity

lemma pinned_taylor {v C A : ℝ} {k : ℕ} {a : ℕ → ℝ} {g : ℝ → ℝ} (hv : |v| ≤ A)
    (h : ∀ β, 0 < β → β ≤ 1 → |g (β^2)-v-∑ i ∈ range k, a (i+1)*β^(2*(i+1))| ≤ C*β^(2*(k+1))) :
    Taylor (k+1) (C+A) g (pinned v k a) := fun w w0 w1 => by
  have A0 := (abs_nonneg _).trans hv
  have := h √w (Real.sqrt_pos.2 w0) (Real.sqrt_le_one.2 w1)
  simp only [pow_mul, Real.sq_sqrt w0.le] at this
  rw [sum_range_succ', add_comm (∑ _ ∈ _, _), ← sub_sub]
  have e : ∑ i ∈ range k, pinned v k a (i+1)*w^(i+1) = ∑ i ∈ range k, a (i+1)*w^(i+1) :=
    sum_congr rfl fun i hi => by
      simp [pinned, show i+1 ≤ k by have := mem_range.1 hi; omega]
  rw [e, pow_zero, mul_one]
  exact this.trans (by gcongr; linarith)

lemma exists_fin {T : Multiset ℝ} {r : ℕ} (h : T.card = r) : ∃ t : Fin r → ℝ, univ.val.map t = T := by
  subst h
  obtain ⟨l, rfl⟩ := Quot.exists_rep T
  exact ⟨l.get, (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))⟩

/-- The class of the Gaussian means of smooth tests with compact support. -/
def Means (N : Noise) (η : J → ℝ) (m : Fn) : Prop := ∃ F, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ m = mval N η F

/-- **The Gaussian means have the two properties of `Gauss/Family`.** -/
theorem means_base (he : ∀ j, 0 < η j) (N : Noise) : Base (Means N η) where
  regular := by
    rintro _ ⟨F, hF, hs, rfl⟩ r M
    obtain ⟨_, _, _, _, ser⟩ := weight_series.{0} (Fin r) he N hF hs
    obtain ⟨C, C0, h⟩ := ser M
    obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
    have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    refine ⟨C+A+(M+1:ℕ)*(C+A), by positivity, fun u hu S T hT rT => ?_⟩
    obtain ⟨t, rfl⟩ := exists_fin hT
    have ht : ∀ i, 0 < t i ∧ t i ≤ 1 := fun i => rT _ (Multiset.mem_map_of_mem _ (mem_univ_val i))
    obtain ⟨a, a1, -, a3⟩ := h S (fun x => x.1) u hu (fun i => √(t i)) fun i =>
      ⟨Real.sqrt_pos.2 (ht i).1, Real.sqrt_le_one.2 (ht i).2⟩
    simp only [mval_map hF.continuous, map_join, Multiset.map_univ_coe, mul_pow, Real.sq_sqrt (ht _).1.le] at a3
    have b0 : |mval N η F u S| ≤ A := mean_bound hA _ _
    have T1 := pinned_taylor (g := fun w => mval N η F u (univ.val.map (fun i => w*t i)+S)) b0 a3
    have T2 := T1.trunc (by positivity) (pinned_bound C0 b0 a1) (Nat.le_succ M)
    refine ⟨_, rfl, fun i => (pinned_bound C0 b0 a1 i).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    simpa only [grow, Multiset.map_map, Function.comp_def, mul_comm] using T2
  timed := by
    rintro _ ⟨F, hF, hs, rfl⟩
    refine ⟨_, ⟨stretch η F, stretch_smooth hF, stretch_supp hs, rfl⟩, fun u hu S => ?_⟩
    obtain ⟨Φ, hΦ, cΦ, ⟨ρ, ρ0, hρ⟩, ser⟩ := weight_series.{0} Unit he N hF hs
    obtain ⟨C, C0, h⟩ := ser 1
    obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
    have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    obtain ⟨a, a1, a2, a3⟩ := h S (fun x => x.1) u hu.le 1 fun _ => by norm_num
    obtain ⟨ic, eq⟩ := a2 rfl le_rfl
    simp only [mval_map hF.continuous, map_join, Multiset.map_univ_coe, Pi.one_apply, mul_one] at a3
    have b0 : |mval N η F u S| ≤ A := mean_bound hA _ _
    have T1 := pinned_taylor (g := fun w => mval N η F u (w ::ₘ S)) (a := a) (C := C) (k := 1) b0
      (by simpa using a3)
    have := mean_time he hF hs N hΦ cΦ ρ0 hρ (fun x : S => x.1) hu.le ic
    rw [cf_eq (by positivity) (pinned_bound C0 b0 a1) T1 one_lt_two]
    rw [← eq] at this
    exact this

end SparseEdge.MicroLaw
