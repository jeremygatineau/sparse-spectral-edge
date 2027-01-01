module

public import SparseEdge.Giant.Digraph
public import SparseEdge.Exploration.FreshBits
public import SparseEdge.Tools.Mean

@[expose] public section


/-! # First moments of closed sets

Let Y be a set of k vertices. A row of the matrix has no entry in Y with probability (1-q)^k, it has one with
probability x = 1-(1-q)^k (`hit`), and two with probability at most (kq)². The rows are independent. So the
probability that the rows of Y have an entry in Y and those of O \ Y have none is x^k(1-x)^(m-k), m = |O|. Its sum over
all Y is the probability `bin` that a binomial variable is k.

`rows_le` is the general form of the estimate, with a separate factor c i for each row of Y. In the applications
(`Giant/FirstMoment`) Y is the set of the vertices from which a given vertex is reached. -/
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ} (p : unitInterval)

/-- The probability that a row has an entry in a set of k columns. -/
def hit (q : ℝ) (k : ℕ) : ℝ := 1-(1-q)^k

/-- The probability that a binomial variable with parameters m and `hit q k` is k. -/
def bin (m : ℕ) (q : ℝ) (k : ℕ) : ℝ := m.choose k*hit q k^k*(1-hit q k)^(m-k)

lemma hit_nonneg (k : ℕ) : 0 ≤ hit p k := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 p.2.2) (sub_le_self _ p.2.1))
lemma hit_le_one (k : ℕ) : hit p k ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.2 p.2.2) _)
lemma hit_compl (k : ℕ) : 1-hit p k = (1-(p:ℝ))^k := by unfold hit; ring

lemma bin_nonneg (m k : ℕ) : 0 ≤ bin m p k := by
  have := hit_nonneg p k; have := sub_nonneg.2 (hit_le_one p k); unfold bin; positivity

/-- The law of one row. -/
abbrev row (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) := Measure.pi fun _ => bernoulliMeasure true false p

variable (Y : Finset (Fin n))

/-- The probability that the entries in a set S of columns have the value b. -/
lemma cylinder (S : Finset (Fin n)) (b : Bool) : (row n p).real {y | ∀ j ∈ S, y j = b} =
    (bernoulliMeasure true false p).real {b}^#S := by
  have e : {y : Fin n → Bool | ∀ j ∈ S, y j = b} = Set.pi Set.univ fun j => if j ∈ S then {b} else Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
    exact forall_congr' fun j => by by_cases h : j ∈ S <;> simp [h]
  have t (j) : (bernoulliMeasure true false p (if j ∈ S then {b} else Set.univ)).toReal =
      if j ∈ S then (bernoulliMeasure true false p).real {b} else 1 := by
    split_ifs
    · rfl
    · simp
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [t]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma row_none : (row n p).real {y | ∀ j ∈ Y, y j = false} = (1-(p:ℝ))^#Y := by
  rw [cylinder, bernoulliMeasure_real_apply_of_notMem_of_mem] <;> simp

lemma row_some : (row n p).real {y | ∃ j ∈ Y, y j = true} = hit p #Y := by
  have := probReal_compl_eq_one_sub (μ := row n p) (s := {y | ∀ j ∈ Y, y j = false}) (Set.toFinite _).measurableSet
  rw [row_none] at this
  rw [hit, ← this]; congr 1; ext y; simp

lemma row_two : (row n p).real {y | ∃ i ∈ Y, ∃ j ∈ Y, i ≠ j ∧ y i = true ∧ y j = true} ≤ (#Y*(p:ℝ))^2 := by
  have one {i j : Fin n} (h : i ≠ j) : (row n p).real {y | y i = true ∧ y j = true} = (p:ℝ)^2 := by
    have := cylinder p ({i, j} : Finset (Fin n)) true
    rw [card_pair h, bernoulliMeasure_real_apply_of_mem_of_notMem p (s := {true}) (by simp) (by simp) (by simp)] at this
    simpa using this
  calc _ ≤ (row n p).real (⋃ x ∈ Y.offDiag, {y | y x.1 = true ∧ y x.2 = true}) := by
        refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
        obtain ⟨i, hi, j, hj, ne, h⟩ := hy
        exact Set.mem_biUnion (x := (i, j)) (mem_coe.2 (mem_offDiag.2 ⟨hi, hj, ne⟩)) h
    _ ≤ ∑ x ∈ Y.offDiag, (row n p).real {y | y x.1 = true ∧ y x.2 = true} := measureReal_biUnion_finset_le _ _
    _ = #Y.offDiag*(p:ℝ)^2 := by
        rw [sum_congr rfl fun x hx => one (mem_offDiag.1 hx).2.2, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [mul_pow]; gcongr
        rw [offDiag_card]; exact_mod_cast (Nat.sub_le _ _).trans (sq _).ge

/-- **Independent rows.** The rows of O outside Y have no entry in Y. -/
theorem rows_le {O : Finset (Fin n)} (hY : Y ⊆ O) {E : Fin n → Set (Fin n → Bool)} {c : Fin n → ℝ}
    (h : ∀ i ∈ Y, (row n p).real (E i) ≤ c i) :
    (bernoulliMatrix n p).real {A | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ i ∈ Y, A i ∈ E i} ≤
      (∏ i ∈ Y, c i)*(1-hit p #Y)^(#O-#Y) := by
  let F (i : Fin n) : Set (Fin n → Bool) := if i ∈ Y then E i else if i ∈ O then {y | ∀ j ∈ Y, y j = false} else Set.univ
  have e : {A : Sample n | (∀ i ∈ O \ Y, ∀ j ∈ Y, A i j = false) ∧ ∀ i ∈ Y, A i ∈ E i} = Set.pi Set.univ F := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases a : i ∈ Y <;> by_cases b : i ∈ O <;> simp [F, a, b]
  rw [e, measureReal_def, bernoulliMatrix, Measure.pi_pi, ENNReal.toReal_prod,
    ← prod_subset (subset_univ O) fun i _ hi => by simp [F, hi, show i ∉ Y from fun a => hi (hY a)],
    ← prod_sdiff hY, mul_comm, ← card_sdiff_of_subset hY, ← prod_const]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i hi => ?_)
    (prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i hi => ?_) (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (prod_nonneg fun i hi => measureReal_nonneg.trans (h i hi))
  · simp only [F, hi, ite_true]; exact h i hi
  · rw [mem_sdiff] at hi
    simp only [F, hi.1, hi.2, ite_true, ite_false]
    rw [hit_compl]; exact (row_none p Y).le

end SparseEdge.Giant
