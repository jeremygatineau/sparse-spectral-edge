module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Matrix.Model
public import SparseEdge.Tools.ProductWeights

@[expose] public section


/-! # Averages over independent coins

`avg p f` is the mean of `f` over independent Bernoulli(`p`) coins indexed by a finite type. The entries of the sparse
matrix are such coins, see `matrix_avg`. The main result is `avg_deriv`: the derivative in `p`
is the expected sum of the differences of `f` across single coins. In `avg_deriv_moving` the function depends on the
parameter too. `avg_split` conditions on all coins but one. -/
open MeasureTheory ProbabilityTheory Finset Function
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Loss (wsum wsum_mono wsum_add wsum_mul wsum_sum wsum_const bitWeight bit_nonneg bit_total)
open SingularValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The mean over independent coins of success probability `p`. -/
def avg (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := wsum (fun _ => bitWeight p) f

/-- Averages for probabilities `p` in [0,1] are monotone. -/
lemma avg_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → ℝ} (h : ∀ A, f A ≤ g A) : avg p f ≤ avg p g :=
  wsum_mono (fun _ => bit_nonneg h0 h1) h

lemma avg_add (f g : (ι → Bool) → ℝ) : avg p (fun A => f A+g A) = avg p f+avg p g := wsum_add
lemma avg_sub (f g : (ι → Bool) → ℝ) : avg p (fun A => f A-g A) = avg p f-avg p g := by
  simp only [avg, wsum, mul_sub, sum_sub_distrib]
lemma avg_mul (c : ℝ) (f : (ι → Bool) → ℝ) : avg p (fun A => c*f A) = c*avg p f := wsum_mul c
lemma avg_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    avg p (fun A => ∑ k ∈ s, f k A) = ∑ k ∈ s, avg p (f k) := wsum_sum s f

/-- The total mass is one. -/
lemma avg_one : avg p (fun _ : ι → Bool => (1:ℝ)) = 1 := wsum_const (fun _ => bit_total p) 1

/-- The absolute value of an average is at most the average of the absolute values. -/
lemma avg_abs (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → Bool) → ℝ) : |avg p f| ≤ avg p fun A => |f A| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun A _ => ?_))
  rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => bit_nonneg h0 h1 _)]

/-- Insert the value b at e. -/
def glue (e : ι) (b : Bool) (B : {j // j ≠ e} → Bool) : ι → Bool := (Equiv.funSplitAt e Bool).symm (b, B)

lemma glue_self (e : ι) (b : Bool) (B : {j // j ≠ e} → Bool) : glue e b B e = b := by
  simp [glue, Equiv.funSplitAt, Equiv.piSplitAt]
lemma glue_ne (e : ι) (b : Bool) (B : {j // j ≠ e} → Bool) (j : {j // j ≠ e}) : glue e b B j = B j := by
  simp [glue, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
lemma glue_update (e : ι) (b c : Bool) (B : {j // j ≠ e} → Bool) : update (glue e b B) e c = glue e c B := by
  funext j
  by_cases h : j = e
  · subst h; rw [update_self, glue_self]
  · rw [update_of_ne h]; exact (glue_ne e b B ⟨j,h⟩).trans (glue_ne e c B ⟨j,h⟩).symm

lemma sum_glue (e : ι) (F : (ι → Bool) → ℝ) :
    ∑ A, F A = ∑ B : {j // j ≠ e} → Bool, (F (glue e true B)+F (glue e false B)) := by
  rw [← (Equiv.funSplitAt e Bool).symm.sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun B _ => by rw [Fintype.sum_bool]; rfl

/-- The mass of the coins other than e. -/
def restMass (p : ℝ) (e : ι) (B : {j // j ≠ e} → Bool) : ℝ := ∏ j, bitWeight p (B j)

lemma mass_glue (e : ι) (b : Bool) (B : {j // j ≠ e} → Bool) :
    ∏ j, bitWeight p (glue e b B j) = bitWeight p b*restMass p e B := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ e, glue_self]
  simp only [glue_ne, restMass]

/-- Average over the coin `e` first, then over the other coins. -/
lemma avg_split (e : ι) (f : (ι → Bool) → ℝ) : avg p f =
    ∑ B, restMass p e B*(p*f (glue e true B)+(1-p)*f (glue e false B)) := by
  rw [avg, wsum, sum_glue e]
  refine sum_congr rfl fun B _ => ?_
  rw [mass_glue, mass_glue]; simp only [bitWeight]; simp; ring

/-- Fixing the coin `e` leaves the average over the other coins. -/
lemma avg_update (e : ι) (c : Bool) (f : (ι → Bool) → ℝ) :
    avg p (fun A => f (update A e c)) = ∑ B, restMass p e B*f (glue e c B) := by
  rw [avg_split e]
  refine sum_congr rfl fun B _ => ?_
  rw [glue_update, glue_update]; ring

/-- **The derivative of a finite Bernoulli average.** -/
theorem avg_deriv (f : (ι → Bool) → ℝ) (p : ℝ) : HasDerivAt (fun p => avg p f)
    (∑ e, (avg p (fun A => f (update A e true))-avg p fun A => f (update A e false))) p := by
  have one : ∀ (A : ι → Bool) (e : ι), HasDerivAt (fun p => bitWeight p (A e)) (if A e then 1 else -1) p := by
    intro A e
    cases h : A e
    · simpa [bitWeight] using (hasDerivAt_id' p).const_sub 1
    · simpa [bitWeight] using hasDerivAt_id' p
  have h : HasDerivAt (fun p => avg p f) (∑ A : ι → Bool,
      (∑ e, (∏ j ∈ univ.erase e, bitWeight p (A j)) • (if A e then (1:ℝ) else -1))*f A) p :=
    HasDerivAt.fun_sum fun A _ => (HasDerivAt.fun_finsetProd fun e _ => one A e).mul_const _
  refine h.congr_deriv ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_glue e, avg_update, avg_update, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  have m : ∀ b, ∏ j ∈ univ.erase e, bitWeight p (glue e b B j) = restMass p e B := by
    intro b
    rw [← filter_ne' univ e, restMass, ← prod_subtype_eq_prod_filter]
    rw [show Finset.subtype (fun x => x ≠ e) univ = univ by ext; simp]
    exact prod_congr rfl fun j _ => by rw [glue_ne]
  simp only [m, glue_self, smul_eq_mul]; simp; ring

/-- The same if the function depends on the parameter too. -/
theorem avg_deriv_moving {P : ℝ → ℝ} {P' s : ℝ} (hP : HasDerivAt P P' s) {h : ℝ → (ι → Bool) → ℝ}
    {h' : (ι → Bool) → ℝ} (hh : ∀ A, HasDerivAt (fun r => h r A) (h' A) s) :
    HasDerivAt (fun r => avg (P r) (h r))
      (avg (P s) fun A => h' A+P'*∑ e, (h s (update A e true)-h s (update A e false))) s := by
  have mass (A : ι → Bool) : DifferentiableAt ℝ (fun p => ∏ e, bitWeight p (A e)) (P s) := by
    refine DifferentiableAt.fun_finsetProd fun e _ => ?_
    cases A e <;> simp only [bitWeight, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop
  have frozen := (avg_deriv (h s) (P s)).unique
    (HasDerivAt.fun_sum fun A _ => (mass A).hasDerivAt.mul_const (h s A))
  refine (HasDerivAt.fun_sum fun A _ => ((mass A).hasDerivAt.comp s hP).mul (hh A)).congr_deriv ?_
  rw [avg_add, avg_mul, avg_sum]
  simp only [avg_sub]
  rw [frozen, sum_add_distrib, add_comm, mul_sum]
  exact congrArg _ (sum_congr rfl fun A _ => by ring)

/-- Averages of continuous functions are continuous in the parameter. -/
lemma avg_continuousOn {S : Set ℝ} {P : ℝ → ℝ} (hP : ContinuousOn P S) {h : ℝ → (ι → Bool) → ℝ}
    (hh : ∀ A, ContinuousOn (fun r => h r A) S) : ContinuousOn (fun r => avg (P r) (h r)) S :=
  continuousOn_finsetSum _ fun A _ => (continuousOn_finsetProd _ fun e _ => by
    cases A e <;> simp only [bitWeight, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop).mul (hh A)

/-- The expected number of occupied coins. -/
lemma avg_occupied (p : ℝ) : avg p (fun A : ι → Bool => ∑ e, if A e then (1:ℝ) else 0) = Fintype.card ι*p := by
  have one (e : ι) : avg p (fun A => if A e then (1:ℝ) else 0) = p := by
    have h := avg_update (p := p) e true fun _ => (1:ℝ)
    simp only [avg_one, mul_one] at h
    simp [avg_split e, glue_self, ← sum_mul, ← h]
  rw [avg_sum, sum_congr rfl fun e _ => one e]; simp

/-- The matrix law as a finite average. -/
lemma matrix_avg {n : ℕ} (p : unitInterval) (f : Sample n → ℝ) :
    ∫ A, f A ∂bernoulliMatrix n p = avg (p:ℝ) fun A : Fin n × Fin n → Bool => f fun i j => A (i,j) := by
  have bit (b : Bool) : (bernoulliMeasure true false p {b}).toReal = bitWeight p b := by
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl,
        ENNReal.coe_toReal]; rfl
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp),
        ENNReal.coe_toReal]; rfl
  rw [integral_fintype Integrable.of_finite, avg, ← (Equiv.curry (Fin n) (Fin n) Bool).sum_comp]
  refine sum_congr rfl fun A _ => ?_
  simp only [Measure.real, bernoulliMatrix, Measure.pi_singleton, ENNReal.toReal_prod, bit, smul_eq_mul,
    Fintype.prod_prod_type]
  rfl

end SparseEdge.MicroLaw.Replace
