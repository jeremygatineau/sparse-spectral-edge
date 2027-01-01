module

public import SparseEdge.Prediction.Refresh
public import SparseEdge.Prediction.Statement

@[expose] public section


/-! # Conditional means given the retained graph

The completions are independent given the retained graph, so the mean of a product of functions of separate completions
is the mean of the product of the conditional means. The conditional means at two times form a semigroup. Their mean
squares decrease in time, and the prediction error is the difference of two mean squares. -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {n : ℕ} {ι : Type*} [Fintype ι] {d : ℝ≥0} {h h' : ℝ≥0∞}

private lemma pi_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace α] (a : α) :
    (Measure.pi fun _ : ι => Measure.dirac a) = Measure.dirac fun _ => a := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _)]
  simp [Set.indicator, Finset.prod_ite_zero]

/-- The empty graph is retained at density zero. -/
lemma bernoulli_zero (n : ℕ) : bernoulliMatrix n 0 = Measure.dirac fun _ _ => false := by
  simp only [bernoulliMatrix, bernoulliMeasure_zero]
  exact (congrArg (fun μ => Measure.pi fun _ : Fin n => μ) (pi_dirac false)).trans (pi_dirac _)

/-! ### Elementary properties -/

lemma condMean_sub (f g : Sample n → ℝ) (B : Sample n) :
    condMean d h n (fun A => f A-g A) B = condMean d h n f B-condMean d h n g B :=
  integral_sub .of_finite .of_finite

lemma condMean_mul (c : ℝ) (f : Sample n → ℝ) (B : Sample n) :
    condMean d h n (fun A => c*f A) B = c*condMean d h n f B := integral_const_mul _ _

lemma condMean_sum {κ : Type*} (s : Finset κ) (f : κ → Sample n → ℝ) (B : Sample n) :
    condMean d h n (fun A => ∑ k ∈ s, f k A) B = ∑ k ∈ s, condMean d h n (f k) B :=
  integral_finsetSum _ fun _ _ => .of_finite

lemma condMean_const (c : ℝ) (B : Sample n) : condMean d h n (fun _ => c) B = c := by simp [condMean]

/-- A conditional mean has the bound of the function. -/
lemma condMean_bound {f : Sample n → ℝ} {C : ℝ} (hf : ∀ A, |f A| ≤ C) (B : Sample n) : |condMean d h n f B| ≤ C := by
  simpa [condMean] using norm_integral_le_of_norm_le_const
    (μ := bernoulliMatrix n (fresh (keep d h n) (edgeProb d n))) (f := fun A => f (fill B A)) (.of_forall fun A => hf _)

/-- At time zero the graph is known. -/
lemma condMean_zero (hn : (d:ℝ) ≤ n) (f : Sample n → ℝ) (B : Sample n) : condMean d 0 n f B = f B := by
  have : fresh (edgeProb d n) (edgeProb d n) = 0 := by unfold fresh; split_ifs <;> simp
  rw [condMean, keep_zero hn, this, bernoulli_zero, integral_dirac]
  congr 1; funext i j; exact Bool.or_false _

/-! ### Products and the semigroup -/

/-- **The completions are independent given the retained graph.** -/
theorem completion_prod (G : Sample n → ℝ) (f : ι → Sample n → ℝ) :
    ∫ ω, G ω.1*∏ i, f i (completion i ω) ∂copiesLaw d h ι n =
      ∫ B, G B*∏ i, condMean d h n (f i) B ∂bernoulliMatrix n (keep d h n) := by
  rw [copiesLaw, integral_prod _ .of_finite]
  refine integral_congr_ae (.of_forall fun B => ?_)
  simp only [completion, integral_const_mul]
  exact congrArg _ (integral_fintype_prod_eq_prod fun i C => f i (fill B C))

/-- The mean square of the conditional mean is the mean product over two completions. -/
theorem completion_pair (f : Sample n → ℝ) : ∫ ω, f (completion 0 ω)*f (completion 1 ω) ∂copiesLaw d h (Fin 2) n =
    ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) := by
  simpa [Fin.prod_univ_two, sq] using completion_prod (d := d) (h := h) (fun _ => 1) (fun _ : Fin 2 => f)

/-- The mean of a function of a completion and the retained graph. -/
lemma completion_mul (G f : Sample n → ℝ) (i : ι) : ∫ ω, G ω.1*f (completion i ω) ∂copiesLaw d h ι n =
    ∫ B, G B*condMean d h n f B ∂bernoulliMatrix n (keep d h n) := by
  classical
  have := completion_prod (d := d) (h := h) G (fun j : ι => if j = i then f else fun _ => 1)
  have e (j : ι) (B : Sample n) : condMean d h n (if j = i then f else fun _ => 1) B =
      if j = i then condMean d h n f B else 1 := by split_ifs <;> simp [condMean_const]
  simp only [e, ite_apply] at this
  simpa using this

private lemma mean_fill {r s p : unitInterval} (law : (1-(r:ℝ))*(1-s) = 1-p) (g : Sample n → ℝ) :
    ∫ A, ∫ C, g (fill A C) ∂bernoulliMatrix n s ∂bernoulliMatrix n r = ∫ A, g A ∂bernoulliMatrix n p := by
  rw [← (fill_law law).map_eq, integral_map (fill_law law).aemeasurable (by fun_prop), integral_prod _ .of_finite]

/-- The mean of the conditional mean. -/
lemma condMean_mean (f : Sample n → ℝ) :
    ∫ B, condMean d h n f B ∂bernoulliMatrix n (keep d h n) = ∫ A, f A ∂graphLaw d n :=
  mean_fill (fresh_spec (keep_le d h n)) f

/-- **Semigroup.** The conditional mean at a later time is the conditional mean of the one at an earlier time. -/
theorem condMean_semigroup (hh : h ≤ h') (f : Sample n → ℝ) (A : Sample n) : condMean d h' n f A =
    ∫ B, condMean d h n f (fill A B) ∂bernoulliMatrix n (fresh (keep d h' n) (keep d h n)) := by
  simp only [condMean, fill_assoc]
  exact (mean_fill (fresh_trans (keep_anti d n hh) (keep_le d h n)) fun X => f (fill A X)).symm

/-! ### Contraction -/

private lemma sq_mean_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g : Ω → ℝ) : (∫ x, g x ∂μ)^2 ≤ ∫ x, g x^2 ∂μ := by
  have a := integral_nonneg (μ := μ) (f := fun x => (g x-∫ y, g y ∂μ)^2) fun _ => sq_nonneg _
  generalize e : ∫ y, g y ∂μ = m at a ⊢
  mean_simp [show ∀ x, (g x-m)^2 = g x^2-2*m*g x+m^2 from fun x => by ring, e] at a
  linarith

/-- **The mean square of the conditional mean decreases in time.** -/
theorem condMean_sq_anti (d : ℝ≥0) (n : ℕ) (f : Sample n → ℝ) :
    Antitone fun h => ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) := by
  intro h h' hh
  refine le_trans ?_ (mean_fill (fresh_spec (keep_anti d n hh)) fun B => condMean d h n f B^2).le
  refine integral_mono .of_finite .of_finite fun A => ?_
  simp only [condMean_semigroup hh f A]
  exact sq_mean_finite _

/-- **Conditional expectation contracts in L².** -/
theorem condMean_sq_le (f : Sample n → ℝ) :
    ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) ≤ ∫ A, f A^2 ∂graphLaw d n :=
  (integral_mono .of_finite .of_finite fun _ => sq_mean_finite _).trans_eq (condMean_mean fun A => f A^2)

/-- **The error of the prediction.** -/
theorem condMean_error (f : Sample n → ℝ) (i : ι) :
    ∫ ω, (f (completion i ω)-condMean d h n f ω.1)^2 ∂copiesLaw d h ι n =
      ∫ A, f A^2 ∂graphLaw d n-∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) := by
  have a := completion_mul (d := d) (h := h) (fun _ => 1) (fun A => f A^2) i
  have b := completion_mul (d := d) (h := h) (condMean d h n f) f i
  have c := completion_mul (d := d) (h := h) (fun B => condMean d h n f B^2) (fun _ => 1) i
  simp only [one_mul, mul_one, condMean_const, ← sq] at a b c
  rw [condMean_mean] at a
  rw [← a, ← c]
  have e (ω : Sample n × (ι → Sample n)) : (f (completion i ω)-condMean d h n f ω.1)^2 =
      f (completion i ω)^2-2*(condMean d h n f ω.1*f (completion i ω))+condMean d h n f ω.1^2 := by ring
  simp_rw [e]
  rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite, integral_const_mul, b, c]
  ring

end SparseEdge.Prediction
