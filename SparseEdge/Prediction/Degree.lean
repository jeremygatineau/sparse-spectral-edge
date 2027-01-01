module

public import SparseEdge.Prediction.RefreshMean

@[expose] public section


/-! # Prediction and degree

The products of the normalized entries over sets of positions are an orthonormal basis of the functions of the graph.
The conditional mean given the graph retained at time h multiplies the mean square of the component of degree k by
e^(-hk/√n). So the mean square of the conditional mean is the Laplace transform of the degree law. -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly

variable {n : ℕ} {d : ℝ≥0} {h : ℝ≥0∞}

/-! ### Products over the entries -/

private lemma entry_prod (p : unitInterval) (φ : Fin n × Fin n → Bool → ℝ) :
    ∫ A, ∏ e, φ e (A e.1 e.2) ∂bernoulliMatrix n p = ∏ e, (p*φ e true+(1-p)*φ e false) := by
  simp only [Fintype.prod_prod_type, bernoulliMatrix]
  rw [integral_fintype_prod_eq_prod (fun i (u : Fin n → Bool) => ∏ j, φ (i,j) (u j))]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_fintype_prod_eq_prod (fun j => φ (i,j))]
  exact prod_congr rfl fun j _ => by rw [integral_bernoulliMeasure]; simp

private def unit (p : ℝ) (b : Bool) : ℝ := ((if b then 1 else 0)-p)/√(p*(1-p))

private def slope (r p : ℝ) (b : Bool) : ℝ := (1-p)/(1-r)*(((if b then 1 else 0)-r)/√(p*(1-p)))

private lemma full (S : Finset (Fin n × Fin n)) (u : Bool → ℝ) (A : Sample n) :
    ∏ e ∈ S, u (A e.1 e.2) = ∏ e, if e ∈ S then u (A e.1 e.2) else 1 := by simp

private lemma slope_prod {r p : unitInterval} (h0 : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1) (r1 : (r:ℝ) < 1) {ρ : ℝ}
    (hρ : ρ*(p*(1-r)) = r*(1-p)) (S T : Finset (Fin n × Fin n)) :
    ∫ A, (∏ e ∈ S, slope r p (A e.1 e.2))*∏ e ∈ T, slope r p (A e.1 e.2) ∂bernoulliMatrix n r =
      if S = T then ρ^#S else 0 := by
  simp only [full, ← prod_mul_distrib]
  rw [entry_prod r fun e b => (if e ∈ S then slope r p b else 1)*if e ∈ T then slope r p b else 1]
  have q := sub_pos.2 h1
  have q' := (sub_pos.2 r1).ne'
  have w : 0 < √((p:ℝ)*(1-p)) := Real.sqrt_pos.2 (mul_pos h0 q)
  have w2 := Real.sq_sqrt (mul_pos h0 q).le
  have mean : r*slope r p true+(1-r)*slope r p false = 0 := by simp [slope]; ring
  have square : r*(slope r p true*slope r p true)+(1-r)*(slope r p false*slope r p false) = ρ := by
    have : ρ = r*(1-p)/(p*(1-r)) := by field_simp; linear_combination hρ
    rw [this]
    calc _ = ((1-p)/(1-r))^2*(r*(1-r))/√((p:ℝ)*(1-p))^2 := by simp [slope]; field_simp; ring
      _ = _ := by rw [w2]; field_simp
  split_ifs with e
  · subst e
    trans ∏ e, if e ∈ S then ρ else 1
    · refine prod_congr rfl fun e _ => ?_
      split_ifs
      · exact square
      · ring
    · simp
  · obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ S ↔ e ∈ T) := by by_contra! c; exact e (ext c)
    refine prod_eq_zero (mem_univ e) ?_
    by_cases a : e ∈ S <;> by_cases b : e ∈ T <;> simp [a, b] at he ⊢ <;> exact mean

private lemma edge_range (hd : 0 < d) (hn : (d:ℝ) < n) : 0 < (edgeProb d n:ℝ) ∧ (edgeProb d n:ℝ) < 1 := by
  have d0 : (0:ℝ) < d := hd
  rw [edgeProb_value hn.le]
  exact ⟨div_pos d0 (d0.trans hn), (div_lt_one (d0.trans hn)).2 hn⟩

/-- **The characters are orthonormal.** -/
theorem character_orthonormal (hd : 0 < d) (hn : (d:ℝ) < n) (S T : Finset (Fin n × Fin n)) :
    ∫ A, character (edgeProb d n) S A*character (edgeProb d n) T A ∂graphLaw d n = if S = T then 1 else 0 := by
  obtain ⟨h0, h1⟩ := edge_range hd hn
  have a := slope_prod h0 h1 h1 (one_mul _) S T
  have e (b : Bool) : slope (edgeProb d n) (edgeProb d n) b = unit (edgeProb d n) b := by
    rw [slope, div_self (sub_pos.2 h1).ne', one_mul]; rfl
  simp only [e, one_pow] at a
  exact a

/-- The conditional mean of a character is a product over the entries of the retained graph. -/
private lemma condMean_character (hn : (d:ℝ) < n) (S : Finset (Fin n × Fin n)) (B : Sample n) :
    condMean d h n (character (edgeProb d n) S) B = ∏ e ∈ S, slope (keep d h n) (edgeProb d n) (B e.1 e.2) := by
  have r1 := (retention_spec (h := h) hn).1
  have k := fresh_spec (keep_le d h n)
  have e (C : Sample n) : character (edgeProb d n) S (fill B C) =
      ∏ e : Fin n × Fin n, if e ∈ S then unit (edgeProb d n) (B e.1 e.2 || C e.1 e.2) else 1 := by
    simp [character, unit, fill]
  simp only [condMean, e]
  rw [entry_prod _ fun e b => if e ∈ S then unit (edgeProb d n) (B e.1 e.2 || b) else 1, full]
  refine prod_congr rfl fun e _ => ?_
  have q := (sub_pos.2 r1).ne'
  have s : (fresh (keep d h n) (edgeProb d n):ℝ) = 1-(1-edgeProb d n)/(1-keep d h n) := by
    field_simp; linear_combination -k
  split_ifs
  · cases B e.1 e.2 <;> simp only [Bool.true_or, Bool.false_or, unit, slope, s, Bool.false_eq_true, ite_true, ite_false]
      <;> field_simp <;> ring
  · ring

/-! ### Completeness -/

/-- The coefficient of a function at a character. -/
def weight (d : ℝ≥0) (n : ℕ) (f : Sample n → ℝ) (S : Finset (Fin n × Fin n)) : ℝ :=
  ∫ B, f B*character (edgeProb d n) S B ∂graphLaw d n

/-- **Every function of the graph is the sum of its projections on the characters.** -/
theorem character_expansion (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) (A : Sample n) :
    f A = ∑ S, weight d n f S*character (edgeProb d n) S A := by
  obtain ⟨h0, h1⟩ := edge_range hd hn
  set p := edgeProb d n
  have q := sub_pos.2 h1
  have w2 := Real.mul_self_sqrt (mul_pos h0 q).le
  have w : 0 < √((p:ℝ)*(1-p)) := Real.sqrt_pos.2 (mul_pos h0 q)
  have kernel (B : Sample n) : ∑ S, character p S B*character p S A =
      ∏ e : Fin n × Fin n, (1+unit p (B e.1 e.2)*unit p (A e.1 e.2)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun S _ => prod_mul_distrib.symm
  have zero (a b : Bool) (hab : b ≠ a) : 1+unit p b*unit p a = 0 := by
    have : unit p b*unit p a = ((if b then 1 else 0)-p)*((if a then 1 else 0)-p)/(p*(1-p)) := by
      simp only [unit]; rw [div_mul_div_comm, w2]
    rw [this]
    cases a <;> cases b <;> simp at hab ⊢ <;> field_simp <;> ring
  have only (B : Sample n) : f B*∏ e : Fin n × Fin n, (1+unit p (B e.1 e.2)*unit p (A e.1 e.2)) =
      f A*∏ e : Fin n × Fin n, (1+unit p (B e.1 e.2)*unit p (A e.1 e.2)) := by
    by_cases hB : B = A
    · rw [hB]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hB
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    rw [prod_eq_zero (mem_univ (i,j)) (zero _ _ hj), mul_zero, mul_zero]
  simp only [weight, ← integral_mul_const, mul_assoc]
  rw [← integral_finsetSum _ fun _ _ => .of_finite]
  change f A = ∫ B, ∑ S, f B*(character p S B*character p S A) ∂bernoulliMatrix n p
  simp_rw [← mul_sum, kernel, only]
  rw [integral_const_mul, entry_prod p fun e b => 1+unit p b*unit p (A e.1 e.2), prod_eq_one, mul_one]
  intro e _
  simp [unit]; ring

/-! ### The degree law -/

/-- **Parseval's identity for conditional means.** -/
private lemma condMean_parseval (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) =
      ∑ S, (retention h n:ℝ)^#S*weight d n f S^2 := by
  obtain ⟨h0, h1⟩ := edge_range hd hn
  obtain ⟨r1, hρ⟩ := retention_spec (h := h) hn
  have e (B : Sample n) : condMean d h n f B =
      ∑ S, weight d n f S*∏ e ∈ S, slope (keep d h n) (edgeProb d n) (B e.1 e.2) := by
    rw [show f = fun A => ∑ S, weight d n f S*character (edgeProb d n) S A from
      funext (character_expansion hd hn f), condMean_sum]
    simp only [condMean_mul, condMean_character hn, ← character_expansion hd hn f]
  simp_rw [e, sq (∑ S, _), sum_mul_sum, mul_mul_mul_comm]
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_const_mul, slope_prod h0 h1 r1 hρ, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

/-- The square mean of a component. -/
private lemma component_square (hd : 0 < d) (hn : (d:ℝ) < n) (k : ℕ) (f : Sample n → ℝ) :
    ∫ A, component d n k f A^2 ∂graphLaw d n = ∑ S with #S = k, weight d n f S^2 := by
  change ∫ A, (∑ S with #S = k, weight d n f S*character (edgeProb d n) S A)^2 ∂graphLaw d n = _
  simp_rw [sq (∑ S with _, _), sum_mul_sum, mul_mul_mul_comm]
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine sum_congr rfl fun S hS => ?_
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_const_mul, character_orthonormal hd hn, mul_ite, mul_zero, sum_ite_eq, hS, ite_true]
  ring

private lemma card_range (S : Finset (Fin n × Fin n)) : #S ∈ range (n^2+1) := by
  have := card_le_univ S
  rw [Fintype.card_prod, Fintype.card_fin] at this
  rw [mem_range, sq]; omega

/-- A function is the sum of its components. -/
theorem component_sum (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) (A : Sample n) :
    ∑ k ∈ range (n^2+1), component d n k f A = f A := by
  rw [character_expansion hd hn f A]
  exact sum_fiberwise_of_maps_to (fun S _ => card_range S) _

/-- The component of degree k keeps the products of k entries and removes all others. -/
theorem component_character (hd : 0 < d) (hn : (d:ℝ) < n) (k : ℕ) (S : Finset (Fin n × Fin n)) (A : Sample n) :
    component d n k (character (edgeProb d n) S) A = if #S = k then character (edgeProb d n) S A else 0 := by
  simp only [component, character_orthonormal hd hn, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_filter, mem_univ,
    true_and]

/-- **The mean square of the conditional mean as a sum over degrees.** -/
theorem condMean_degree (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) =
      ∑ k ∈ range (n^2+1), (retention h n:ℝ)^k*∫ A, component d n k f A^2 ∂graphLaw d n := by
  rw [condMean_parseval hd hn, ← sum_fiberwise_of_maps_to fun S _ => card_range S]
  refine sum_congr rfl fun k _ => ?_
  rw [component_square hd hn, mul_sum]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]

lemma degreeLaw_mean (f : Sample n → ℝ) (g : ℝ≥0∞ → ℝ) : ∫ x, g x ∂(degreeLaw d n f : Measure ℝ≥0∞) =
    ∑ k ∈ range (n^2+1), (∫ A, component d n k f A^2 ∂graphLaw d n)*g (ENNReal.ofReal (k/√n)) := by
  change ∫ x, g x ∂(∑ k ∈ range (n^2+1), ENNReal.ofReal _ • Measure.dirac _) = _
  rw [integral_finsetSum_measure fun k _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), smul_eq_mul]

/-- **Identity (1.2).** The mean square of the conditional mean is the Laplace transform of the degree law. -/
theorem condMean_laplace (hd : 0 < d) (hn : (d:ℝ) < n) (hh : h ≠ ∞) (f : Sample n → ℝ) :
    ∫ B, condMean d h n f B^2 ∂bernoulliMatrix n (keep d h n) =
      ∫ x, Real.exp (-(h*x).toReal) ∂(degreeLaw d n f : Measure ℝ≥0∞) := by
  rw [condMean_degree hd hn, degreeLaw_mean]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  simp only [retention, hh, ite_false]
  rw [← Real.exp_nat_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1; ring

/-- The degree law has no mass at infinity. -/
lemma degreeLaw_top (f : Sample n → ℝ) : (degreeLaw d n f : Measure ℝ≥0∞) {∞} = 0 := by
  have := degreeLaw_mean (d := d) f (Set.indicator {∞} 1)
  rw [integral_indicator_one (measurableSet_singleton _)] at this
  rw [← measureReal_eq_zero_iff, this]
  simp

/-- The total mass is the mean square. -/
theorem degreeLaw_mass (hd : 0 < d) (hn : (d:ℝ) < n) (f : Sample n → ℝ) :
    ((degreeLaw d n f).mass:ℝ) = ∫ A, f A^2 ∂graphLaw d n := by
  have := condMean_laplace (h := 0) hd hn (by simp) f
  simp only [condMean_zero hn.le, keep_zero hn.le] at this
  rw [this]
  simp only [zero_mul, ENNReal.toReal_zero, neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
  rfl

end SparseEdge.Prediction
