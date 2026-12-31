module

public import SparseEdge.Assembly.Model
public import SparseEdge.Assembly.Products

@[expose] public section


/-! # The mean over independent noises, one for each direction

Let Δ_{r,i} be matrices of one size, for finitely many directions r and shifts i, and let N_r be independent Gaussian
matrices. `mixMean` is the mean of a test F of all counts of Δ_{r,i} + √T N_r. If F is a product over the directions, it is
the product of the means `Pencil.pencilMean` (`mixMean_prod`). Sums of products are dense, so two sequences of families
have the same means for all F, if they have the same means `pencilMean` for each direction (`mixMean_close`). The
statement is made along a filter, which is convergence in probability in the application. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ComplexConjugate ContDiff
noncomputable section
namespace SparseEdge.Assembly
open Resolvent MicroLaw Pencil

variable {Γ I : Type*} [Fintype Γ] [Fintype I]

/-- The mean over independent noises of a test of all counts. -/
def mixMean {m : ℕ} (Z : Γ → Noise) (κ : I → ℝ) (F : (Γ × I → ℝ) → ℝ) (T : ℝ)
    (Δ : Γ → I → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∫ N, F (fun q => reg (κ q.2) (Δ q.1 q.2+√T • (Z q.1).mat (N q.1)))
    ∂(Measure.pi fun r => std (Fin m × Fin m × Fin (Z r).c))

omit [Fintype Γ] [Fintype I] in
lemma measurable_counts {m : ℕ} (Z : Γ → Noise) (κ : I → ℝ) (T : ℝ) (Δ : Γ → I → Matrix (Fin m) (Fin m) ℂ) :
    Measurable fun (N : ∀ r, Fin m × Fin m × Fin (Z r).c → ℝ) (q : Γ × I) =>
      reg (κ q.2) (Δ q.1 q.2+√T • (Z q.1).mat (N q.1)) :=
  measurable_pi_iff.2 fun q => measurable_reg fun i j => (((((measurable_mat (Z q.1)).comp
    (measurable_pi_apply q.1)).eval_matrix (i := i) (j := j)).const_smul (√T)).const_add (Δ q.1 q.2 i j))

omit [Fintype I] in
/-- The mean of a bounded test is bounded. -/
lemma mixMean_bound {m : ℕ} (Z : Γ → Noise) (κ : I → ℝ) {F : (Γ × I → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C) (T : ℝ)
    (Δ : Γ → I → Matrix (Fin m) (Fin m) ℂ) : |mixMean Z κ F T Δ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun r => std (Fin m × Fin m × Fin (Z r).c))
    (f := fun N => F (fun q => reg (κ q.2) (Δ q.1 q.2+√T • (Z q.1).mat (N q.1)))) (.of_forall fun N => hC _)
  simpa [mixMean] using this

lemma pencilMean_bound {k m : ℕ} (N : Noise) (κ : Fin k → ℝ) {G : (Fin k → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, |G x| ≤ C) (T : ℝ)
    (Δ : Fin k → Matrix (Fin m) (Fin m) ℂ) : |pencilMean N κ G T Δ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := std (Fin m × Fin m × Fin N.c))
    (f := fun g => G fun i => reg (κ i) (Δ i+√T • N.mat g)) (.of_forall fun g => hC _)
  simpa [pencilMean] using this

/-- **The mean of a product over the directions** is the product of the means. -/
lemma mixMean_prod {k m : ℕ} (Z : Γ → Noise) (κ : Fin k → ℝ) (G : Γ → (Fin k → ℝ) → ℝ) (T : ℝ)
    (Δ : Γ → Fin k → Matrix (Fin m) (Fin m) ℂ) :
    mixMean Z κ (fun x => ∏ r, G r fun i => x (r, i)) T Δ = ∏ r, pencilMean (Z r) κ (G r) T (Δ r) :=
  integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun r => std (Fin m × Fin m × Fin (Z r).c)) fun r N =>
    G r fun i => reg (κ i) (Δ r i+√T • (Z r).mat N)

omit [Fintype Γ] in
/-- Products of bounded functions with small differences have a small difference. -/
lemma prod_sub_small {X : Type*} {L : Filter X} (s : Finset Γ) {f g : Γ → X → ℝ} {C : Γ → ℝ}
    (hf : ∀ r x, |f r x| ≤ C r) (hg : ∀ r x, |g r x| ≤ C r) (h : ∀ r, Tendsto (fun x => f r x-g r x) L (𝓝 0)) :
    Tendsto (fun x => ∏ r ∈ s, f r x-∏ r ∈ s, g r x) L (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have b : ∀ x, |∏ r ∈ s, f r x| ≤ ∏ r ∈ s, C r := fun x => by
      rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hf r x
    have t := bdd_le_mul_tendsto_zero' (∏ r ∈ s, C r) (.of_forall b) (h a)
    have t' := bdd_le_mul_tendsto_zero' (C a) (.of_forall (hg a)) ih
    refine (by simpa using t.add t' : Tendsto _ _ _).congr fun x => ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring

omit [Fintype Γ] in
/-- The mean of a test which is close to a finite sum of bounded functions. -/
lemma mean_near_sum {Ω J : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] [Fintype J]
    {f : Ω → ℝ} {g : J → Ω → ℝ} {C : ℝ} {D : J → ℝ} (mf : Measurable f) (mg : ∀ j, Measurable (g j))
    (hf : ∀ x, |f x| ≤ C) (hg : ∀ j x, |g j x| ≤ D j) (a : J → ℝ) {ε : ℝ} (h : ∀ x, |f x-∑ j, a j*g j x| ≤ ε) :
    |∫ x, f x ∂ν-∑ j, a j*∫ x, g j x ∂ν| ≤ ε := by
  have i1 (j) : Integrable (fun x => a j*g j x) ν :=
    (Integrable.of_bound (mg j).aestronglyMeasurable (D j) (.of_forall (hg j))).const_mul (a j)
  have i2 : Integrable f ν := .of_bound mf.aestronglyMeasurable C (.of_forall hf)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => i1 j, ← integral_sub i2 (integrable_finsetSum _ fun j _ => i1 j)]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => f x-∑ j, a j*g j x) (.of_forall h)

attribute [local irreducible] reg pencilMean in
/-- **The means of all tests are close** if those of each direction are. -/
theorem mixMean_close {k : ℕ} (Z : Γ → Noise) {κ : Fin k → ℝ} {X : Type*} {L : Filter X}
    {m m' : X → ℕ} {T : X → ℝ} {Δ : ∀ x, Γ → Fin k → Matrix (Fin (m x)) (Fin (m x)) ℂ}
    {Δ' : ∀ x, Γ → Fin k → Matrix (Fin (m' x)) (Fin (m' x)) ℂ}
    (h : ∀ r (G : (Fin k → ℝ) → ℝ), ContDiff ℝ ∞ G → HasCompactSupport G → Tendsto (fun x =>
      pencilMean (Z r) κ G (T x) (Δ x r)-pencilMean (Z r) κ G (T x) (Δ' x r)) L (𝓝 0))
    {F : (Γ × Fin k → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun x => mixMean Z κ F (T x) (Δ x)-mixMean Z κ F (T x) (Δ' x)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨J, _, a, G, hG, close⟩ := product_dense hF hs (by positivity : 0 < ε/4)
  choose C hC using fun j r => (hG j r).2.exists_bound_of_continuous (hG j r).1.continuous
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuous hF
  let P (j : J) (x : Γ × Fin k → ℝ) : ℝ := ∏ r, G j r fun i => x (r, i)
  have mP (j) : Measurable (P j) := Finset.measurable_prod _ fun r _ =>
    (hG j r).1.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (r, i))
  have bP (j) (x : Γ × Fin k → ℝ) : |P j x| ≤ ∏ r, C j r := by
    simp only [P]; rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hC j r _
  -- the mean of the sum of products
  have mean {m : ℕ} (T : ℝ) (Δ : Γ → Fin k → Matrix (Fin m) (Fin m) ℂ) :
      |mixMean Z κ F T Δ-∑ j, a j*∏ r, pencilMean (Z r) κ (G j r) T (Δ r)| ≤ ε/4 := by
    let R (N : ∀ r, Fin m × Fin m × Fin (Z r).c → ℝ) (q : Γ × Fin k) : ℝ :=
      reg (κ q.2) (Δ q.1 q.2+√T • (Z q.1).mat (N q.1))
    have mc : Measurable R := measurable_counts Z κ T Δ
    have := mean_near_sum (ν := Measure.pi fun r => std (Fin m × Fin m × Fin (Z r).c)) (f := fun N => F (R N))
      (g := fun j N => P j (R N)) (hF.measurable.comp mc) (fun j => (mP j).comp mc) (fun N => hC' (R N))
      (fun j N => bP j (R N)) a (fun N => close (R N))
    simp only [← mixMean_prod]
    exact this
  have bp (j r) {m : ℕ} (T : ℝ) (Δ : Fin k → Matrix (Fin m) (Fin m) ℂ) : |pencilMean (Z r) κ (G j r) T Δ| ≤ C j r :=
    pencilMean_bound (Z r) κ (hC j r) T Δ
  have lim : Tendsto (fun x => ∑ j, a j*∏ r, pencilMean (Z r) κ (G j r) (T x) (Δ x r)-
      ∑ j, a j*∏ r, pencilMean (Z r) κ (G j r) (T x) (Δ' x r)) L (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ => (prod_sub_small Finset.univ (fun r x => bp j r (T x) (Δ x r))
      (fun r x => bp j r (T x) (Δ' x r)) fun r => h r (G j r) (hG j r).1 (hG j r).2).const_mul (a j)
    simpa only [mul_zero, Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib] using this
  filter_upwards [Metric.tendsto_nhds.1 lim (ε/4) (by positivity)] with x hx
  rw [dist_zero_right, Real.norm_eq_abs] at hx ⊢
  have a := abs_le.1 (mean (T x) (Δ x))
  have b := abs_le.1 (mean (T x) (Δ' x))
  have c := abs_lt.1 hx
  rw [abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end SparseEdge.Assembly
