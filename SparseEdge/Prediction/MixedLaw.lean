module

public import SparseEdge.Prediction.Splits

@[expose] public section


/-! # The law of Gaussian copies depends only on their correlations

The copies Σ_k a_ik G_k of independent Gaussian matrices G_k are jointly Gaussian with mean zero, and the covariance of two
entries is a_i·a_j for equal entries and zero otherwise. So their joint law depends only on the scalar products of the rows
(`mixed_law`), and one copy with a unit row is a standard Gaussian matrix (`mixed_copy`). The copies √ρ G_0 + √(1-ρ) G_i
are the case of the rows `sharedRow ρ`. If the correlations are C_ij, the rows `closer s a` have the correlations
1 - s(1-C_ij), 0 ≤ s ≤ 1. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open Pencil Ginibre Resolvent MicroLaw

section rows
variable {ι K : Type*} [Fintype K] {a : ι → K → ℝ}

lemma rowCorr_abs (h : ∀ i, rowCorr a i i = 1) (i j : ι) : |rowCorr a i j| ≤ 1 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a i) (a j)
  simp only [rowCorr, ← pow_two] at h
  rw [h, h, one_mul] at this
  exact (sq_le_one_iff_abs_le_one _).1 this

open Classical in
/-- The rows of the copies with a common part of weight ρ. -/
def sharedRow (ρ : ℝ) (i : ι) (o : Option ι) : ℝ := o.elim √ρ fun j => if j = i then √(1-ρ) else 0

lemma sharedRow_corr {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i j : ι) :
    rowCorr (sharedRow ρ) i j = if i = j then 1 else ρ := by
  have : 0 ≤ 1-ρ := by linarith
  by_cases h : i = j
  · subst h; simp [rowCorr, sharedRow, Fintype.sum_option, h0, this]
  · simp [rowCorr, sharedRow, Fintype.sum_option, h0, h, Ne.symm h]

lemma copy_mixed [Fintype ι] {N : Noise} {m : ℕ} (ρ : ℝ) (i : ι) (g : Shared N ι m) :
    copy ρ i g = mixed (sharedRow ρ) i g := by
  classical
  simp only [copy, mixed, sharedRow, Fintype.sum_option, Option.elim, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The rows with a new common part of weight 1-s. -/
def closer (s : ℝ) (a : ι → K → ℝ) (i : ι) (o : Option K) : ℝ := o.elim √(1-s) fun k => √s*a i k

lemma closer_corr {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (a : ι → K → ℝ) (i j : ι) :
    rowCorr (closer s a) i j = 1-s*(1-rowCorr a i j) := by
  have e (k : K) : √s*a i k*(√s*a j k) = s*(a i k*a j k) := by
    linear_combination a i k*a j k*Real.mul_self_sqrt h0
  simp only [rowCorr, closer, Fintype.sum_option, Option.elim, e, ← Finset.mul_sum,
    Real.mul_self_sqrt (sub_nonneg.2 h1)]
  ring

end rows

variable {ι K K' : Type*} [Fintype K] [Fintype K'] {N : Noise} {m : ℕ}

lemma mixed_measurable (a : ι → K → ℝ) (i : ι) : Measurable (mixed (N := N) (m := m) a i) := by
  unfold mixed; fun_prop

private lemma std_dual (L : StrongDual ℝ ℝ) : charFunDual (gaussianReal 0 1) L = Complex.exp ((-(L 1)^2/2 : ℝ):ℂ) := by
  have e (v : ℝ) : L v = L 1*v := by simpa [mul_comm] using L.map_smul v 1
  have := charFun_gaussianReal (μ := 0) (v := 1) (L 1)
  rw [charFun_apply_real] at this
  rw [charFunDual_apply]
  rw [integral_congr_ae (.of_forall fun v => by rw [e, Complex.ofReal_mul]), this]
  congr 1; push_cast; ring

/-- The characteristic function of the copies. -/
private lemma mixed_dual [Fintype ι] [DecidableEq ι] (a : ι → K → ℝ) (L : StrongDual ℝ (ι → space N m)) :
    charFunDual ((partsLaw N K m).map fun g i => mixed a i g) L = Complex.exp ((-(∑ x, ∑ i, ∑ j,
      L (Pi.single i (Pi.single x 1))*L (Pi.single j (Pi.single x 1))*rowCorr a i j)/2 : ℝ):ℂ) := by
  classical
  let M : (K → space N m) →L[ℝ] ι → space N m :=
    .pi fun i => ∑ k, a i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => space N m) k
  have hM : (fun g i => mixed (N := N) (m := m) a i g) = M := by funext g i; simp [M, mixed]
  have coef (k : K) (x) : M (Pi.single k (Pi.single x 1)) = ∑ i, a i k • Pi.single i (Pi.single x 1) := by
    funext i y
    have l : M (Pi.single k (Pi.single x 1)) i y = a i k*(Pi.single x 1 : space N m) y := by
      simp only [M, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h]; simp) (by simp), Pi.single_eq_same]
    rw [l, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h.symm]) (by simp)]
    simp
  rw [hM, charFunDual_map, charFunDual_pi]
  simp only [charFunDual_pi, std_dual, ← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, coef, map_sum, map_smul, smul_eq_mul]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [rowCorr, Finset.mul_sum, pow_two, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The joint law of the copies depends only on the correlations.** -/
theorem mixed_law [Finite ι] {a : ι → K → ℝ} {a' : ι → K' → ℝ} (h : rowCorr a = rowCorr a') :
    (partsLaw N K m).map (fun g i => mixed a i g) = (partsLaw N K' m).map fun g i => mixed a' i g := by
  classical
  have := Fintype.ofFinite ι
  exact Measure.ext_of_charFunDual (funext fun L => by rw [mixed_dual, mixed_dual, h])

/-- The mean of a measurable function of the copies depends only on the correlations. -/
lemma mixed_integral [Finite ι] {a : ι → K → ℝ} {a' : ι → K' → ℝ} (h : rowCorr a = rowCorr a')
    {f : (ι → space N m) → ℝ} (hf : Measurable f) :
    ∫ g, f (fun i => mixed a i g) ∂partsLaw N K m = ∫ g, f (fun i => mixed a' i g) ∂partsLaw N K' m := by
  rw [← integral_map (φ := fun g i => mixed (N := N) (m := m) a i g)
      (Measurable.of_eval (mixed_measurable a)).aemeasurable hf.aestronglyMeasurable, mixed_law h,
    integral_map (Measurable.of_eval (mixed_measurable a')).aemeasurable hf.aestronglyMeasurable]

/-- **Each copy with a unit row is a standard Gaussian matrix.** -/
theorem mixed_copy {a : ι → K → ℝ} {i : ι} (h : m = 0 ∨ rowCorr a i i = 1) :
    MeasurePreserving (mixed (N := N) (m := m) a i) (partsLaw N K m) (distLaw N m) := by
  refine ⟨mixed_measurable a i, ?_⟩
  have : IsProbabilityMeasure ((partsLaw N K m).map (mixed (N := N) (m := m) a i)) :=
    (Measure.isProbabilityMeasure_map_iff (mixed_measurable a i).aemeasurable).2 inferInstance
  rcases h with rfl | h
  · exact Measure.ext fun s _ => by rcases Set.eq_empty_or_nonempty s with rfl | e; exacts [by simp, by simp [e.eq_univ]]
  have e := mixed_law (N := N) (m := m) (a := fun _ : Unit => a i) (a' := fun _ (_ : Unit) => 1)
    (by funext x y; simpa [rowCorr] using h)
  have e := congrArg (Measure.map fun x : Unit → space N m => x ()) e
  rw [Measure.map_map (measurable_pi_apply _) (Measurable.of_eval fun _ => mixed_measurable (fun _ : Unit => a i) ()),
    Measure.map_map (measurable_pi_apply _) (Measurable.of_eval fun _ => mixed_measurable _ _)] at e
  refine Eq.trans e ?_
  have : ((fun x : Unit → space N m => x ()) ∘ fun g i => mixed (fun _ (_ : Unit) => (1:ℝ)) i g) = fun g => g () := by
    funext g; simp [mixed]
  rw [this]
  exact (measurePreserving_eval (fun _ : Unit => distLaw N m) ()).map_eq

/-! ### Means of counts -/

variable {I : Type}

/-- The Ginibre pencils of size m are the families Δ_q + √T G_i at T = √m. -/
lemma canonicalMixed_eq (N : Noise) (κ : I → ℝ) (F : (ι × I → ℝ) → ℝ) (hm : 0 < m) (a : ι → K → ℝ) (w : I → ℂ) :
    canonicalMixed N κ F m a w = mixedMean N κ F √(m:ℝ) a (slopeLevels 1 √(m:ℝ) 0 m w) := by
  have T0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  exact integral_congr_ae (.of_forall fun g => congrArg F (funext fun q => congrArg (reg (κ q.2))
    (slope_pencil N 1 T0 (by simpa using T0) m (fun _ : Unit => w q.2) () _)))

end SparseEdge.Prediction
