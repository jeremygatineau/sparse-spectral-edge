module

public import SparseEdge.Bulk.EdgeSimpleDisk

@[expose] public section


/-! # Conditional lower tails for Ginibre diagonal overlaps -/

open MeasureTheory Finset
open scoped Real ComplexConjugate ENNReal
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

lemma moment (k : ℕ) : (∫ z, (‖z‖ ^ 2)^k ∂circular) = k.factorial := by
  rw [circular, integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := integral_gaussian_moment k k
  simp only [ite_true,mul_assoc,← mul_pow,Complex.mul_conj'] at h
  push_cast
  exact h

def invFactor (t : ℝ) (z : ℂ) := (1 + t * ‖z‖^2)⁻¹

lemma invInt {t : ℝ} (ht : 0 ≤ t) : Integrable (invFactor t) circular := by
  refine .of_bound (by unfold invFactor; fun_prop) 1 (.of_forall fun z => ?_)
  unfold invFactor
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp [mul_nonneg ht (sq_nonneg ‖z‖)])

lemma inverse_step {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, invFactor t z ∂circular) ≤ Real.exp (-(t - 2*t^2)) := by
  have i (k : ℕ) : Integrable (fun z : ℂ => (‖z‖ ^ 2)^k) circular :=
    .of_integral_ne_zero ((moment k).trans_ne (by positivity))
  have i1 := (integrable_const (μ := circular) (1:ℝ)).sub ((i 1).const_mul t)
  have i2 := (i 2).const_mul (t^2)
  refine (integral_mono (invInt ht) (i1.add i2) ?_).trans ?_
  · intro z
    simp only [Pi.add_apply,Pi.sub_apply,pow_one,invFactor]
    rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (t * ‖z‖^2)^3 by positivity]
  rw [integral_add' i1 i2,integral_sub' (integrable_const _) ((i 1).const_mul _),
    integral_const, integral_const_mul,integral_const_mul,moment,moment]
  norm_num [Nat.factorial]
  linarith [Real.add_one_le_exp (2*t^2-t)]

variable {m : ℕ}

def product (z : Fin m → ℂ) (i : Fin m) (g : Fin m → ℂ) :=
  ∏ j, (1 + (‖z j - z i‖^2)⁻¹ * ‖g j‖^2)

/-- The product law of Bourgade–Dubach, arXiv 1801.01219v2, Theorem 2.2, in
unscaled coordinates. The unused i-th factor equals one. Only the individual
marginals are specified. `Overlap.disintegration` proves it. -/
def BourgadeDubach (z : Fin m → ℂ) (P : Measure (Fin m → ℝ)) : Prop :=
  ∀ i, P.map (fun o => o i) = (gaussVec (Fin m)).map (product z i)

lemma product_pos (z : Fin m → ℂ) (i : Fin m) (g : Fin m → ℂ) :
    0 < product z i g := prod_pos fun _ _ => by positivity

lemma product_inverse (z : Fin m → ℂ) (i : Fin m) (w : Fin m → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hi : w i = 0)
    (hb : ∀ j, j ≠ i → w j ≤ (‖z j - z i‖^2)⁻¹) :
    (∫ g, (product z i g)⁻¹ ∂gaussVec (Fin m)) ≤
      Real.exp (-(∑ j, (w j - 2*(w j)^2))) := by
  have hn (j) : 0 ≤ (‖z j - z i‖^2)⁻¹ := by positivity
  have h (j) : w j ≤ (‖z j - z i‖^2)⁻¹ := by
    by_cases e : j = i
    · rw [e,hi]; exact hn _
    exact hb _ e
  simp only [product,← Finset.prod_inv_distrib]
  have ig (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) :
      Integrable (fun g => ∏ j, invFactor (u j) (g j)) (gaussVec (Fin m)) :=
    Integrable.fintype_prod (f := fun j => invFactor (u j)) fun j => invInt (hu j)
  refine (integral_mono (ig _ hn) (ig w hw) ?_).trans ?_
  · intro g
    exact prod_le_prod₀ (fun j _ => by unfold invFactor; positivity) fun j _ =>
      inv_anti₀ (by have := hw j; positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)) _)
  rw [integral_fintype_prod_eq_prod (fun j => invFactor (w j)),← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun j _ => integral_nonneg fun z => by have := hw j; unfold invFactor; positivity)
    fun j _ => inverse_step (hw j)

def coeff (a : ℂ) (M : ℝ) (v : ℂ) := ((‖v-a‖ + M + 2)^2)⁻¹

def score (a : ℂ) (M : ℝ) (v : ℂ) := coeff a M v - 2*(coeff a M v)^2

lemma conditional {z : Fin m → ℂ} (hz : Function.Injective z) {P : Measure (Fin m → ℝ)}
    (bd : BourgadeDubach z P) (a : ℂ) {M : ℝ} (hM : 0 ≤ M) (i : Fin m)
    (hi : ‖z i - a‖ ≤ M) {δ : ℝ} (hd : 0 ≤ δ) :
    P.real {o | o i < δ} ≤ δ * Real.exp (1 - ∑ j, score a M (z j)) := by
  let w (j : Fin m) := if j = i then 0 else coeff a M (z j)
  have hw (j) : 0 ≤ w j := by unfold w coeff; split <;> positivity
  have hb (j) (hj : j ≠ i) : w j ≤ (‖z j - z i‖^2)⁻¹ := by
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hj))
    rw [show w j = coeff a M (z j) by simp [w,hj],coeff]
    apply inv_anti₀ (by positivity)
    gcongr
    linarith [norm_sub_le_norm_sub_add_norm_sub (z j) a (z i),norm_sub_rev a (z i)]
  have h := product_inverse z i w hw (by simp [w]) hb
  have e : (∑ j, (w j - 2*(w j)^2)) = (∑ j, score a M (z j)) - score a M (z i) := by
    rw [← sum_erase_eq_sub (mem_univ i),← add_sum_erase _ _ (mem_univ i)]
    simp only [w,↓reduceIte,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
      mul_zero,sub_zero,zero_add]
    exact sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj,score]
  rw [e] at h
  have c : score a M (z i) ≤ 1 := by unfold score; nlinarith [sq_nonneg (coeff a M (z i) - 1/4)]
  have mp : Measurable (product z i) := by unfold product; fun_prop
  have eq := congrArg (fun μ : Measure ℝ => μ (Set.Iio δ)) (bd i)
  simp only [Measure.map_apply (measurable_pi_apply i) measurableSet_Iio,
    Measure.map_apply mp measurableSet_Iio] at eq
  rw [measureReal_def,show P {o | o i < δ} = _ from eq,← measureReal_def,
    ← integral_indicator_one (mp measurableSet_Iio)]
  have ig : Integrable (fun g => (product z i g)⁻¹) (gaussVec (Fin m)) := by
    refine .of_bound mp.inv.aestronglyMeasurable 1 (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (product_pos z i g).le)]
    exact inv_le_one_of_one_le₀ (one_le_prod₀ fun j _ => le_add_of_nonneg_right (by positivity))
  refine (integral_mono ((integrable_const _).indicator (mp measurableSet_Iio)) (ig.const_mul δ) ?_).trans ?_
  · intro g
    have hp := product_pos z i g
    by_cases hg : product z i g < δ
    · rw [Set.indicator_of_mem hg]; change 1 ≤ δ * (product z i g)⁻¹; rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]
      exact hg.le
    rw [Set.indicator_of_notMem hg]
    exact mul_nonneg hd (inv_nonneg.mpr hp.le)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (Real.exp_le_exp.mpr (by linarith))) hd

/-- No joint independence assumption on the diagonal marks is needed. -/
theorem conditional_window {z : Fin m → ℂ} (hz : Function.Injective z)
    {P : Measure (Fin m → ℝ)} [IsProbabilityMeasure P] (bd : BourgadeDubach z P)
    (a : ℂ) {M : ℝ} (hM : 0 ≤ M) {δ : ℝ} (hd : 0 ≤ δ)
    {L C : ℝ} (hl : 0 < L) (hs : Real.log L - C ≤ ∑ j, score a M (z j)) :
    P.real {o | ∃ i, ‖z i - a‖ ≤ M ∧ o i < δ*L} ≤
      (#{i | ‖z i - a‖ ≤ M} : ℝ) * (δ * Real.exp (1+C)) := by
  let S := univ.filter fun i => ‖z i - a‖ ≤ M
  have sub : {o : Fin m → ℝ | ∃ i, ‖z i - a‖ ≤ M ∧ o i < δ*L} ⊆
      ⋃ i ∈ S, {o | o i < δ*L} := by
    rintro o ⟨i,hi,ho⟩
    exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,ho⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun i hi => ?_).trans_eq (nsmul_eq_mul _ _)
  refine (conditional hz bd a hM i (mem_filter.mp hi).2 (mul_nonneg hd hl.le)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  conv_lhs => lhs; rw [← Real.exp_log hl]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end SparseEdge.Bulk.EdgePositive
