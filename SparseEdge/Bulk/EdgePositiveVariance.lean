module

public import SparseEdge.Bulk.EdgePositiveProduct

@[expose] public section


open MeasureTheory Finset
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

variable {m : ℕ}

def rho (m : ℕ) (x : ℂ) := (truncKernel m x x).re

lemma rho_nonneg (m : ℕ) (x : ℂ) : 0 ≤ rho m x := by
  simpa [corr,Matrix.det_fin_one,rho] using (truncCorr_bounds m (fun _ : Fin 1 => x)).1

lemma pair_le (m : ℕ) (z : Fin 2 → ℂ) :
    corr (truncKernel m) z ≤ rho m (z 0) * rho m (z 1) := by
  have sym (x y : ℂ) : truncKernel m x y = conj (truncKernel m y x) := by
    simp only [truncKernel_eq_sum,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
  have im (x : ℂ) : (truncKernel m x x).im = 0 := by
    have h := congrArg Complex.im (sym x x)
    rw [Complex.conj_im] at h; linarith
  simp only [corr, Matrix.det_fin_two,Matrix.of_apply,rho]
  rw [sym (z 1) (z 0),Complex.mul_conj',Complex.sub_re,Complex.mul_re,im,zero_mul,
    sub_zero,← Complex.ofReal_pow,Complex.ofReal_re]
  exact sub_le_self _ (sq_nonneg _)

lemma singles (x : Fin m → ℝ) :
    (∑ e : Fin 1 ↪ Fin m, x (e 0)) = ∑ i, x i := by
  refine sum_bij (fun e _ => e 0) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e _ d _ h
    apply Function.Embedding.ext; intro i; fin_cases i; exact h
  · intro i _
    exact ⟨⟨fun _ => i,Function.injective_of_subsingleton _⟩,mem_univ _,rfl⟩

lemma pairs (x : Fin m → ℝ) :
    (∑ e : Fin 2 ↪ Fin m, x (e 0) * x (e 1)) =
      (∑ i, x i)^2 - ∑ i, (x i)^2 := by
  let S := (univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
  have e : (∑ e : Fin 2 ↪ Fin m, x (e 0) * x (e 1)) = ∑ p ∈ S, x p.1*x p.2 := by
    refine sum_bij (fun e _ => (e 0,e 1)) (fun e _ => mem_filter.mpr
      ⟨mem_univ _,e.injective.ne (by decide)⟩) ?_ ?_ (fun _ _ => rfl)
    · intro e _ d _ h
      apply Function.Embedding.ext; intro i; fin_cases i
      · exact congrArg Prod.fst h
      exact congrArg Prod.snd h
    · rintro ⟨i,j⟩ h
      have hij : i ≠ j := (mem_filter.mp h).2
      exact ⟨⟨![i,j], by intro a b; fin_cases a <;> fin_cases b <;> simp [hij,hij.symm]⟩,mem_univ _,rfl⟩
  rw [e,eq_sub_iff_add_eq]
  have diag : (∑ i, x i ^ 2) = ∑ p ∈ (univ : Finset (Fin m × Fin m)).filter
      (fun p => ¬ p.1 ≠ p.2), x p.1*x p.2 := by
    refine sum_bij (fun i _ => (i,i)) (by simp) (by simp) ?_ (by simp [sq])
    rintro ⟨i,j⟩ h
    have h' : i = j := not_not.mp (mem_filter.mp h).2
    subst j; exact ⟨i,mem_univ _,rfl⟩
  rw [diag,show S = _ from rfl,sum_filter_add_sum_filter_not,Fintype.sum_prod_type,sq,sum_mul_sum]

def mean (m : ℕ) (f : ℂ → ℝ) := ∫ z, f z * rho m z

lemma first (m : ℕ) {f : ℂ → ℝ} (hf : Continuous f)
    (hi : Integrable (fun z => f z * rho m z)) :
    Integrable (fun z => ∑ i, f (z i)) (ensemble m) ∧
    (∫ z, ∑ i, f (z i) ∂ensemble m) = mean m f := by
  have I := Integrable.fintype_prod (μ := fun _ : Fin 1 => volume)
    (f := fun _ z => f z * rho m z) (fun _ => hi)
  have e := integral_fintype_prod_volume_eq_pow (ι := Fin 1) (fun z => f z * rho m z)
  simp only [Fin.prod_univ_one,Fintype.card_fin,pow_one] at I e
  have h := ensemble_ordered m (k := 1) (g := fun z => f (z 0)) (hf.comp (continuous_apply 0))
    (by simpa only [corr,Matrix.det_fin_one,Matrix.of_apply,rho] using! I)
  simp only [Function.comp_apply,corr,Matrix.det_fin_one,Matrix.of_apply] at h
  have s (z : Fin m → ℂ) := singles (fun i => f (z i))
  simp only [s] at h
  exact ⟨h.1,h.2.trans e⟩

private lemma center {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {a b : ℝ} (ix : Integrable X μ) (iy : Integrable Y μ)
    (ip : Integrable (fun z => X z ^ 2 - Y z) μ)
    (ex : (∫ z, X z ∂μ) = a) (ey : (∫ z, Y z ∂μ) = b)
    (ep : (∫ z, X z ^ 2 - Y z ∂μ) ≤ a^2) :
    (∫ z, (X z - a)^2 ∂μ) ≤ b ∧ Integrable (fun z => (X z - a)^2) μ := by
  have e : (fun z => (X z - a)^2) = fun z => (X z^2 - Y z) + Y z - (2*a)*X z + a^2 := by
    funext z; ring
  have ia := ip.add iy
  have ib := ia.sub (ix.const_mul (2*a))
  rw [e]
  refine ⟨?_,ib.add (integrable_const _)⟩
  rw [integral_add (f := fun z => (X z^2 - Y z) + Y z - (2*a)*X z) ib (integrable_const _),
    integral_sub (f := fun z => (X z^2 - Y z) + Y z) ia (ix.const_mul _),
    integral_add ip iy,integral_const_mul,integral_const,probReal_univ,one_smul,ex,ey]
  linarith

set_option maxHeartbeats 350000 in
theorem variance_bound (m : ℕ) {f : ℂ → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    (hi : Integrable (fun z => f z * rho m z))
    (hi2 : Integrable (fun z => (f z)^2 * rho m z)) :
    (∫ z, ((∑ i, f (z i)) - mean m f)^2 ∂ensemble m) ≤ mean m (fun z => (f z)^2) ∧
    Integrable (fun z => ((∑ i, f (z i)) - mean m f)^2) (ensemble m) := by
  let g (z : Fin 2 → ℂ) := f (z 0)*f (z 1)
  let H (z : Fin 2 → ℂ) := ∏ i, (f (z i) * rho m (z i))
  have ih : Integrable H := Integrable.fintype_prod (μ := fun _ : Fin 2 => volume)
    (f := fun _ z => f z * rho m z) (fun _ => hi)
  have cg : Continuous g := (hf.comp (continuous_apply 0)).mul (hf.comp (continuous_apply 1))
  have gp (z) : 0 ≤ g z := mul_nonneg (hp _) (hp _)
  have b (z) : g z * corr (truncKernel m) z ≤ H z := by
    unfold H; rw [Fin.prod_univ_two,mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (pair_le m z) (gp z)
  have ig : Integrable (fun z => g z * corr (truncKernel m) z) := by
    refine ih.mono' (cg.mul (continuous_corr (continuous_truncKernel m) 2)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gp z) (truncCorr_bounds m z).1)]
    exact b z
  have ip := ensemble_ordered m cg ig
  have s (z : Fin m → ℂ) := pairs (fun i => f (z i))
  simp only [g,Function.comp_apply,s] at ip
  obtain ⟨i1,e1⟩ := first m hf hi
  obtain ⟨i2,e2⟩ := first m (f := fun z => f z ^ 2) (hf.pow 2) hi2
  apply center i1 i2 ip.1 e1 e2
  refine ip.2.trans_le ((integral_mono ig ih b).trans_eq ?_)
  unfold H mean
  rw [integral_fintype_prod_volume_eq_pow (fun z => f z * rho m z),Fintype.card_fin]
end SparseEdge.Bulk.EdgePositive
