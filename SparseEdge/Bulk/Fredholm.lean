module

public import SparseEdge.Bulk.Kernel
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-! # Domination and passage to the plane Fredholm series -/

noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped Real ComplexConjugate
namespace SparseEdge.Bulk
open Eigen

variable {f g : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {k : ℕ}

theorem continuous_kernel : Continuous (Function.uncurry kernel) := by
  unfold Function.uncurry kernel weight
  fun_prop

theorem continuous_truncKernel (m : ℕ) : Continuous (Function.uncurry (truncKernel m)) := by
  unfold Function.uncurry truncKernel weight
  fun_prop

theorem continuous_corr (hK : Continuous (Function.uncurry K)) (k : ℕ) :
    Continuous (fun z : Fin k → ℂ => corr K z) := by
  apply Complex.continuous_re.comp
    (Continuous.matrix_det (A := fun z : Fin k → ℂ => Matrix.of fun i j => K (z i) (z j)) _)
  exact continuous_matrix fun i j => hK.comp (f := fun z : Fin k → ℂ => (z i, z j))
    ((continuous_apply i).prodMk (continuous_apply j))

theorem factor_continuous (hf : Continuous f) : Continuous (factor f) := by
  unfold factor
  fun_prop

theorem factor_integrable (tf : Test f) : Integrable (factor f) := by
  apply (factor_continuous tf.smooth.continuous).integrable_of_hasCompactSupport
  exact tf.compact.comp_left (g := fun r => Real.exp (-r) - 1) (by simp)

private def majorant (f : ℂ → ℝ) (z : Fin k → ℂ) :=
  (∏ i, ‖factor f (z i)‖) * (1 / π) ^ k

private theorem majorant_integrable (tf : Test f) (k : ℕ) :
    Integrable (fun z : Fin k → ℂ => majorant f z) := by
  exact (Integrable.fintype_prod (μ := fun _ : Fin k => volume)
    (f := fun _ z => ‖factor f z‖) (fun _ => (factor_integrable tf).norm)).mul_const _

private theorem majorant_integral (f : ℂ → ℝ) (k : ℕ) :
    (∫ z : Fin k → ℂ, majorant f z) = ((∫ z, ‖factor f z‖) * (1 / π)) ^ k := by
  unfold majorant
  rw [integral_mul_const, integral_fintype_prod_volume_eq_pow (fun z => ‖factor f z‖),
    Fintype.card_fin, mul_pow]

private theorem integrand_le (hg : ∀ z, ‖factor g z‖ ≤ ‖factor f z‖)
    (z : Fin k → ℂ) (hc : corr K z ∈ Set.Icc 0 ((1 / π) ^ k)) :
    ‖(∏ i, factor g (z i)) * corr K z‖ ≤ majorant f z := by
  rw [norm_mul, norm_prod, Real.norm_of_nonneg hc.1]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hg (z i)))
    hc.2 hc.1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem integrand_measurable (hg : Continuous g) (hK : Continuous (Function.uncurry K))
    (k : ℕ) : AEStronglyMeasurable
      (fun z : Fin k → ℂ => (∏ i, factor g (z i)) * corr K z) volume := by
  exact ((continuous_finsetProd _ fun i _ => (factor_continuous hg).comp (continuous_apply i)).mul
    (continuous_corr hK k)).aestronglyMeasurable

theorem trunc_integrable (m : ℕ) (tf : Test f) (k : ℕ) :
    Integrable (fun z : Fin k → ℂ => (∏ i, factor f (z i)) * corr (truncKernel m) z) :=
  (majorant_integrable tf k).mono'
    (integrand_measurable tf.smooth.continuous (continuous_truncKernel m) k)
    (.of_forall fun z => integrand_le (fun _ => le_rfl) z (truncCorr_bounds m z))

theorem kernel_integrable (tf : Test f) (k : ℕ) :
    Integrable (fun z : Fin k → ℂ => (∏ i, factor f (z i)) * corr kernel z) :=
  (majorant_integrable tf k).mono'
    (integrand_measurable tf.smooth.continuous continuous_kernel k)
    (.of_forall fun z => integrand_le (fun _ => le_rfl) z (corr_bounds z))

private theorem term_le (tf : Test f) (hg : ∀ z, ‖factor g z‖ ≤ ‖factor f z‖)
    (k : ℕ) (hc : ∀ z : Fin k → ℂ, corr K z ∈ Set.Icc 0 ((1 / π) ^ k)) :
    ‖term K g k‖ ≤ ((∫ z, ‖factor f z‖) * (1 / π)) ^ k / k.factorial := by
  rw [term, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _), ← majorant_integral]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (majorant_integrable tf k)
    (.of_forall fun z => integrand_le hg z (hc z))) (by positivity)

theorem summable_term (tf : Test f) : Summable (term kernel f) :=
  Summable.of_norm_bounded (NormedSpace.expSeries_div_summable ((∫ z, ‖factor f z‖) * (1 / π)))
    fun k => term_le tf (fun _ => le_rfl) k corr_bounds

/-- A single product majorant controls both the expansion in the rank and the
variation of the test. Apply dominated convergence first on tuples, then on ℕ. -/
private theorem series_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (tf : Test f) (A : ι → ℂ → ℂ → ℂ) (u : ι → ℂ → ℝ)
    (hA : ∀ n, Continuous (Function.uncurry (A n))) (hu : ∀ n, Continuous (u n))
    (hc : ∀ n k (z : Fin k → ℂ), corr (A n) z ∈ Set.Icc 0 ((1 / π) ^ k))
    (hb : ∀ᶠ n in l, ∀ z, ‖factor (u n) z‖ ≤ ‖factor f z‖)
    (hlim : ∀ k (z : Fin k → ℂ), Tendsto (fun n => corr (A n) z) l (𝓝 (corr kernel z)))
    (hgu : ∀ z, Tendsto (fun n => factor (u n) z) l (𝓝 (factor g z))) :
    Tendsto (fun n => ∑' k, term (A n) (u n) k) l (𝓝 (ginibre g)) := by
  refine tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_summable ((∫ z, ‖factor f z‖) * (1 / π))) ?_
    (hb.mono fun n hn k => term_le tf hn k (hc n k))
  intro k
  unfold term
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence (fun z : Fin k → ℂ => majorant f z)
    (.of_forall fun n => integrand_measurable (hu n) (hA n) k)
    (hb.mono fun n hn => .of_forall fun z => integrand_le hn z (hc n k z))
    (majorant_integrable tf k) (.of_forall fun z => ?_)
  exact (tendsto_finsetProd (f := fun i n => factor (u n) (z i)) Finset.univ
    (fun i _ => hgu (z i))).mul (hlim k z)

theorem term_trunc_zero {m : ℕ} (h : m < k) (f : ℂ → ℝ) :
    term (truncKernel m) f k = 0 := by
  simp [term, truncCorr_zero h]

theorem trunc_tendsto_of_test (tf : Test f) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1), term (truncKernel m) f k)
      atTop (𝓝 (ginibre f)) := by
  refine (series_tendsto (g := f) tf truncKernel (fun _ => f) continuous_truncKernel
    (fun _ => tf.smooth.continuous) (fun m _ => truncCorr_bounds m)
    (.of_forall fun _ _ => le_rfl) (fun _ => truncCorr_tendsto)
    (fun _ => tendsto_const_nhds)).congr' (.of_forall fun m => ?_)
  exact tsum_eq_sum fun k hk => term_trunc_zero (by simp at hk; omega) f

theorem trunc_tendsto (tf : Test f) (_hf : ∀ z, 0 ≤ f z) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1), term (truncKernel m) f k)
      atTop (𝓝 (ginibre f)) :=
  trunc_tendsto_of_test tf

@[simp] theorem term_zero (K : ℂ → ℂ → ℂ) (f : ℂ → ℝ) : term K f 0 = 1 := by
  rw [term, Measure.volume_pi_eq_dirac (fun i : Fin 0 => (0 : ℂ)), integral_dirac]
  simp [corr]

@[simp] theorem ginibre_zero : ginibre (fun _ => 0) = 1 := by
  unfold ginibre
  rw [tsum_eq_single 0, term_zero]
  intro k hk
  have hprod (z : Fin k → ℂ) : (∏ i, factor (fun _ => 0) (z i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hk⟩ : Fin k)) (by simp [factor])
  simp [term, hprod]

theorem ginibre_tendsto_zero (tf : Test f) (hf : ∀ z, 0 ≤ f z) :
    Tendsto (fun t : ℝ => ginibre (fun z => t * f z)) (𝓝[>] 0) (𝓝 1) := by
  rw [← ginibre_zero]
  refine series_tendsto tf (fun _ => kernel) (fun t z => t * f z)
    (fun _ => continuous_kernel) (fun _ => continuous_const.mul tf.smooth.continuous)
    (fun _ _ => corr_bounds) ?_ (fun _ _ => tendsto_const_nhds) ?_
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono
      nhdsWithin_le_nhds] with t ht ht' z
    have htz := mul_nonneg (show 0 < t from ht).le (hf z)
    unfold factor
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htz))), abs_of_nonpos (sub_nonpos.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z))))]
    exact neg_le_neg (sub_le_sub (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_of_le_one_left (hf z) ht'.le))) le_rfl)
  · intro z
    have h : Continuous (fun t : ℝ => factor (fun w => t * f w) z) := by
      unfold factor
      fun_prop
    simpa [factor] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

end SparseEdge.Bulk
