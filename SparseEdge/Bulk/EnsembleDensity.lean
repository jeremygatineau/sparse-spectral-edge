module

public import SparseEdge.Bulk.ProjectionGinibre

@[expose] public section


/-! # The labelled finite Ginibre ensemble and its coordinate marginals -/

noncomputable section
open MeasureTheory
namespace SparseEdge.Bulk
open Assembly Eigen

/-- Probability density on labelled points, with respect to product area. -/
def ensembleDensity (m : ℕ) (z : Fin m → ℂ) : ℝ :=
  corr (truncKernel m) z / (m.factorial : ℝ)

theorem ensembleDensity_nonneg (m : ℕ) (z : Fin m → ℂ) : 0 ≤ ensembleDensity m z :=
  div_nonneg (truncCorr_bounds m z).1 (by positivity)

theorem continuous_ensembleDensity (m : ℕ) : Continuous (ensembleDensity m) :=
  (continuous_corr (continuous_truncKernel m) m).div_const _

theorem ensembleDensity_mass (m : ℕ) :
    Integrable (ensembleDensity m) ∧ (∫ z, ensembleDensity m z) = 1 :=
  ⟨(truncCorr_mass m).1.div_const _, truncCorr_normalized m⟩

def ensemble (m : ℕ) : Measure (Fin m → ℂ) :=
  volume.withDensity fun z => ENNReal.ofReal (ensembleDensity m z)

instance (m : ℕ) : IsProbabilityMeasure (ensemble m) where
  measure_univ := by
    rw [ensemble, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ensembleDensity_mass m).1
        (.of_forall (ensembleDensity_nonneg m)), (ensembleDensity_mass m).2, ENNReal.ofReal_one]

def ensemblePoints (m : ℕ) (z : Fin m → ℂ) : Multiset ℂ := Finset.univ.val.map z

@[simp] theorem card_ensemblePoints (m : ℕ) (z : Fin m → ℂ) :
    (ensemblePoints m z).card = m := by simp [ensemblePoints]

theorem statistic_ensemblePoints (m : ℕ) (z : Fin m → ℂ) (f : ℂ → ℝ) :
    statistic f (ensemblePoints m z) = ∑ i, f (z i) := by
  rw [statistic, ensemblePoints, Multiset.map_map, Finset.sum_map_val]
  rfl

theorem measurable_ensemble_statistic (m : ℕ) (f : ℂ → ℝ) (tf : Test f) :
    Measurable fun z => statistic f (ensemblePoints m z) := by
  simp_rw [statistic_ensemblePoints]
  exact (continuous_finsetSum _ fun i _ => tf.smooth.continuous.comp (continuous_apply i)).measurable

theorem integral_ensemble {m : ℕ} (g : (Fin m → ℂ) → ℝ) :
    (∫ z, g z ∂ensemble m) = (∫ z, g z * corr (truncKernel m) z) / (m.factorial : ℝ) := by
  rw [ensemble, integral_withDensity_eq_integral_toReal_smul
    (continuous_ensembleDensity m).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ensembleDensity_nonneg m z), smul_eq_mul,
    ensembleDensity, mul_comm, mul_div_assoc]

theorem integrable_ensemble {m : ℕ} {g : (Fin m → ℂ) → ℝ}
    (hg : Integrable fun z => g z * corr (truncKernel m) z) :
    Integrable g (ensemble m) := by
  rw [ensemble, integrable_withDensity_iff_integrable_smul'
    (continuous_ensembleDensity m).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hg.div_const (m.factorial : ℝ)).congr (.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ensembleDensity_nonneg m z), smul_eq_mul, ensembleDensity]
  ring

theorem corr_perm {m : ℕ} (K : ℂ → ℂ → ℂ) (z : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    corr K (z ∘ σ) = corr K z :=
  congrArg Complex.re (Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => K (z i) (z j)))

private theorem preserving_append {n k : ℕ} :
    MeasurePreserving (fun p : (Fin n → ℂ) × (Fin k → ℂ) => Fin.append p.1 p.2) := by
  have mp := (volume_preserving_arrowCongr' (@finSumFinEquiv n k) (MeasurableEquiv.refl ℂ)
    (MeasurePreserving.id volume)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => ℂ))
  convert mp using 1
  funext p i
  obtain ⟨j, rfl⟩ := (@finSumFinEquiv n k).surjective i
  change Fin.append p.1 p.2 (finSumFinEquiv j) =
    Sum.elim p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv j))
  rw [Equiv.symm_apply_apply]
  cases j <;> simp

/-- Every ordered choice of coordinates has the same marginal. We require
integrability only against the smaller, unnormalized correlation. -/
theorem ensemble_marginal {m k : ℕ} (e : Fin k ↪ Fin m) {g : (Fin k → ℂ) → ℝ}
    (hc : Continuous g) (hi : Integrable fun z => g z * corr (truncKernel m) z) :
    Integrable (fun z => g (z ∘ e)) (ensemble m) ∧
    (∫ z, g (z ∘ e) ∂ensemble m) =
      ((m-k).factorial : ℝ) * (∫ z, g z * corr (truncKernel m) z) / (m.factorial : ℝ) := by
  have hk : k ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let K := truncKernel (n+k)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.natAdd n) e
    (Fin.natAdd_injective k n) e.injective
  let T := fun p : (Fin n → ℂ) × (Fin k → ℂ) => Fin.append p.1 p.2 ∘ σ.symm
  have mp : MeasurePreserving T :=
    (volume_preserving_arrowCongr' σ (MeasurableEquiv.refl ℂ)
      (MeasurePreserving.id volume)).comp preserving_append
  let G := fun z : Fin (n+k) → ℂ => g (z ∘ e) * corr K z
  have cG : Continuous G := (hc.comp (continuous_pi fun i => continuous_apply (e i))).mul
    (continuous_corr (continuous_truncKernel _) _)
  let F := fun p : (Fin n → ℂ) × (Fin k → ℂ) => g p.2 * corr K (Fin.append p.1 p.2)
  have eq : G ∘ T = F := by
    funext p
    have he : T p ∘ e = p.2 := by
      funext i
      simp only [T, Function.comp_apply, ← hσ i, Equiv.symm_apply_apply, Fin.append_right]
    change g (T p ∘ e) * corr K (T p) = _
    rw [he, corr_perm K (Fin.append p.1 p.2) σ.symm]
  have marg := truncCorr_marginal (rfl : n+k = n+k)
  have inner (z : Fin k → ℂ) : (∫ y : Fin n → ℂ, F (y,z)) =
      (n.factorial : ℝ) * (g z * corr K z) := by
    dsimp only [F, K]
    rw [integral_const_mul, (marg z).2]
    ring
  have mf : AEStronglyMeasurable F volume := by
    rw [← eq]
    exact (cG.measurable.comp mp.measurable).aestronglyMeasurable
  have iF : Integrable F := by
    refine (integrable_prod_iff' mf).2 ⟨.of_forall fun z => (marg z).1.const_mul (g z), ?_⟩
    have normint (z : Fin k → ℂ) : (∫ y : Fin n → ℂ, ‖F (y,z)‖) =
        (n.factorial : ℝ) * ‖g z * corr K z‖ := by
      simp only [F, K, norm_mul, Real.norm_of_nonneg (truncCorr_bounds _ _).1]
      rw [integral_const_mul, (marg z).2]
      ring
    simp_rw [normint]
    exact hi.norm.const_mul _
  have iG : Integrable G := (mp.integrable_comp cG.aestronglyMeasurable).mp (eq.symm ▸ iF)
  refine ⟨integrable_ensemble iG, ?_⟩
  rw [integral_ensemble, Nat.add_sub_cancel_right]
  congr 1
  change (∫ z, G z) = _
  calc
    _ = ∫ p, (G ∘ T) p := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable cG.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [eq]
      refine (integral_prod_symm F iF).trans ?_
      simp_rw [inner, integral_const_mul]
      rfl

end SparseEdge.Bulk
