module

public import SparseEdge.Further.EdgePoisson
public import SparseEdge.Bulk.GaussianLaw

@[expose] public section


/-! # First moments of compactly supported statistics at the circular edge -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Further.Edge
open Bulk Bulk.EdgePositive MicroLaw Eigen Assembly Limit

abbrev Q := (edgeLaw complexNoise : Measure Configuration)
def shift (f : ℂ → ℝ) (m : ℕ) (w : ℂ) := f (w-√m)
def X (f : ℂ → ℝ) (m : ℕ) (z : Fin m → ℂ) := ∑ i, shift f m (z i)
def Y (f : ℂ → ℝ) (x : Configuration) := ∫ z, f z ∂points x

lemma shifted {f : ℂ → ℝ} (tf : Test f) (m : ℕ) : Test (shift f m) := by
  unfold shift
  simpa [sub_eq_add_neg] using tf.affine one_ne_zero (-(√m:ℂ))

lemma clipped {f : ℂ → ℝ} (tf : Test f) (F : ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ F x) :
    Tendsto (fun m => ∫ z, F (X f m z) ∂ensemble m) atTop (𝓝 (∫ x, F (Y f x) ∂Q)) := by
  have h := (edge_process (N := complexNoise) (.inl rfl) (f := fun _ : Fin 1 => f)
    (fun _ => tf)).continuous_comp (continuous_apply 0)
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto F
  simp only [ProbabilityMeasure.coe_mk] at t
  rw [integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [integral_map (h.forall_aemeasurable m) F.continuous.aestronglyMeasurable]
  have s : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < m)).ne'
  have e (g : Fin m × Fin m × Fin complexNoise.c → ℝ) :
      statistic f (ginibrePoints complexNoise g) =
      statistic (shift f m) (eigenvalues (complexNoise.mat g)) := by
    have p := eigenvalues_affine (inv_ne_zero s) 0 (complexNoise.mat g)
    rw [zero_smul,add_zero] at p
    rw [ginibrePoints,Complex.ofReal_inv,p,statistic_map,statistic_map]
    congr 1
    funext x
    simp only [shift]
    congr 1; field_simp; ring
  have mp := measurePreserving_complexNoise_mat (Fin m) (Fin m)
  have u := F.continuous.measurable.comp (measurable_matrixGinibre_statistic m _ (shifted tf m))
  have v := F.continuous.measurable.comp (measurable_ensemble_statistic m _ (shifted tf m))
  have q := lintegral_matrixGinibrePoints m
    (F := fun Z => ENNReal.ofReal (F (statistic (shift f m) Z))) v.ennreal_ofReal
  have r := congrArg ENNReal.toReal q
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hp _) u.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hp _) v.aestronglyMeasurable] at r
  change (∫ g, F (statistic f (ginibrePoints complexNoise g)) ∂std _) = _
  simp only [e]
  change (∫ g, F (statistic (shift f m) (matrixGinibrePoints m (complexNoise.mat g))) ∂std _) = _
  have l := integral_map (μ := std _) mp.measurable.aemeasurable u.aestronglyMeasurable
  rw [mp.map_eq] at l
  refine l.symm.trans ?_
  simpa only [Function.comp_def,statistic_ensemblePoints,X] using r

lemma rho_le (m : ℕ) (z : ℂ) : rho m z ≤ 1/π := by
  simpa [rho,Bulk.corr,Matrix.det_fin_one] using (truncCorr_bounds m (fun _ : Fin 1 => z)).2

lemma crho (m : ℕ) : Continuous (rho m) :=
  by unfold rho; simpa [Function.comp_def,Function.uncurry] using
    Complex.continuous_re.comp ((continuous_truncKernel m).comp
      (show Continuous (fun z : ℂ => (z,z)) by fun_prop))

lemma int_rho {f : ℂ → ℝ} (tf : Test f) (m : ℕ) :
    Integrable (fun z => f z * rho m z) :=
  (tf.smooth.continuous.mul (crho m)).integrable_of_hasCompactSupport tf.compact.mul_right

def goal (f : ℂ → ℝ) := ∫ z, f z * (edgeDensity 1 z).toReal

lemma mean_limit {f : ℂ → ℝ} (tf : Test f) :
    Tendsto (fun m => mean m (shift f m)) atTop (𝓝 (goal f)) := by
  have t : Tendsto (fun m : ℕ => ∫ z, f z * rho m (z+√m)) atTop (𝓝 (goal f)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖*(1/π))
      (fun m => (tf.smooth.continuous.mul ((crho m).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      ((tf.smooth.continuous.integrable_of_hasCompactSupport tf.compact).norm.mul_const _)
      (fun m => .of_forall fun z => ?_) (.of_forall fun z => (profile z).const_mul _)
    rw [norm_mul,Real.norm_of_nonneg (rho_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (rho_le _ _) (norm_nonneg _)
  refine t.congr fun m => ?_
  unfold EdgePositive.mean
  rw [← integral_add_right_eq_self (fun z => shift f m z * rho m z) (√m : ℂ)]
  simp [shift]

def cap (k : ℕ) : ℝ →ᵇ ℝ :=
  ⟨⟨fun x => min (max x 0) k,by fun_prop⟩,k,by
    intro x y
    simp only [Real.dist_eq,abs_le]
    constructor <;> grind [Nat.cast_nonneg]⟩

lemma cap_pos (k : ℕ) (x : ℝ) : 0 ≤ cap k x :=
  le_min (le_max_right _ _) (Nat.cast_nonneg _)

lemma cap_limit {f : ℂ → ℝ} (tf : Test f) (hf : ∀ z, 0 ≤ f z) :
    Tendsto (fun k => ∫ x, cap k (Y f x) ∂Q) atTop (𝓝 (goal f)) := by
  let g := fun z => f z ^ 2
  have tg : Test g := ⟨tf.smooth.pow 2, by simpa [g,sq] using
    (show HasCompactSupport (fun z => f z*f z) from tf.compact.mul_right)⟩
  have a := mean_limit tf
  have b := mean_limit tg
  have l : Tendsto (fun k : ℕ => goal f - 4/k * goal g) atTop (𝓝 (goal f)) := by
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop (4:ℝ)).mul_const (goal g)).const_sub (goal f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*goal f),
      eventually_gt_atTop 0] with k hk kp
    refine le_of_tendsto_of_tendsto (a.sub (b.const_mul ((4:ℝ)/k))) (clipped tf _ (cap_pos k)) ?_
    filter_upwards [a.eventually (gt_mem_nhds (show goal f < (k:ℝ)/2 by linarith))] with m hm

    have t := shifted tf m
    have v := variance_bound m t.smooth.continuous (fun _ => hf _) (int_rho t m)
      (int_rho (shifted tg m) m)
    obtain ⟨i,e⟩ := first m t.smooth.continuous (int_rho t m)
    have p : (0:ℝ) < k := by positivity
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left v.1 (show (0:ℝ) ≤ 4/k by positivity)) _) ?_
    nth_rw 1 [← e]
    rw [← integral_const_mul,← integral_sub i (v.2.const_mul _)]
    have mc : Measurable (X f m) := Finset.measurable_sum _ fun i _ =>
      t.smooth.continuous.measurable.comp (measurable_pi_apply i)
    refine integral_mono (i.sub (v.2.const_mul _))
      ((cap k).integrable (μ := (ensemble m).map (X f m)) |>.comp_measurable mc) fun z => ?_
    change X f m z - 4/k * (X f m z - mean m (shift f m))^2 ≤ min (max (X f m z) 0) k
    refine le_min ((sub_le_self _ (by positivity)).trans (le_max_left _ _)) ?_
    rw [div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ p]
    by_cases hx : X f m z ≤ k
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) p.le).trans (by positivity)
    nlinarith [sq_nonneg (X f m z - k),mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (sub_nonneg.mpr hm.le)]
  · refine .of_forall fun k => le_of_tendsto_of_tendsto (clipped tf _ (cap_pos k)) a (.of_forall fun m => ?_)

    have t := shifted tf m
    obtain ⟨i,e⟩ := first m t.smooth.continuous (int_rho t m)
    beta_reduce
    have mc : Measurable (X f m) := Finset.measurable_sum _ fun i _ =>
      t.smooth.continuous.measurable.comp (measurable_pi_apply i)
    rw [← e]
    refine integral_mono ((cap k).integrable (μ := (ensemble m).map (X f m)) |>.comp_measurable mc) i fun z => ?_
    exact (min_le_left _ _).trans (max_le le_rfl (Finset.sum_nonneg fun _ _ => hf _))

end SparseEdge.Further.Edge
