module

public import SparseEdge.Assembly.Model
public import SparseEdge.Rate.Ginibre

@[expose] public section


/-! # The truncated radius

The variable p_n of the model is P_n, truncated at the level M_n = `cutoff`. Since (P_n, S) converges in law to a Gaussian
pair in which the first variable has variance 1/(d-1), we have lim_n E min(P_n², K²) ≤ 1/(d-1) for every K. So M_n → ∞
(`cutoff_large`), and p_n = P_n with probability tending to one (`radial_common`). By the choice of M_n the second moments
of p_n are bounded for all n (`radial_square`), hence so are those of order 3/2 (`radial_moment`). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby

variable {d : ℝ} {u : ℂ}

lemma cutoff_spec (hd : 1 < d) (n : ℕ) :
    ∫ A, min (common d u n A^2) ((cutoff d u n:ℝ)^2) ∂tiltedLaw d time n ≤ 1/(d-1)+1 := by
  classical
  have d1 : 0 < d-1 := sub_pos.2 hd
  refine Nat.findGreatest_spec (P := fun K : ℕ => ∫ A, min (common d u n A^2) ((K:ℝ)^2) ∂tiltedLaw d time n ≤
    1/(d-1)+1) (Nat.zero_le _) ?_
  have (A : Sample n) : min (common d u n A^2) (((0:ℕ):ℝ)^2) = 0 := by simp [sq_nonneg]
  simp only [this, integral_zero]
  positivity

/-- The level is at most T^(1/4). -/
lemma cutoff_le (d : ℝ) (u : ℂ) (n : ℕ) : (cutoff d u n:ℝ) ≤ time n^(1/4:ℝ) := by
  classical
  exact (Nat.cast_le.2 (Nat.findGreatest_le _)).trans (Nat.floor_le (Real.rpow_nonneg (time_pos n).le _))

lemma radial_abs (d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) : |radial d u n A| ≤ cutoff d u n := by
  unfold radial; split_ifs with h
  exacts [h, by simp]

/-- p_n is bounded by T^(1/4), always. -/
lemma radial_le (d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) : |radial d u n A| ≤ time n^(1/4:ℝ) :=
  (radial_abs d u n A).trans (cutoff_le d u n)

/-- **The second moment of p_n** is at most 1/(d-1)+1. -/
theorem radial_square (hd : 1 < d) (n : ℕ) : ∫ A, radial d u n A^2 ∂tiltedLaw d time n ≤ 1/(d-1)+1 := by
  refine (FiniteMean.mono fun A => ?_).trans (cutoff_spec (u := u) hd n)
  unfold radial; split_ifs with h
  · exact le_min le_rfl (sq_le_sq' (by linarith [neg_le_of_abs_le h]) (le_of_abs_le h))
  · rw [zero_pow two_ne_zero]; positivity

/-- **The moment of order 3/2**, which bounds the third moment of the counts of the model. -/
theorem radial_moment (hd : 1 < d) (n : ℕ) :
    ∫ A, (1+|radial d u n A|)^(3/2:ℝ) ∂tiltedLaw d time n ≤ 2*(1/(d-1)+2) := by
  have b (A : Sample n) : (1+|radial d u n A|)^(3/2:ℝ) ≤ 2+2*radial d u n A^2 := by
    have := abs_nonneg (radial d u n A)
    calc _ ≤ (1+|radial d u n A|)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (1+|radial d u n A|)^2 := Real.rpow_two _
      _ ≤ _ := by rw [← sq_abs (radial d u n A)]; nlinarith [sq_nonneg (1-|radial d u n A|)]
  have s := radial_square (u := u) hd n
  integrate b
  linarith

/-! ### The limit -/

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (hu : ‖u‖ = 1)
include hd hu

/-- The means of min(P_n², K²) are at most 1/(d-1)+1 for large n. -/
lemma truncated_square (K : ℕ) :
    ∀ᶠ n in atTop, ∫ A, min (common d u n A^2) ((K:ℝ)^2) ∂tiltedLaw d time n ≤ 1/((d:ℝ)-1)+1 := by
  have d1 : 0 < (d:ℝ)-1 := sub_pos.2 hd
  have lim := law_param (Θ := Unit) (h := fun y : Unit × ℝ × ℝ => min (y.2.1^2) ((K:ℝ)^2)) (o := fun _ => ())
    (B := (K:ℝ)^2) (trace_law hd hu) isCompact_univ (by simp) (by fun_prop) fun y => by
      rw [abs_of_nonneg (by positivity)]; exact min_le_right _ _
  have g : ∫ y : ℝ × ℝ, min (y.1^2) ((K:ℝ)^2) ∂gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)) ≤ 1/((d:ℝ)-1) := by
    have e := integral_map (μ := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) measurable_fst.aemeasurable
      (f := fun x : ℝ => min (x^2) ((K:ℝ)^2)) (by fun_prop)
    rw [gaussPair_fst hd] at e
    rw [← e]
    have i : Integrable (fun x : ℝ => x^2) (gaussianReal 0 (1/((d:ℝ)-1)).toNNReal) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have v := variance_id_gaussianReal (μ := 0) (v := (1/((d:ℝ)-1)).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal,
      Real.coe_toNNReal _ (by positivity)] at v
    refine (integral_mono_of_nonneg (.of_forall fun x => by positivity) i
      (.of_forall fun x => min_le_left _ _)).trans_eq v
  filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with n hn
  change ∫ A, min ((‖inverse d u 0 n A‖^2-time n)^2) _ ∂_ ≤ _
  simp only [id] at hn
  linarith

/-- **The level tends to infinity.** -/
theorem cutoff_large : Tendsto (cutoff d u) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun K => ?_
  have t := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp time_large).eventually_ge_atTop (K:ℝ)
  filter_upwards [truncated_square hd hu K, t] with n a b
  exact Nat.le_findGreatest (Nat.le_floor b) a

/-- **With probability tending to one p_n = P_n.** -/
theorem radial_common : ∀ᶠ x in inProbability (tiltedLaw d time) atTop, radial d u x.1 x.2 = common d u x.1 x.2 := by
  refine eventually_inProbability.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨K, hK, h⟩ := tight_of_law (trace_law hd hu) (half_pos hε)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (cutoff_large hd hu)).eventually_ge_atTop C] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  refine ((measureReal_mono (s₂ := {A | _ ∉ K}) fun A hA hK => (hA : ¬ _) ?_).trans (h n)).trans_lt (half_lt_self hε)
  exact ite_eq_left (((norm_fst_le _).trans (hC _ hK)).trans hn)

end SparseEdge.Assembly
