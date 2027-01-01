module

public import SparseEdge.Prediction.SplitsInterface
public import SparseEdge.Prediction.PathStable
public import SparseEdge.Prediction.EarlyPerron

@[expose] public section


/-! # The limit of the path sums and scores of the retained graph

At T = n^(1/16) the numbers in `rootScores` of the retained graph differ from the Perron root, the number of edges and the
path sums of the original graph by o(1) in probability (`root_scores`). The Perron
coordinate of the limit of the path sums is their almost surely convergent sum (`walk_paths`). So `rootScores` converges in
law to (Σ X_j, √d X_1, X_1, ..., X_l) with independent X_j ~ N(0,d^(-j)) (`root_limit`), and (Σ X_j, √d X_1) has the law of
the pair (P, H) in the theorem on windows (`pathScore_law`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Perron
open Walks hiding power

variable {d : ℝ≥0} {ι : Type*} [Fintype ι]

/-! ### Path sums of the retained and of the original graph -/

/-- **The numbers of the retained graph** at n^(1/16), P_n, the score and the path sums, agree with the Perron root, the
number of edges and the path sums of the original graph up to errors which tend to zero in probability. -/
theorem root_scores (hd : 1 < (d:ℝ)) (l : ℕ) (j : Fin 2 ⊕ Fin l) :
    Tendsto (fun x : Σ n, Sample n × Sample n => Sum.elim (Limit.scores d x.1 x.2.1) (fun i : Fin l => pathCoord d x.1 x.2.1 i) j-
        rootScores d l x.1 x.2.2 j)
      (inProbability (fun n => Walks.PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)) atTop) (𝓝 0) := by
  have d0 : (0:ℝ) < d := zero_lt_one.trans hd
  let P n := Walks.PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)
  have large := tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)
  match j with
  | .inl 0 =>
    have t := (common_perron (θ := 1/16) (by norm_num) (by norm_num) hd (norm_one (α := ℂ))).neg
    rw [neg_zero] at t
    refine t.congr fun x => (neg_sub _ _).trans (congrArg (perron d x.2.1-·) ?_)
    exact common_inverse (1/16) d 1 x.1 x.2.2
  | .inl 1 =>
    refine null_of_sq (tendsto_of_mean (P := P) (fun _ => sq_nonneg _)
      (squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ time_slow))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
    have m := completion_joint d (ENNReal.ofReal (time n)) n (0 : Fin 1)
    have k : keep d (ENNReal.ofReal (time n)) n = tilt d (time n) n := by simp [keep, (time_pos n).le]
    have r := score_rate (h := ENNReal.ofReal (time n)) (by exact_mod_cast d0) hn ENNReal.ofReal_ne_top (0 : Fin 1)
    rw [k] at r m
    rw [ENNReal.toReal_ofReal (time_pos n).le] at r
    refine le_trans (le_of_eq ?_) r
    change ∫ ω, _ ∂Walks.PathCoupling.joint n _ _ = _
    rw [← m.map_eq, integral_map m.aemeasurable (by fun_prop)]
    rfl
  | .inr i =>
    have t := PathCoupling.coefficient (d := d) d0 i
    have s := (PathCoupling.simple_near_walk (d := d) d0 i).comp (PathCoupling.first d)
    have u := t.sub s
    rw [sub_zero] at u
    intro S hS
    refine (u hS : Tendsto _ _ _).congr fun n => ?_
    change (Walks.PathCoupling.joint n (edgeProb (d:ℝ).toNNReal n) _).real _ = _
    rw [Real.toNNReal_coe]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp, PathCoupling.original, sub_sub_sub_cancel_left]
    rfl

/-! ### The limiting law of all path sums -/

private lemma normal_path (j : ℕ) : WalkLimit.normal d j = gaussianReal 0 ((d⁻¹)^(j+1)) := by
  rw [WalkLimit.normal]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

/-- The path sums X_j are almost surely absolutely summable. -/
lemma path_summable (hd : 1 < (d:ℝ)) : ∀ᵐ x ∂pathLaw d, Summable x := by
  have d0 : (0:ℝ) < d := zero_lt_one.trans hd
  let s : ℝ≥0 := NNReal.sqrt d⁻¹
  have s2 : s^2 = d⁻¹ := NNReal.sq_sqrt _
  have s0 : 0 < s := NNReal.sqrt_pos.2 (inv_pos.2 d0)
  have s1 : s < 1 := by
    rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hd))
  have one (j : ℕ) : ∫⁻ x, ‖x j‖ₑ ∂pathLaw d ≤ (2*s^(j+1) : ℝ≥0) := by
    have e : (pathLaw d).map (fun x => x j) = gaussianReal 0 ((d⁻¹)^(j+1)) := Measure.infinitePi_map_eval _ j
    have t : ∫⁻ x, ‖x j‖ₑ ∂pathLaw d = ∫⁻ y, ‖y‖ₑ ∂gaussianReal 0 ((d⁻¹)^(j+1)) := by
      rw [← e, lintegral_map (by fun_prop) (measurable_pi_apply j)]
    have p : (0:ℝ) < s^(j+1) := by positivity
    have i1 : Integrable (fun y : ℝ => y) (gaussianReal 0 ((d⁻¹)^(j+1))) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have i2 : Integrable (fun y : ℝ => y^2) (gaussianReal 0 ((d⁻¹)^(j+1))) := (memLp_id_gaussianReal 2).integrable_sq
    have v : ∫ y, y^2 ∂gaussianReal 0 ((d⁻¹)^(j+1)) = (s^(j+1))^2 := by
      have a := variance_id_gaussianReal (μ := 0) (v := (d⁻¹)^(j+1))
      rw [variance_eq_integral aemeasurable_id] at a
      simp only [id, integral_id_gaussianReal, sub_zero] at a
      rw [a, ← s2]; push_cast; ring
    rw [t, ← ofReal_integral_norm_eq_lintegral_eNorm i1, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (integral_mono (g := fun y => (s:ℝ)^(j+1)+y^2/s^(j+1)) i1.norm ((integrable_const _).add (i2.div_const _))
      fun y => ?_).trans_eq ?_
    · change |y| ≤ _
      rw [← sub_nonneg]
      have : (s:ℝ)^(j+1)+y^2/s^(j+1)-|y| = ((s^(j+1)-|y|/2)^2+3*|y|^2/4)/s^(j+1) := by
        rw [← sq_abs y]; field_simp; ring
      rw [this]; positivity
    · rw [integral_add (integrable_const _) (i2.div_const _), integral_div, v]
      simp; field_simp; ring
  have total : ∫⁻ x, ∑' j, ‖x j‖ₑ ∂pathLaw d ≠ ∞ := by
    rw [lintegral_tsum fun j => (measurable_pi_apply j).eNorm.aemeasurable]
    have g : Summable fun j : ℕ => 2*s^(j+1) := ((NNReal.summable_nat_add_iff 1).2 (NNReal.summable_geometric s1)).mul_left 2
    exact ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2 g) (tsum_le_tsum one)
  filter_upwards [ae_lt_top (Measurable.tsum fun j => (measurable_pi_apply j).eNorm) total] with x hx
  exact .of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hx.ne)

private def addSum (x : ℕ → ℝ) : WalkVector := (∑' j, x j, x)

private lemma addSum_meas : Measurable addSum := (Measurable.tsum fun j => measurable_pi_apply j).prodMk measurable_id

@[fun_prop] lemma pathScore_measurable : Measurable (pathScore d) :=
  (Measurable.tsum fun j => measurable_pi_apply j).prodMk ((measurable_pi_apply 0).const_mul _)

/-- **The limit of the Perron root and all path sums** is the law of (Σ X_j, X_1, X_2, ...). -/
theorem walk_paths {μ : ProbabilityMeasure WalkVector} (h : WalkLimit d id μ) :
    (μ : Measure WalkVector) = (pathLaw d).map fun x => (∑' j, x j, x) := by
  have m : (μ : Measure WalkVector).map Prod.snd = pathLaw d := by
    rw [WalkLimit.product_of_waves h.degree h.waves, pathLaw]
    congr 1
    exact funext normal_path
  obtain ⟨φ, mφ, hφ⟩ := h.in_measure.exists_seq_tendsto_ae
  have s := ae_of_ae_map measurable_snd.aemeasurable (m ▸ path_summable h.degree)
  have e : ∀ᵐ x ∂(μ : Measure WalkVector), addSum x.2 = x := by
    filter_upwards [hφ, s] with x hx hs
    exact Prod.ext (tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp mφ.tendsto_atTop) hx) rfl
  change _ = (pathLaw d).map addSum
  rw [← m, Measure.map_map addSum_meas measurable_snd]
  exact (Measure.map_id.symm.trans (Measure.map_congr (e.mono fun x hx => hx.symm)))

/-- **The limit of the numbers of the retained graph** is (Σ X_j, √d X_1, X_1, ..., X_l). -/
theorem root_limit (hd : 1 < (d:ℝ)) (l : ℕ) :
    TendstoInDistribution (fun n A => rootScores d l n A) atTop
      (fun x => Sum.elim ![(pathScore d x).1, (pathScore d x).2] fun i : Fin l => x i) (fun n => tiltedLaw d time n)
      (pathLaw d) := by
  have d0 : (0:ℝ) < d := zero_lt_one.trans hd
  obtain ⟨μ, h⟩ := WalkLimit.exists_full hd
  let g (x : WalkVector) : Fin 2 ⊕ Fin l → ℝ := Sum.elim ![x.1, √d*x.2 0] fun i => x.2 i
  have cg : Continuous g := continuous_pi fun j => by
    match j with
    | .inl 0 => exact continuous_fst
    | .inl 1 => exact ((continuous_apply 0).comp continuous_snd).const_mul _
    | .inr i => exact (continuous_apply _).comp continuous_snd
  have t : TendstoInDistribution (fun n A => g (PathCoupling.vector d n A)) atTop (fun x => g (addSum x))
      (fun n => tiltedLaw d time n) (pathLaw d) := by
    have a : TendstoInDistribution (PathCoupling.vector d) atTop addSum (fun n => tiltedLaw d time n) (pathLaw d) := by
      refine ⟨fun _ => Measurable.of_discrete.aemeasurable, addSum_meas.aemeasurable, ?_⟩
      have e : (⟨(pathLaw d).map addSum, (Measure.isProbabilityMeasure_map_iff addSum_meas.aemeasurable).2 inferInstance⟩ :
          ProbabilityMeasure WalkVector) = μ := Subtype.ext (walk_paths h).symm
      rw [e]
      exact PathCoupling.retained_limit h
    exact a.continuous_comp cg
  refine law_change t (fun _ => .of_discrete) (fun _ => .of_discrete) (cg.measurable.comp addSum_meas)
    (tendsto_pi_nhds.2 fun j => ?_)
  -- the difference is a function of the retained graph, so it may be estimated on the coupling
  have e (S : Set ℝ) (f : ∀ n, Sample n → ℝ) (n : ℕ) :
      (PathCoupling.law d n).real {ω | f n ω.2 ∉ S} = (tiltedLaw d time n).real {A | f n A ∉ S} := by
    have := Walks.PathCoupling.snd_map (n := n) (edgeProb (d:ℝ).toNNReal n) (tilt d (time n) n)
    rw [tiltedLaw, ← this, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl
  suffices H : Tendsto (fun x : Σ n, Sample n × Sample n =>
      rootScores d l x.1 x.2.2 j-g (PathCoupling.vector d x.1 x.2.2) j) (PathCoupling.coupled d) (𝓝 0) from
    fun S hS => (H hS : Tendsto _ _ _).congr fun n =>
      e S (fun n A => rootScores d l n A j-g (PathCoupling.vector d n A) j) n
  have r := root_scores hd l j
  have c : PathCoupling.coupled d = inProbability
      (fun n => Walks.PathCoupling.joint n (edgeProb d n) (tilt d (time n) n)) atTop := by
    unfold PathCoupling.coupled PathCoupling.law; simp only [Real.toNNReal_coe]
  rw [← c] at r
  match j with
  | .inl 0 =>
    have u := (PathCoupling.perron_paths hd).sub r
    rw [sub_zero] at u
    exact u.congr fun x => sub_sub_sub_cancel_left _ _ _
  | .inl 1 =>
    have u := (PathCoupling.edge_score d0).sub r
    rw [sub_zero] at u
    exact u.congr fun x => sub_sub_sub_cancel_left _ _ _
  | .inr i => exact tendsto_const_nhds.congr fun x => (sub_self _).symm

/-- The limits P = Σ X_j and H = √d X_1 of the Perron root and the number of edges have the law of the Gaussian pair in
the theorem on windows. -/
theorem pathScore_law (hd : 1 < (d:ℝ)) : (pathLaw d).map (pathScore d) = Limit.pairLaw d := by
  have a := (root_limit hd 0).continuous_comp (g := fun y => (y (.inl 0), y (.inl 1))) (by fun_prop)
  have b : TendstoInDistribution (fun n A => (Nearby.common d 1 n A, S d time n A)) atTop id (tiltedLaw d time)
    (Limit.pairLaw d) := Nearby.trace_law hd (norm_one (α := ℂ))
  have u := tendsto_nhds_unique a.tendsto b.tendsto
  have v := congrArg (fun μ : ProbabilityMeasure (ℝ × ℝ) => (μ : Measure (ℝ × ℝ))) u
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at v
  exact v

end SparseEdge.Prediction
