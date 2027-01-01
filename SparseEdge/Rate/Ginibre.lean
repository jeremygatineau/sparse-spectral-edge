module

public import SparseEdge.Rate.Microscopic
public import SparseEdge.Process.GinibreEdge

@[expose] public section


/-! # The random edge in terms of Ginibre matrices

Let A be the n×n matrix of independent Bernoulli(d/n) entries, d > 1 fixed, and c = d/(d-1). `random_edge_limit` is the limit theorem
on the unit circle. For finitely many distinct points v_r of the unit circle, no two conjugate, the configurations

  {c^(-1/4) n^(3/4) s_j(A/√d - v_r I)}_j

converge jointly in law. The limit `randomEdge` has one variable P ~ N(0, 1/(d-1)). Given P the configurations are
independent, and each has the Ginibre edge law `ginibreEdge` with parameter P/√c, real if v_r = ±1 and complex
otherwise. By `ginibre_edge` this is the limit law of {m^(3/4) s_j(G/√m - ζ_m I)} for a Gaussian matrix G and
|ζ_m|² = 1 - P/√(cm).

`random_edge_joint` is the full statement, with shifts at distance O(1/√n) from the circle
and jointly with the number of edges. Both are `microscopic_process` with the points divided by c^(1/4). -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
set_option autoImplicit false
namespace SparseEdge.MicroLaw.Closing
open Process Replace SingularValues

/-! ### The matrix -/

/-- The matrix c^(-1/4) n^(3/4) (A/√d - z I) with c = d/(d-1). -/
def edgeMatrix (d : ℝ) (z : ℂ) {n : ℕ} (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  (((d/(d-1))^(-(1/4):ℝ)*(n:ℝ)^(3/4:ℝ) : ℝ) : ℂ) • shifted d z A

/-- It is the matrix of `microscopic_process` divided by c^(1/4). -/
lemma edgeMatrix_eq {Γ : Type*} (d : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (r : Γ) (A : Sample n) :
    edgeMatrix d (z r n) A = (((d/(d-1))^(-(1/4):ℝ) : ℝ) : ℂ) • scaled d scale z n r A := by
  rcases n.eq_zero_or_pos with rfl | hn
  · ext i; exact i.elim0
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have e : (scale n)⁻¹ = (n:ℝ)^(3/4:ℝ) := by
    rw [scale, ite_eq_right hn.ne', ← Real.rpow_mul_natCast n0.le, ← Real.rpow_neg n0.le]; norm_num
  rw [edgeMatrix, scaled, smul_smul, ← Complex.ofReal_inv, e, Complex.ofReal_mul]

/-! ### The limit laws -/
variable {Γ : Type*} [Fintype Γ]

/-- The noise of a direction is one of the two standard ones. -/
lemma symmetry_cases (v : ℂ) : symmetry v = complexNoise ∨ symmetry v = realNoise := by
  unfold symmetry; split
  exacts [.inr rfl, .inl rfl]

/-- Division by c^(1/4) turns `gaussLaw` into the Ginibre edge law. -/
lemma gaussLaw_ginibre (v : ℂ) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    (gaussLaw (symmetry v) p c).map (Cloud.dilate (c^(-(1/4):ℝ))) = ginibreEdge (symmetry v) (p/√c) := by
  have c0 : 0 < c^(1/4:ℝ) := Real.rpow_pos_of_pos hc _
  have m (l : ℝ) := (Cloud.continuous_dilate l).measurable
  rw [gaussLaw_dilate (symmetry_cases v) p hc, Real.rpow_neg hc.le]
  refine Subtype.ext ((Measure.map_map (m _) (m _)).trans ?_)
  rw [show Cloud.dilate (c^(1/4:ℝ))⁻¹ ∘ Cloud.dilate (c^(1/4:ℝ)) = id from funext fun w => w.dilate_inv c0]
  exact Measure.map_id

variable [DecidableEq Γ]

lemma joint_measurable (v : Γ → ℂ) (w : Γ → ℝ) (c : ℝ) : Measurable fun x : ℝ × ℝ =>
    (Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x.1-w r)/√c) : Measure Cloud)).prod (Measure.dirac x.2) := by
  have h := (measurable_of_weak (piece_continuous (fun r => w r/√c) (fun r => symmetry_kind (v r)) one_pos)).comp
    (show Measurable fun x : ℝ × ℝ => (x.1/√c, x.2) by fun_prop)
  simp only [Function.comp_def, piece, ← sub_div] at h
  exact h

lemma edges_measurable (v : Γ → ℂ) (c : ℝ) : Measurable fun P : ℝ =>
    Measure.pi fun r => (ginibreEdge (symmetry (v r)) (P/√c) : Measure Cloud) := by
  have h := ((Measure.measurable_map _ measurable_fst).comp (joint_measurable v (fun _ => 0) c)).comp
    (show Measurable fun P : ℝ => (P, (0:ℝ)) by fun_prop)
  simpa only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul, sub_zero] using h

/-- **The limit law on the circle.** Draw P ~ N(0, 1/(d-1)). Given P, draw independent configurations with the Ginibre
edge laws of parameter P/√c, c = d/(d-1), real at real points v_r and complex otherwise. -/
def randomEdge (d : ℝ) (v : Γ → ℂ) : ProbabilityMeasure (Γ → Cloud) :=
  ⟨(gaussianReal 0 (1/(d-1)).toNNReal).bind fun P =>
    Measure.pi fun r => (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud),
    isProbabilityMeasure_bind (edges_measurable v _).aemeasurable (.of_forall fun _ => inferInstance)⟩

/-- Independent configurations with the Ginibre edge laws of parameters (P-w_r)/√c, and the number S, averaged over a
pair (P,S) of law μ. -/
def randomEdgeOf (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    ProbabilityMeasure (State Γ) :=
  ⟨μ.bind fun x =>
    (Measure.pi fun r => (ginibreEdge (symmetry (v r)) ((x.1-w r)/√(d/(d-1))) : Measure Cloud)).prod
      (Measure.dirac x.2),
    isProbabilityMeasure_bind (joint_measurable v w _).aemeasurable (.of_forall fun _ => inferInstance)⟩

/-- **The joint limit law.** Draw a centered Gaussian pair (P, H) with Var P = 1/(d-1), Var H = 1 and
Cov(P, H) = 1/√d. Given the pair, draw independent configurations with the Ginibre edge laws of parameters
(P-w_r)/√c. The last coordinate is H. -/
def randomEdgeJoint (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) : ProbabilityMeasure (State Γ) :=
  randomEdgeOf d v w (gaussPair (1/(d-1)) (1/√d))

/-- Division of all points of all configurations by c^(1/4). -/
def rescale (d : ℝ) (y : State Γ) : State Γ := (fun r => (y.1 r).dilate ((d/(d-1))^(-(1/4):ℝ)), y.2)

omit [Fintype Γ] [DecidableEq Γ] in
lemma continuous_rescale (d : ℝ) : Continuous (rescale (Γ := Γ) d) :=
  (continuous_pi fun r => (Cloud.continuous_dilate _).comp ((continuous_apply r).comp continuous_fst)).prodMk
    continuous_snd

/-- The mixtures of `Process/Mixture` in terms of the Ginibre edge laws. -/
lemma mixtureOf_rescale {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) (w : Γ → ℝ) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    (mixtureOf w (fun r => symmetry_kind (v r)) (ratio_pos hd) μ).map (rescale d) = randomEdgeOf d v w μ := by
  have m := (Cloud.continuous_dilate ((d/(d-1))^(-(1/4):ℝ))).measurable
  refine Subtype.ext ((Measure.map_bind (Kernel.measurable _).aemeasurable
    (continuous_rescale d).measurable.aemeasurable).trans (congrArg _ (funext fun x => ?_)))
  change ((Measure.pi fun r => (gaussLaw (symmetry (v r)) (x.1-w r) (d/(d-1)) : Measure Cloud)).prod
    (Measure.dirac x.2)).map (Prod.map (fun y r => (y r).dilate ((d/(d-1))^(-(1/4):ℝ))) id) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    Measure.pi_map_pi fun _ => m.aemeasurable]
  congr 2
  exact funext fun r => congrArg Subtype.val (gaussLaw_ginibre (v r) (x.1-w r) (ratio_pos hd))

/-- The limit law of `microscopic_process` in terms of the Ginibre edge laws. -/
lemma sparseLimit_rescale {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) (w : Γ → ℝ) :
    (sparseLimit w (fun r => symmetry_kind (v r)) hd).map (rescale d) = randomEdgeJoint d v w :=
  mixtureOf_rescale hd v w _

/-- The first coordinate of the Gaussian pair. -/
lemma gaussPair_fst {d : ℝ} (hd : 1 < d) :
    (gaussPair (1/(d-1)) (1/√d)).map Prod.fst = gaussianReal 0 (1/(d-1)).toNNReal := by
  have d1 : 0 < d-1 := sub_pos.2 hd
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hr : (1/√d)^2 ≤ 1/(d-1) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    exact one_div_le_one_div_of_le d1 (by linarith)
  have g := gaussPair_char hr t 0
  rw [charFun_gaussianReal, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (by positivity)]
  convert g using 2
  · funext p; push_cast; ring_nf
  · push_cast; ring

/-- The configurations alone, at fixed points of the circle. -/
lemma randomEdge_fst {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) :
    (randomEdgeJoint d v fun _ => 0).map Prod.fst = randomEdge d v := by
  refine Subtype.ext ((Measure.map_bind (joint_measurable v _ _).aemeasurable measurable_fst.aemeasurable).trans ?_)
  simp only [Measure.map_fst_prod, measure_univ, one_smul, sub_zero]
  change _ = (gaussianReal 0 (1/(d-1)).toNNReal).bind _
  rw [← gaussPair_fst hd, Measure.bind_map measurable_fst.aemeasurable (edges_measurable v _).aemeasurable]

/-- **The limiting configurations are genuine.** Almost surely no mass is at infinity and every configuration has a first
point, which is positive. -/
theorem randomEdgeJoint_ae {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) (w : Γ → ℝ) :
    ∀ᵐ y ∂(randomEdgeJoint d v w : Measure (State Γ)), ∀ r, (y.1 r).loss = 0 ∧ 0 < (y.1 r).pt 0 ∧
      0 < (y.1 r).first := by
  have l0 : 0 < (d/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  have pr (r : Γ) : Measurable fun y : State Γ => y.1 r := (measurable_pi_apply r).comp measurable_fst
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  rw [← sparseLimit_rescale hd]
  refine (ae_map_iff (continuous_rescale d).measurable.aemeasurable ?_).2 ?_
  · rw [Set.ofPred_forall]
    exact .iInter fun r => (measurableSet_eq_fun (f := fun y : State Γ => (y.1 r).loss) (g := fun _ => 0)
      (Cloud.measurable_loss.comp (pr r)) measurable_const).inter
      ((measurableSet_lt (f := fun _ => 0) (g := fun y : State Γ => (y.1 r).pt 0) measurable_const
        ((Cloud.continuous_pt 0).measurable.comp (pr r))).inter
        (measurableSet_lt (f := fun _ => 0) (g := fun y : State Γ => (y.1 r).first) measurable_const
        (mf.comp (pr r))))
  · filter_upwards [sparseLimit_ae (fun r => symmetry_kind (v r)) hd (o := w)] with y hy r
    obtain ⟨a, b, c, -⟩ := hy r
    have f : 0 < ((y.1 r).dilate ((d/(d-1))^(-(1/4):ℝ))).first := by rw [Cloud.dilate_first _ l0]; positivity
    refine ⟨(Cloud.dilate_loss _ _).trans (by rw [a, zero_mul]), ?_, f⟩
    refine ((Cloud.pt_nonneg _ 0).eq_or_lt.resolve_left fun z => f.ne' ?_)
    change 0 = ((y.1 r).dilate _).pt 0 at z
    rw [Cloud.first, ← z]; simp [radius, Real.sqrt_eq_zero_of_nonpos]

/-! ### The theorems -/
variable [Nonempty Γ]

/-- **The random edge, joint form**. Let z_{r,n} → v_r for finitely many distinct points of
the unit circle, no two conjugate, with real z_{r,n} at real v_r, and √n(|z_{r,n}|²-1) → w_r. Then the configurations
{c^(-1/4) n^(3/4) s_j(A/√d-z_{r,n} I)} and the centered number of edges H_n = (∑ A_ij-nd)/√(nd) converge jointly in law
to `randomEdgeJoint`. The least singular values and H_n converge jointly to the first points and H. -/
theorem random_edge_joint {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {w : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) :
    Tendsto (fun n => sparseLaw d n fun A => ((fun r => cloud (edgeMatrix d (z r n) A), score d (d/n) A) : State Γ))
      atTop (𝓝 (randomEdgeJoint d v w)) ∧
    Tendsto (fun n => sparseLaw d n fun A =>
      ((fun r => ⨅ j, singularValues (edgeMatrix d (z r n) A) j, score d (d/n) A) : (Γ → ℝ) × ℝ)) atTop
      (𝓝 ((randomEdgeJoint d v w).map fun y => (fun r => (y.1 r).first, y.2))) := by
  have l0 : 0 < ((d:ℝ)/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  have first : Tendsto (fun n => sparseLaw d n fun A =>
      ((fun r => cloud (edgeMatrix d (z r n) A), score d (d/n) A) : State Γ)) atTop
      (𝓝 (randomEdgeJoint d v w)) := by
    rw [← sparseLimit_rescale hd]
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (microscopic_process hd z v hv converges distinct real lim).1 (continuous_rescale d)).congr fun n => ?_
    refine Subtype.ext ((Measure.map_map (continuous_rescale d).measurable .of_discrete).trans ?_)
    simp only [Function.comp_def, rescale, sparseState, ← cloud_dilate l0, ← edgeMatrix_eq]; rfl
  refine ⟨first, ?_⟩
  have pc (r) : Continuous fun y : State Γ => y.1 r := (continuous_apply r).comp continuous_fst
  have open_ : IsOpen {y : State Γ | ∀ r, 0 < (y.1 r).pt 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((Cloud.continuous_pt 0).comp (pc r))
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  have m : Measurable fun y : State Γ => ((fun r => (y.1 r).first, y.2) : (Γ → ℝ) × ℝ) :=
    (Measurable.of_eval fun r => mf.comp (pc r).measurable).prodMk measurable_snd
  refine (tendsto_map_of_open first m open_ (fun y hy => ?_)
    ((randomEdgeJoint_ae hd v w).mono fun y hy r => (hy r).2.1)).congr fun n => ?_
  · exact ((continuousAt_pi.2 fun r => ContinuousAt.comp (f := fun y : State Γ => y.1 r)
      (Cloud.first_continuousAt (hy r)) (pc r).continuousAt).prodMk continuousAt_snd).continuousWithinAt
  · refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
    simp only [Function.comp_def, cloud_first]; rfl

/-- The joint limit in one law, retaining the configurations, their least points and the score. -/
theorem random_edge_full {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {w : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) :
    Tendsto (fun n => sparseLaw d n fun A =>
      ((fun r => cloud (edgeMatrix d (z r n) A), fun r => ⨅ j, singularValues (edgeMatrix d (z r n) A) j,
        score d (d/n) A) : (Γ → Cloud) × (Γ → ℝ) × ℝ)) atTop
      (𝓝 ((randomEdgeJoint d v w).map fun y => (y.1, fun r => (y.1 r).first, y.2))) := by
  have first := (random_edge_joint hd z v hv converges distinct real lim).1
  have pc (r) : Continuous fun y : State Γ => y.1 r := (continuous_apply r).comp continuous_fst
  have open_ : IsOpen {y : State Γ | ∀ r, 0 < (y.1 r).pt 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((Cloud.continuous_pt 0).comp (pc r))
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  have m : Measurable fun y : State Γ => ((y.1, fun r => (y.1 r).first, y.2) : (Γ → Cloud) × (Γ → ℝ) × ℝ) :=
    measurable_fst.prodMk <| (Measurable.of_eval fun r => mf.comp (pc r).measurable).prodMk measurable_snd
  refine (tendsto_map_of_open first m open_ (fun y hy => ?_)
    ((randomEdgeJoint_ae hd v w).mono fun y hy r => (hy r).2.1)).congr fun n => ?_
  · exact (continuousAt_fst.prodMk <| (continuousAt_pi.2 fun r => ContinuousAt.comp (f := fun y : State Γ => y.1 r)
      (Cloud.first_continuousAt (hy r)) (pc r).continuousAt).prodMk continuousAt_snd).continuousWithinAt
  · refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
    simp only [Function.comp_def, cloud_first]; rfl

/-- **The random edge.** Let d > 1, c = d/(d-1), and let v_r be finitely many distinct points of the unit
circle, no two conjugate. Then the configurations {c^(-1/4) n^(3/4) s_j(A/√d-v_r I)}_j converge jointly in law to
`randomEdge d v`: there is one P ~ N(0, 1/(d-1)), and given P the configurations are independent with the Ginibre edge
laws of parameter P/√c. The least singular values converge jointly to the first points of the limit, and these are
almost surely positive. -/
theorem random_edge_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    Tendsto (fun n => sparseLaw d n fun A r => cloud (edgeMatrix d (v r) A)) atTop (𝓝 (randomEdge d v)) ∧
    Tendsto (fun n => sparseLaw d n fun A r => ⨅ j, singularValues (edgeMatrix d (v r) A) j) atTop
      (𝓝 ((randomEdge d v).map fun y r => (y r).first)) ∧
    ∀ᵐ y ∂(randomEdge d v : Measure (Γ → Cloud)), ∀ r, 0 < (y r).first := by
  have mf : Measurable Cloud.first := (((Cloud.continuous_pt 0).measurable.inv).sub_const 1).sqrt
  have mF : Measurable fun (y : Γ → Cloud) r => (y r).first :=
    Measurable.of_eval fun r => mf.comp (measurable_pi_apply r)
  obtain ⟨a, b⟩ := random_edge_joint hd (fun r _ => v r) v hv (fun _ => tendsto_const_nhds) distinct
    (fun _ h _ => h) (w := fun _ => 0) (fun r => by simp [hv])
  rw [← randomEdge_fst hd]
  refine ⟨?_, ?_, ?_⟩
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ a continuous_fst).congr fun n => ?_
    exact Subtype.ext (Measure.map_map measurable_fst .of_discrete)
  · have c := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ b continuous_fst
    have e : ((randomEdgeJoint (d:ℝ) v fun _ => 0).map fun y => ((fun r => (y.1 r).first, y.2) : (Γ → ℝ) × ℝ)).map
        Prod.fst = ((randomEdgeJoint (d:ℝ) v fun _ => 0).map Prod.fst).map fun y r => (y r).first := by
      refine Subtype.ext ((Measure.map_map measurable_fst ?_).trans (Measure.map_map mF measurable_fst).symm)
      exact (mF.comp measurable_fst).prodMk measurable_snd
    rw [e] at c
    exact c.congr fun n => Subtype.ext (Measure.map_map measurable_fst .of_discrete)
  · refine (ae_map_iff measurable_fst.aemeasurable ?_).2
      ((randomEdgeJoint_ae hd v fun _ => 0).mono fun y hy r => (hy r).2.2)
    rw [Set.ofPred_forall]
    exact .iInter fun r => measurableSet_lt measurable_const (mf.comp (measurable_pi_apply r))

end SparseEdge.MicroLaw.Closing
