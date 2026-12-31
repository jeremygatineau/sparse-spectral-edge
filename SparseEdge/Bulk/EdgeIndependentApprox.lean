module

public import SparseEdge.Bulk.EdgeIndependentData

@[expose] public section


/-! # Local approximation by bounded tests on continuity disks -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeIndependent
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil EdgeCanonical

private lemma size_eq (R : ℝ) (A : WindowPencil) : diskSize R A = (A.inside R).card := by
  rw [diskList_eq]
  simp

private lemma approx_one (d : ℝ) {f : TestFn} (cf : Continuous f) (sf : HasCompactSupport f)
    (c : Bool) (y : Score) {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) :
    ∃ D : TestData, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y,
      (law p.1).real {g | ε < |pairs f 1 (shift d c p.2.1) 1 (window p.1 g)-D.eval p.1 g|} ≤ q := by
  let b := shift d c y.1
  obtain ⟨S,_,out⟩ := pair_support sf one_ne_zero one_ne_zero b
  obtain ⟨T,t,move⟩ := pairs_stable cf sf one_ne_zero one_ne_zero b
  obtain ⟨R,hR,clear⟩ := exists_clear_radius (edgeLaw complexNoise : Measure Configuration) (max S T)
  have hT := (le_max_right _ _).trans_lt hR
  obtain ⟨r,M,δ,K,_,_,_,hK⟩ := good (t.trans hT) clear tendsto_id q hq
  obtain ⟨D,hD⟩ := truncate cf sf b (t.trans hT) clear K fun x y z h =>
    out.self_of_nhds (x,y,z) (((le_max_left _ _).trans_lt hR).trans
      (h.elim (fun e => lt_max_of_lt_left e) (fun e => lt_max_of_lt_right (lt_max_of_lt_left e))))
  have ct : Continuous fun p : Score => ((1:ℂ),shift d c p.1,(1:ℂ)) := by
    unfold shift; split_ifs <;> fun_prop
  refine ⟨D,?_⟩
  filter_upwards [tendsto_fst.eventually hK, (ct.continuousAt.tendsto.comp tendsto_snd).eventually
    (move K ε he)] with p hp mp
  refine (measureReal_mono fun g bad => ?_).trans hp
  intro hg
  obtain ⟨_,_,k,hk,u,eq,_⟩ := hg
  have le : diskSize R (window p.1 g) ≤ K := by simp only [id_eq] at eq; rw [size_eq,eq]; simpa using hk
  have le' : diskSize T (window p.1 g) ≤ K := by
    rw [size_eq] at le ⊢
    exact (Multiset.card_le_card (Multiset.monotone_filter_right _ (fun _ h => le_trans h hT.le))).trans le
  simp only [mem_ofPred_eq] at bad
  apply bad.not_ge
  rw [hD _ _ le]
  exact (mp (window p.1 g) (by exact_mod_cast le')).le

variable {Γ I : Type*} [Fintype Γ] [Fintype I]
  (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (center : I → Bool) (F : Score × (I → ℝ) →ᵇ ℝ)
  {L : ℝ≥0} (hF : LipschitzWith L F)
set_option maxHeartbeats 400000 in
include cf hF in
private lemma compare (y x : Score) (m : ℕ) (D : I → TestData) {a q : ℝ}
    (ha : 0 < a) (hy : dist x y < a)
    (hp : ∀ i, (law m).real {g | a < |pairs (f i) 1 (shift d (center i) x.1) 1 (window m g)-(D i).eval m g|} ≤ q) :
    |mean d r f center F m x - ∫ g, F (y, fun i => vector D m (g (r i)) i) ∂noise Γ m| ≤
      L*a+2*‖F‖*(Fintype.card I*q) := by
  let X := values d r f center m x
  let Y := fun g : Γ → Index m → ℝ => fun i => vector D m (g (r i)) i
  have mx : Measurable X := by
    have e : Measurable (fun g : Γ → Index m → ℝ => (x,g)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def, X] using (measurable_values d r center m cf).comp e
  have my : Measurable Y := by
    refine Measurable.of_eval fun i => ?_
    simpa only [Function.comp_def, Y] using
      (measurable_pi_apply i).comp ((measurable_vector D m).comp (measurable_pi_apply (X := fun _ : Γ => Index m → ℝ) (r i)))
  let E (i : I) := {g | a < |pairs (f i) 1 (shift d (center i) x.1) 1 (window m g)-(D i).eval m g|}
  have me (i : I) : MeasurableSet (E i) := measurableSet_lt (measurable_const (a := a))
      ((measurable_pairs (cf i) (measurable_const (a := (1:ℂ))) (measurable_const (a := shift d (center i) x.1)) (measurable_const (a := (1:ℂ)))
      (matrix_measurable m) (measurable_const (a := edgeSlope m))).sub ((D i).measurable m)).norm
  let B (i : I) := {g : Γ → Index m → ℝ | g (r i) ∈ E i}
  have bd := (measureReal_iUnion_fintype_le (μ := noise Γ m) B).trans (Finset.sum_le_sum fun i _ =>
    ((measurePreserving_eval (fun _ : Γ => law m) (r i)).measureReal_preimage (me i).nullMeasurableSet).trans_le (hp i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bd
  have est := mean_close (P := noise Γ m) (X := fun g => F (x,X g)) (Y := fun g => F (y,Y g))
    (F.continuous.measurable.comp (measurable_const.prodMk mx))
    (F.continuous.measurable.comp (measurable_const.prodMk my))
    (δ := (L:ℝ)*a) (B := ‖F‖) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := ⋃ i, B i) fun g hg => by
      rw [← Real.dist_eq]
      refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [Prod.dist_eq]
      refine max_le hy.le ((dist_pi_le_iff ha.le).2 fun i => ?_)
      rw [Real.dist_eq]
      exact not_lt.1 fun h => hg (mem_iUnion.2 ⟨i,h⟩)
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left bd (by positivity)))

include cf sf hF

theorem approximate (y : Score) {ε : ℝ} (he : 0 < ε) :
    ∃ D : I → TestData, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y,
      |mean d r f center F p.1 p.2 - reference r F y D| ≤ ε := by
  let a := ε/(4*((L:ℝ)+1))
  let q := ε/(8*(‖F‖+1)*(Fintype.card I+1))
  have ha : 0 < a := by positivity
  have hq : 0 < q := by positivity
  choose D hD using fun i => approx_one d (cf i) (sf i) (center i) y ha hq
  refine ⟨D,?_⟩
  filter_upwards [eventually_all.2 hD,tendsto_snd.eventually (ball_mem_nhds y ha),
    tendsto_fst.eventually (Metric.tendsto_nhds.1 (independent r F y D) (ε/2) (half_pos he))] with p hp hy ht
  have est := compare d r cf center F hF y p.2 p.1 D ha hy hp
  rw [Real.dist_eq] at ht
  refine (abs_sub_le _ _ _).trans ((add_le_add est ht.le).trans ?_)
  have e : 4*((L:ℝ)+1)*a = ε := by unfold a; field_simp
  have e' : 8*(‖F‖+1)*(Fintype.card I+1)*q = ε := by unfold q; field_simp
  linarith only [e,e',ha,hq,show 0 ≤ ‖F‖*q by positivity, show 0 ≤ (Fintype.card I:ℝ)*q by positivity]

end SparseEdge.Bulk.EdgeIndependent
