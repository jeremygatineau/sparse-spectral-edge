module

public import SparseEdge.Bulk.JointLists

@[expose] public section


/-! # Full-sequence canonical law with the entire list of projector entries -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge.Disk
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks EdgePositive
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

variable {Γ J : Type*} {I : Type} [Fintype Γ] [Fintype I] [Fintype J]
    (T : I → Test) (r : I → Γ) (o : I → Bool) (c : I → ℂ)
    (d : ℝ) (v : Γ → ℂ) (D : Disks)

set_option maxHeartbeats 700000 in
omit [Fintype I] in
lemma entry_bound (i : I) {ε : ℝ} (e : 0 < ε) :
    ∃ B : ℝ, ∀ n, (gaussian d v n).real
      {p | B < ‖(selected T r o c d (generate v D n p) i).2.2‖} ≤ ε := by
  let N := symmetry (v (r i))
  let μ (n : ℕ) := (Limit.pairLaw d).prod (finite N D n : Measure Window)
  have tight' : IsTightMeasureSet (range μ) := by
    refine .prodMk ((isTightMeasureSet_singleton (μ := Limit.pairLaw d)).subset ?_)
      ((tight (Limit.symmetry_cases (v (r i))) D).subset ?_)
    · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      simp [μ]
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨finite N D n,⟨n,rfl⟩,by simp [μ]⟩
  obtain ⟨K,k,b⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight'
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr e)
  have cb : Continuous (fun p : Score × Window => ‖shift d (o i) p.1.1‖) :=
    ((View.ct d (o i)).comp continuous_fst.fst).norm
  obtain ⟨M,hM⟩ := (k.image cb).isBounded.exists_norm_le
  let m := ⌈support T c i+M⌉₊
  have ct : Continuous (fun x : ListSpace => ‖x.2.2‖) := continuous_sigma fun _ => continuous_snd.norm
  have c₁ (j : Fin (m+1)) : Continuous (fun p : Score × Window => ‖(p.2.2.2 j).2.2‖) :=
    ct.comp ((continuous_apply _).comp continuous_snd.snd.snd)
  obtain ⟨B,hB⟩ := (k.image (continuous_pi c₁)).isBounded.exists_norm_le
  refine ⟨B,fun n => ?_⟩
  let g (p : Score × Noises v n) := (p.1,(generate v D n p).2 (r i))
  have mp : MeasurePreserving g (gaussian d v n) (μ n) := by
    have hw : MeasurePreserving (sample N D n) (distLaw N n) (finite N D n : Measure Window) :=
      ⟨sample_meas _ _ _,rfl⟩
    exact (MeasurePreserving.id (Limit.pairLaw d)).prod (hw.comp (measurePreserving_eval (fun i => distLaw (symmetry (v i)) n) (r i)))
  have bound : (gaussian d v n).real (g ⁻¹' Kᶜ) ≤ ε := by
    rw [mp.measureReal_preimage k.measurableSet.compl.nullMeasurableSet]
    exact ENNReal.toReal_le_of_le_ofReal e.le (b _ ⟨n,rfl⟩)
  refine (measureReal_mono ?_).trans bound
  intro p hp
  change g p ∉ K
  intro mem
  let t := shift d (o i) p.1.1
  have low : ‖t‖ ≤ M := by
    have := hM _ (mem_image_of_mem _ mem)
    simpa only [norm_norm] using! this
  let j : Fin (m+1) := ⟨index (support T c i) t,Nat.lt_succ_of_le (Nat.ceil_mono (add_le_add_right low _))⟩
  have hi := hB _ (mem_image_of_mem _ mem)
  exact (not_lt_of_ge ((le_abs_self _).trans ((norm_le_pi_norm _ j).trans hi))) hp

variable (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (nr : ∀ i, (v (r i)).im ≠ 0)

include ok nr in
set_option maxHeartbeats 850000 in
omit [Fintype I] in
lemma gaussian_reads {K : Type} [Fintype K] (w : K → Keys T) :
    TendstoInDistribution
      (fun n x => (fullLimit d a q (generate v D n x),
        fun i => view T (limitData T r o c d a q (generate v D n x)) (w i))) atTop
      (fun x => (fullLimit d a q x, fun i => view T (limitData T r o c d a q x) (w i)))
      (gaussian d v) (experiment d v D) := by
  let f (j : K) := frame T c (w j)
  let b (j : K) := o (w j).1
  let S (j : K) := support T c (w j).1
  let e (j : K) := r (w j).1
  let H (u : K → TestFn) (x : Source Γ) := (fullLimit d a q x,extra d e u S b x)
  have m (u : K → TestFn) (cu : ∀ i, Continuous (u i)) : Measurable (H u) :=
    (limit_meas T r o c d a q).fst.prodMk (extra_meas d e cu S b)
  have cf : ∀ j, Continuous (f j) := fun j => frame_cont T c (w j)
  have out : ∀ j, Spatial (f j) (S j) := fun j => frame_spatial T c (w j)
  let t (l : ℕ) j := trim l (f j)
  have ct (l j) : Continuous (t l j) := (cf j).mul ((EdgeMixed.cutoff l).continuous.comp
    (continuous_snd.comp continuous_snd))
  have compact (l : ℕ) :
      TendstoInDistribution (fun n => H (t l) ∘ generate v D n) atTop (H (t l))
        (gaussian d v) (experiment d v D) := by
    let q' (j : K) := View.mark (t l j) (ct l j) (S j)
      ⟨compact_trim (out j) l,Spatial_trim (out j) l⟩ (b j)
    have h := ginibre_joint d v D (Sum.elim a e) (Sum.elim q q') (Sum.rec ok (fun j => nr _))
    have hh := h.continuous_comp (show Continuous (JointEdge.split (Γ := Γ) (I := K) (J := J))
      by unfold JointEdge.split; fun_prop)
    exact hh
  have eq (x : Source Γ) : (fullLimit d a q x, fun i => view T (limitData T r o c d a q x) (w i)) = H f x :=
    Prod.ext rfl (funext fun i => limit_read T r o c d a q x (w i))
  suffices h : TendstoInDistribution (fun n => H f ∘ generate v D n) atTop (H f)
      (gaussian d v) (experiment d v D) from
    h.congr (fun _ => .of_forall fun _ => (eq _).symm) (.of_forall fun _ => (eq _).symm)
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => ((m f cf).comp (generate_meas v D n)).aemeasurable) (m f cf).aemeasurable).mpr fun F => ?_
  have l : Tendsto (fun l => ∫ x, F (H (t l) x) ∂experiment d v D) atTop
      (𝓝 (∫ x, F (H f x) ∂experiment d v D)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun j => (F.continuous.measurable.comp (m _ (ct j))).aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall fun _ => F.norm_coe_le_norm _) (.of_forall fun x => ?_)
    have same (j : K) := untrim ((x.2 (e j)).2.2 (index (S j) (shift d (b j) x.1.1)))
      (shift d (b j) x.1.1) (f j)
    refine (tendsto_const_nhds (x := F (H f x))).congr' ?_
    filter_upwards [eventually_all.mpr same] with j hj
    exact congrArg F (Prod.ext rfl (funext fun i => (hj i).symm))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (8*(‖F‖+1)*(Fintype.card K+1))
  have p : 0 < δ := by unfold δ; positivity
  choose B bound using fun i : K => entry_bound T r o c d v D (w i).1 p
  obtain ⟨j,lj,bj⟩ := ((Metric.tendsto_nhds.mp l (ε/3) (by positivity)).and
    (eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (B i))).exists
  have vj := compact j
  have conv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ vj.forall_aemeasurable
    vj.aemeasurable_limit).mp vj F
  filter_upwards [Metric.tendsto_nhds.mp conv (ε/3) (by positivity)] with n hn
  let bad (i : K) := {p : Score × Noises v n | B i <
    ‖(selected T r o c d (generate v D n p) (w i).1).2.2‖}
  have prob : (gaussian d v n).real (⋃ i, bad i) ≤ Fintype.card K * δ := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => bound i n).trans ?_)
    simp
  have same (p : Score × Noises v n) (hp : p ∉ ⋃ i, bad i) :
      H f (generate v D n p) = H (t j) (generate v D n p) := by
    refine Prod.ext rfl (funext fun i => ?_)
    let x := generate v D n p
    let s := shift d (b i) x.1.1
    let L := (x.2 (e i)).2.2 (index (S i) s)
    have h : ‖L.2.2‖ ≤ B i := le_of_not_gt fun h => hp (mem_iUnion.mpr ⟨i,h⟩)
    have one (k l : Fin L.1) : EdgeMixed.cutoff j (L.2.2 k l) = 1 :=
      (EdgeMixed.cutoff j).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (((norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ k).trans h)).trans
          ((bj i).trans (le_add_of_nonneg_right zero_le_one))))
    change readPair (f i) s L = readPair (trim j (f i)) s L
    simp [readPair,trim,one]
  have gap := mean_close (P := gaussian d v n)
    (X := F ∘ H f ∘ generate v D n) (Y := F ∘ H (t j) ∘ generate v D n)
    (F.continuous.measurable.comp ((m _ cf).comp (generate_meas v D n)))
    (F.continuous.measurable.comp ((m _ (ct j)).comp (generate_meas v D n)))
    (δ := 0) le_rfl (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := ⋃ i, bad i) fun x hx => by simp [same x hx]
  have val : 8*(‖F‖+1)*(Fintype.card K+1)*δ = ε := by unfold δ; field_simp
  have sm : 2*‖F‖*(gaussian d v n).real (⋃ i, bad i) < ε/3 := by
    refine (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ 2*‖F‖)).trans_lt ?_
    nlinarith [mul_nonneg (show 0 ≤ (Fintype.card K:ℝ)*δ by positivity) (norm_nonneg F),
      mul_nonneg (norm_nonneg F) p.le,show 0 ≤ (Fintype.card K:ℝ)*δ by positivity]
  rw [zero_add,← Real.dist_eq] at gap
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (gap.trans_lt sm) hn) lj).trans_eq (by ring))

include ok nr in
/-- The canonical experiment converges along every size with the same
disk-list tests as the graph, using the same Gaussian sample in every read. -/
theorem ginibre_lists
    (clear : ∀ i, ∀ᵐ x ∂experiment d v D, Clear (T i).R (selected T r o c d x i)) :
    TendstoInDistribution (fun n => result T ∘ limitData T r o c d a q ∘ generate v D n) atTop
      (result T ∘ limitData T r o c d a q) (gaussian d v) (experiment d v D) := by
  exact test_law T (X := fun n => limitData T r o c d a q ∘ generate v D n)
    (Y := limitData T r o c d a q) (fun n => (limit_meas T r o c d a q).comp (generate_meas v D n))
    (limit_meas T r o c d a q) (ae_all_iff.mpr fun i => (law_simple T r o c d D nr i).and (clear i))
    (fun _ _ w => gaussian_reads T r o c d v D a q ok nr w)

end SparseEdge.Bulk.JointEdge.Disk
