module

public import SparseEdge.Bulk.EdgeRealMove
public import SparseEdge.Bulk.EdgeMixMean

@[expose] public section


/-! # Joint comparison, allowing real and circular directions on one graph -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift EdgeCompare EdgeCanonical EdgeIndependent Perron Own Nearby

variable {Γ I J : Type*} [Fintype Γ] [Fintype I] [Fintype J]

def pack (x : Score × (J ⊕ I → ℝ)) : Data J I :=
  ((x.1,fun j => x.2 (.inl j)),fun i => x.2 (.inr i))

lemma pack_lip : LipschitzWith 1 (pack (J := J) (I := I)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le (le_max_left _ _) ((dist_pi_le_iff dist_nonneg).2 fun j =>
    (dist_le_pi_dist x.2 y.2 (.inl j)).trans (le_max_right _ _)))
    ((dist_pi_le_iff dist_nonneg).2 fun i => (dist_le_pi_dist x.2 y.2 (.inr i)).trans (le_max_right _ _))

def unpack (x : Fin 2 ⊕ J ⊕ I → ℝ) : Score × (J ⊕ I → ℝ) :=
  ((x (.inl 0),x (.inl 1)),fun i => x (.inr i))

lemma unpack_lip : LipschitzWith 1 (unpack (J := J) (I := I)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le (dist_le_pi_dist x y (.inl 0)) (dist_le_pi_dist x y (.inl 1)))
    ((dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (.inr j))

def tests (d : ℝ) (v : Γ → ℂ) (a : J → Γ) (g : J → ℂ → ℝ) (b : J → Bool)
    (r : I → Γ) (f : I → TestFn) (own : I → Bool) (x : Record Γ (Fin 2)) : J ⊕ I → ℝ :=
  Sum.elim (fun j => realAt d v (a j) (g j) (b j) x) (fun i => pairAt d v (r i) (f i) (own i) x)

def graphBase (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (g : J → ℂ → ℝ) (b : J → Bool)
    (n : ℕ) (A : Sample n) : Base J :=
  ((perron d A,graphScore d n A),fun j => statistic (g j) (centerPoints d (z n (a j)) (b j) A))

def modelBase (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) (a : J → Γ) (g : J → ℂ → ℝ) (b : J → Bool)
    (n : ℕ) (ω : Sample n × Noises v (m n)) : Base J :=
  (EdgeIndependent.score d n ω.1,fun j => realAt d v (a j) (g j) (b j) (referenceRecord d v m n ω))

variable [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ} (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
  (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m) (a : J → Γ) {g : J → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : J → Bool)
  (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (own : I → Bool)

include hd hv distinct size tg

omit [Fintype J] in
lemma model_meas (n : ℕ) : Measurable (modelBase d v m a g b n) :=
  ((Measurable.of_discrete (f := EdgeIndependent.score d n)).comp measurable_fst).prodMk
    (Measurable.of_eval fun j => measurable_real hd hv distinct size (a j) (tg j) (b j) n)

include cf

omit [Fintype J] [Fintype I] in
lemma meas_tests (n : ℕ) : Measurable (tests d v a g b r f own ∘ referenceRecord d v m n) := by
  have h := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl j => exact measurable_real hd hv distinct size (a j) (tg j) (b j) n
  | inr j =>
    have c : Continuous (recenter d (own j)) := by unfold recenter; split <;> fun_prop
    exact measurable_pairs (cf j) measurable_const
      (c.measurable.comp ((measurable_pi_apply 0).comp (modelScores_measurable d v m n)))
      measurable_const (h.measurable_pencil n (r j)) measurable_const

omit [Fintype J] [Fintype I] [Fintype Γ] [DecidableEq Γ] hd hv distinct size tg in
lemma meas_canonical (n : ℕ) : Measurable (canonicalValues d v m r f own n) := by
  refine Measurable.of_eval fun i => ?_
  have mq := (edge_input (Limit.symmetry_cases (v (r i))) tendsto_id).measurable_pencil (m n) ()
  exact measurable_pairs (cf i) measurable_const
    ((Measurable.of_discrete (f := fun A : Sample n =>
      if own i then (0:ℂ) else ((common d 1 n A/(2*√((d:ℝ)/(d-1))) : ℝ):ℂ))).comp measurable_fst)
    measurable_const (mq.comp ((measurable_pi_apply (r i)).comp measurable_snd)) measurable_const

include hz lim real sf

set_option maxHeartbeats 900000 in
theorem compare [Nonempty Γ] (nr : ∀ i, (v (r i)).im ≠ 0)
    (F : Data J I →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ A, F (graphBase d z a g b n A,graphValues d z r f own n A) ∂graphLaw d n-
      ∫ ω, F (modelBase d v m a g b n ω,canonicalValues d v m r f own n ω) ∂modelLaw d v m n) atTop (𝓝 0) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  let t := tests d v a g b r f own
  let T := F.compContinuous ⟨pack,pack_lip.continuous⟩
  have lt : LipschitzWith (L*1) T := hF.comp pack_lip
  let U := T.compContinuous ⟨unpack,unpack_lip.continuous⟩
  let u : Fin 2 ⊕ J ⊕ I → Record Γ (Fin 2) → ℝ := Sum.elim (fun j x => x.1 j) (fun i x => t x i)
  have mt := meas_tests hd hv distinct size a tg b r cf own
  have key := transfer_tests h h' (fun _ => .of_discrete) (modelScores_measurable d v m)
    (graph_compare_counts hd hv distinct z hz lim real size) u (fun _ _ => .of_discrete)
    (fun n => Sum.rec (fun j => (measurable_pi_apply j).comp (modelScores_measurable d v m n))
      (fun i => (measurable_pi_apply i).comp (mt n)))
    (Sum.rec (fun j => (Probe.aux j).readable)
      (Sum.rec (fun j => read_real hd hv distinct z hz lim real size (a j) (tg j) (b j))
        (fun i => read_pair hd hv distinct z hz lim real size _ (nr i) (cf i) (sf i) (own i)))) U (lt.comp unpack_lip)
  have left := perturb_mean (P := graphLaw d)
    (X := fun n A => Sum.elim (graphBase d z a g b n A).2 (graphValues d z r f own n A))
    (Y := fun n => t ∘ graphRecord d z n) (Z := fun n A => (perron d A,graphScore d n A))
    (fun _ => .of_discrete) (fun _ => .of_discrete) (fun _ => .of_discrete)
    (Sum.rec (fun j => point_move hd hv distinct z hz lim real (a j) (tg j) (b j))
      (fun i => by
        simpa only [graphValues,graphRecord,tests,Sum.elim_inr, Function.comp_apply,pairAt,
          PairPerturb.graphRecord,Probe.record,scores,PairPerturb.ratio,PairPerturb.center,recenter,one_div,
          Matrix.cons_val_zero] using! PairPerturb.graph hd hv distinct z hz lim real (r i) (own i) (cf i) (sf i))) T lt
  have mb := model_meas hd hv distinct size a tg b
  have right := perturb_mean (P := modelLaw d v m)
    (X := fun n => t ∘ referenceRecord d v m n)
    (Y := fun n ω => Sum.elim (modelBase d v m a g b n ω).2 (canonicalValues d v m r f own n ω))
    (Z := fun n ω => EdgeIndependent.score d n ω.1) mt
    (fun n => Measurable.of_eval (Sum.rec (fun j => (measurable_pi_apply j).comp (mb n).snd)
      (fun i => (measurable_pi_apply i).comp (meas_canonical (d := d) (v := v) (m := m) r cf own n))))
    (fun n => (mb n).fst)
    (Sum.rec (fun _ => by simpa [t,tests,modelBase] using (tendsto_const_nhds (x := (0:ℝ)) (f := inProbability (modelLaw d v m) atTop)))
      (fun i => by
        simpa only [tests,Sum.elim_inr,Function.comp_apply,pairAt,recenter,canonicalValues,referenceRecord,PairPerturb.referenceRecord,
          Probe.record,modelScores,PairPerturb.ratio,PairPerturb.center,PairPerturb.translated,
          one_div,Matrix.cons_val_zero] using! PairPerturb.model hd hv size (r i) (own i) (cf i) (sf i))) T lt
  have step := (left.add key).add right
  rw [add_zero,add_zero] at step
  refine step.congr fun n => ?_
  exact (show ∀ a b c d : ℝ, a-b+(b-c)+(c-d) = a-d by intros; ring) _ _ _ _

end SparseEdge.Bulk.EdgeMixed
