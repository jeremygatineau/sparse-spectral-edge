module

public import SparseEdge.Bulk.EdgeCompare
public import SparseEdge.Limit.ParamRead
public import SparseEdge.Limit.PairSumUniform

@[expose] public section


/-! # The graph and the model with the same score-dependent centering

A test of two positions and the entry at that ordered pair includes both
the diagonal and off-diagonal marks. Each component of the list chooses
its own centering. The actual rotation and exact radius will be restored
by stability under affine changes.
-/
open MeasureTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeCompare
open Limit Eigen Assembly MicroLaw MicroLaw.Closing WindowPencil

variable {Γ I : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {m : ℕ → ℕ} (size : Sized d m)

def recenter (d : ℝ) (own : Bool) (p : ℝ) : ℂ := if own then -((p/(2*√(d/(d-1))) : ℝ):ℂ) else 0

def pairAt (d : ℝ) (v : Γ → ℂ) (i : Γ) (f : PairParam → ℝ) (own : Bool)
    (x : Record Γ (Fin 2)) : ℝ :=
  pairs f (conj (v i)/(√(d/(d-1)):ℂ)) (recenter d own (x.1 0)) (√(d/(d-1)):ℂ)⁻¹ (x.2 i)

include hd hv distinct hz lim real size in
theorem read_pair (i : Γ) (hi : (v i).im ≠ 0)
    {f : PairParam → ℝ} (cf : Continuous f) (sf : HasCompactSupport f) (own : Bool) :
    Readable (graphLaw d) (modelLaw d v m) (graphRecord d z) (referenceRecord d v m) (pairAt d v i f own) := by
  have c : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have hu : conj (v i)/(√((d:ℝ)/(d-1)):ℂ) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)))
      (by exact_mod_cast (Real.sqrt_pos.2 c).ne')
  let g (p : ℝ) := pairs f (conj (v i)/(√((d:ℝ)/(d-1)):ℂ))
    (recenter d own p) (√((d:ℝ)/(d-1)):ℂ)⁻¹
  refine param_readable i 0 g (graph_scores_tight hd hv distinct 0) (model_scores_tight hd v m 0) fun L _ => ?_
  obtain ⟨D,hD⟩ := pair_param_test cf sf hu (recenter d own)
    (by unfold recenter; cases own <;> simp <;> fun_prop) (√((d:ℝ)/(d-1)):ℂ)⁻¹ L
  obtain ⟨R,hR,clear⟩ := EdgeWindow.clear_radius d v (max D 0)
  obtain ⟨lt,pos⟩ := max_lt_iff.mp hR
  exact ⟨R,hD R lt,EdgeWindow.graph_probable hd hv distinct z hz lim real i hi edgeLaw_simple pos (clear i),
    EdgeWindow.model_probable hd hv distinct size (norm_one (α := ℂ)) i hi edgeLaw_simple pos (clear i)⟩

def observe (d : ℝ) (v : Γ → ℂ) (r : I → Γ) (f : I → PairParam → ℝ)
    (own : I → Bool) (x : Record Γ (Fin 2)) : (ℝ × ℝ) × (I → ℝ) :=
  ((x.1 0,x.1 1), fun j => pairAt d v (r j) (f j) (own j) x)

variable [Fintype I]

private def unpack (u : Fin 2 ⊕ I → ℝ) : (ℝ × ℝ) × (I → ℝ) :=
  ((u (.inl 0),u (.inl 1)),fun i => u (.inr i))

private lemma unpack_lip : LipschitzWith 1 (unpack (I := I)) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le (dist_le_pi_dist u v (.inl 0)) (dist_le_pi_dist u v (.inl 1)))
    ((dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist u v (.inr i))

include hd hv distinct hz lim real size in
theorem compare_pairs [Nonempty Γ] (r : I → Γ) (nr : ∀ j, (v (r j)).im ≠ 0)
    {f : I → PairParam → ℝ} (cf : ∀ j, Continuous (f j)) (sf : ∀ j, HasCompactSupport (f j))
    (own : I → Bool) (F : (ℝ × ℝ) × (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ A, F (observe d v r f own (graphRecord d z n A)) ∂graphLaw d n-
      ∫ ω, F (observe d v r f own (referenceRecord d v m n ω)) ∂modelLaw d v m n) atTop (𝓝 0) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  let g : Fin 2 ⊕ I → Record Γ (Fin 2) → ℝ :=
    Sum.elim (fun j x => x.1 j) (fun j => pairAt d v (r j) (f j) (own j))
  have c (j) : Continuous (recenter d (own j)) := by unfold recenter; split <;> fun_prop
  let G := F.compContinuous ⟨unpack,unpack_lip.continuous⟩
  refine transfer_tests h h' (fun _ => .of_discrete) (modelScores_measurable d v m)
    (graph_compare_counts hd hv distinct z hz lim real size) g ?_ ?_ ?_ G (hF.comp unpack_lip)
  · exact fun _ _ => .of_discrete
  · intro n i
    cases i with
    | inl j => exact (measurable_pi_apply j).comp (modelScores_measurable d v m n)
    | inr j =>
      exact measurable_pairs (cf j) measurable_const
        ((c j).measurable.comp ((measurable_pi_apply 0).comp (modelScores_measurable d v m n)))
        measurable_const (h'.measurable_pencil n (r j)) measurable_const
  · intro i
    cases i with
    | inl j => exact (Probe.aux j).readable
    | inr j => exact read_pair hd hv distinct z hz lim real size _ (nr j) (cf j) (sf j) (own j)

end SparseEdge.Bulk.EdgeCompare
