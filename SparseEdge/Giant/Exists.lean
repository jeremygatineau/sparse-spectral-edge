module

public import SparseEdge.Giant.Digraph
public import SparseEdge.Own.Points
public import SparseEdge.Perron.Limit

@[expose] public section


/-! # A supercritical graph has a branching vertex

If no vertex is branching, then every strong component is a cycle or a point and every eigenvalue of the adjacency
matrix has modulus at most one (`eigenvalue_le`). For the proof follow the support of an eigenvector to a strong
component which it cannot leave. There each vertex has only one successor in the support, so at a vertex where the
eigenvector is maximal |l| ≤ 1. For d > 1 the largest eigenvalue is close to d, so with high probability there is a
branching vertex (`branching_likely`). -/
open Finset Matrix Relation MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Perron
variable {n : ℕ} {A : Sample n}

/-- **Without branching vertices the eigenvalues are bounded by one.** -/
theorem eigenvalue_le (h : ∀ v, ¬Branching A v) {l : ℂ} (hl : l ∈ spectrum ℂ (cx (adjacency A))) : ‖l‖ ≤ 1 := by
  classical
  obtain ⟨f, f0, hf⟩ : ∃ f : Fin n → ℂ, f ≠ 0 ∧ cx (adjacency A) *ᵥ f = l • f := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hl
    obtain ⟨f, hf⟩ := hl.exists_hasEigenvector
    exact ⟨f, hf.2, by simpa using hf.apply_eq_smul⟩
  have eq (i) : l*f i = ∑ j, if A i j then f j else 0 := by
    have := congrFun hf i
    simp only [mulVec, dotProduct, Matrix.map_apply, adjacency, of_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
  let r (i j : Fin n) : Prop := A i j ∧ f j ≠ 0
  let D (i : Fin n) : Finset (Fin n) := {j | ReflTransGen r i j}
  -- a vertex of the support from which as few vertices as possible are reached
  obtain ⟨w, hw, least⟩ := exists_min_image ({i | f i ≠ 0} : Finset (Fin n)) (fun i => #(D i))
    (by obtain ⟨i, hi⟩ := Function.ne_iff.1 f0; exact ⟨i, by simpa using hi⟩)
  have back {i} (hi : ReflTransGen r w i) (fi : f i ≠ 0) : ReflTransGen r i w := by
    have sub : D i ⊆ D w := fun j hj => by simp only [D, mem_filter_univ] at hj ⊢; exact hi.trans hj
    have := eq_of_subset_of_card_le sub (least i (by simpa using fi))
    have m : w ∈ D i := by rw [this]; simp [D, ReflTransGen.refl]
    simpa [D] using m
  have sup {i} (hi : ReflTransGen r w i) : f i ≠ 0 := by
    cases hi with
    | refl => simpa using hw
    | tail _ e => exact e.2
  have real {i j} (hi : ReflTransGen r i j) : Reach A i j := by
    induction hi with
    | refl => exact .refl _ _
    | tail _ e ih => exact ih.trans (.edge e.1)
  obtain ⟨m, hm, big⟩ := exists_max_image (D w) (fun i => ‖f i‖) ⟨w, by simp [D, ReflTransGen.refl]⟩
  have hm : ReflTransGen r w m := by simpa [D] using hm
  have fm := norm_pos_iff.2 (sup hm)
  -- only one successor of m is in the support
  have one : ‖∑ j, if A m j then f j else 0‖ ≤ ‖f m‖ := by
    by_cases c : ∃ j, r m j
    · obtain ⟨j, hj⟩ := c
      rw [sum_eq_single j (fun k _ ne => ?_) (by simp), ite_eq_left hj.1]
      · exact big j (by simpa [D] using hm.tail hj)
      · by_contra e
        have hk : r m k := by by_cases a : A m k <;> simp_all [r]
        have b {i} (hi : r m i) : Reach A i m := real ((back (hm.tail hi) hi.2).trans hm)
        exact h m ⟨k, j, ne, hk.1, hj.1, b hk, b hj⟩
    · rw [sum_eq_zero fun j _ => ?_, norm_zero]
      · exact fm.le
      · by_contra e
        exact c ⟨j, by by_cases a : A m j <;> simp_all [r]⟩
  rw [← eq, norm_mul] at one
  exact le_of_mul_le_mul_right (by linarith) fm

/-- **With high probability there is a branching vertex.** -/
theorem branching_likely {d : ℝ} (hd : 1 < d) : ∀ᶠ x in sparse d, ∃ v, Branching x.2 v := by
  lift d to ℝ≥0 using by linarith
  refine eventually_inProbability.2 (tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun q hq => ?_⟩)
  have limit : TendstoInDistribution (fun n (A : Sample n) => perron d A) atTop id
      (fun n => bernoulliMatrix n (edgeProb d n)) (gaussianReal 0 (1/((d:ℝ)-1)).toNNReal) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ => Measurable.of_discrete.aemeasurable)
      aemeasurable_id).2 fun g => perron_gaussian hd g
  obtain ⟨S, hS, tS⟩ := tight_of_law limit (half_pos hq)
  obtain ⟨K, hK'⟩ := hS.isBounded.exists_norm_le
  have hK (n) : (bernoulliMatrix n (edgeProb d n)).real {A | K < |perron d A|} ≤ q/2 :=
    (measureReal_mono (s₂ := {A | perron d A ∉ S}) fun A hA h => not_lt.2 (hK' _ h) hA).trans (tS n)
  have l : Tendsto (fun n : ℕ => K/√(n:ℝ)) atTop (𝓝 0) := sqrt_atTop.const_div_atTop K
  filter_upwards [eventually_gt_atTop 0, l.eventually_lt_const (show 0 < 1-1/(d:ℝ) by
    rw [sub_pos, div_lt_one] <;> linarith)] with n n0 small
  have law : (d:ℝ).toNNReal = d := Real.toNNReal_coe
  simp only [law]
  refine ((measureReal_mono fun A hA => ?_).trans (hK n)).trans_lt (half_lt_self hq)
  obtain ⟨l, hl, e, -⟩ := exists_perronRoot n0 A
  have one := eigenvalue_le (not_exists.1 hA) hl
  rw [← e] at one
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n0)
  have : perronRoot A/d ≤ 1/d := div_le_div_of_nonneg_right one d.2
  change K < |√n*(perronRoot A/d-1)|
  rw [abs_mul, abs_of_pos s0, abs_sub_comm]
  rw [div_lt_iff₀ s0] at small
  calc K < √n*(1-1/d) := by linarith
    _ ≤ √n*|1-perronRoot A/d| := by gcongr; exact le_trans (by linarith) (le_abs_self _)

end SparseEdge.Giant
