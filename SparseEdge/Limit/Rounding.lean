module

public import SparseEdge.Limit.Offset
public import SparseEdge.Limit.GraphMove
public import SparseEdge.Limit.Main

@[expose] public section


/-! # Cost of rounding the radius

The error probability for a trace is bounded by the probability of a point
near the new origin, up to an arbitrarily small additive error. -/

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Perron Own Walks

variable {Γ : Type*} {d : ℝ≥0} {v : Γ → ℂ} {n : ℕ}

lemma own_statistic (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1) (i : Γ) (hn : 0 < n)
    (A : Sample n) (f : ℂ → ℝ) :
    statistic f (ownPoints d (v i) A) =
      ((pencilZeros (graphPencil d v n i A) (graphSlope n i)).map fun w =>
        f (conj (v i)*(w-radiusOffset n (v i) √(perronRoot A/d))/(√((d:ℝ)/(d-1)) : ℝ))).sum := by
  rw [statistic_own d (hv i), graph_points hd v hn i]
  have one : conj (v i)*v i = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => congrArg f ?_)
  rw [ownShift, Real.sqrt_div (Nat.cast_nonneg n), radiusOffset]
  push_cast
  rw [mul_sub (conj (v i)), mul_left_comm (conj (v i)) _ (v i), one]
  ring

variable [Fintype Γ] [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
  (distinct : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ conj (v j))
include hd hv distinct

lemma perron_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ n, (graphLaw d n).real {A | L < |perron d A|} ≤ ε := by
  have h := own_joint_limit hd hv distinct (k := 0) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨S, hS, tS⟩ := tight_of_law (h.continuous_comp (g := fun x => x.1.1) (by fun_prop)) hε
  obtain ⟨L, b⟩ := hS.isBounded.exists_norm_le
  refine ⟨L, fun n => le_trans (measureReal_mono fun A hA => ?_) (tS n)⟩
  intro hs
  exact (not_lt.2 (b (perron d A) hs)) hA

/-- The exact configurations in the normalization of the joint limit. -/
def exactOwn (d : ℝ) (v : Γ → ℂ) (n : ℕ) (A : Sample n) : Γ → Cloud :=
  fun i => cloud (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*v i) A)

/-- A smooth majorant of the disk event suffices. No rate in r is required. -/
theorem rounding_cost (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (i : Γ) {b r ε τ : ℝ} (hb : 0 < b) (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ)
    {f : ℂ → ℝ} (pos : ∀ w, 0 ≤ f w) (major : ∀ w, ‖w‖ ≤ 3*r → f w = 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (graphLaw d n).real {A | τ < |(perronOwn d (z n) δ n A i).trace b - (exactOwn d (z n) n A i).trace b|} ≤
        ε + (graphLaw d n).real {A | 1 ≤ statistic f (ownPoints d (z n i) A)} := by
  obtain ⟨L, tL⟩ := perron_bound hd hv distinct (half_pos hε)
  obtain ⟨C, C0, tC⟩ := graph_move hd hv z hz converges real i L hr (half_pos hε)
  let a := b / ((d:ℝ)/(d-1))^(-(1/4):ℝ)
  have a0 : 0 < a := div_pos hb (Real.rpow_pos_of_pos (ratio_pos hd) _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < τ/(a^2*C) by positivity))]
    with δ (δ0 : 0 < δ) δr δ1 δτ
  filter_upwards [tC, eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*(L+1))] with n hC hn hn'
  have bad := (measureReal_union_le _ _).trans (add_le_add (tL n) hC)
  rw [add_halves] at bad
  refine le_trans (measureReal_mono fun A hA => ?_)
    ((measureReal_union_le _ _).trans (add_le_add bad le_rfl))
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at h
  obtain ⟨⟨hL, good⟩, miss⟩ := h
  let u := radiusOffset n (z n i) √(perronRoot A/d)
  have far : ∀ w ∈ pencilZeros (graphPencil d (z n) n i A) (graphSlope n i), 3*r ≤ ‖w-u‖ := by
    intro w hw
    by_contra! near
    apply miss
    rw [own_statistic hd (hz n) i hn]
    obtain ⟨s, e⟩ := Multiset.exists_cons_of_mem hw
    rw [e, Multiset.map_cons, Multiset.sum_cons, major]
    · exact le_add_of_nonneg_right (Multiset.sum_nonneg (by simpa using fun x (_ : x ∈ s) => pos _))
    · have one : 1 ≤ √((d:ℝ)/(d-1)) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
      rw [norm_div, norm_mul, RingHomIsometric.norm_map, hz, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_self (norm_nonneg _) one).trans near.le
  have dist := offset_dist (hz n i) hd hL hn' δ0 δ1.le
  have est := good u ((offset_bound (hz n i) hd A).trans hL) far _ (dist.trans δr.le) a a0
  rw [Set.mem_ofPred_eq, perronOwn, exactOwn, radius_trace hd hn (z n) i A _ hb, radius_trace hd hn (z n) i A _ hb] at hA
  exact hA.not_ge (est.trans ((mul_le_mul_of_nonneg_left dist (by positivity)).trans
    ((le_div_iff₀' (by positivity : 0 < a^2*C)).1 δτ.le)))

end SparseEdge.Limit
