module

public import SparseEdge.Walks.PathCouplMoment
public import SparseEdge.Walks.PathCouplReturn
public import SparseEdge.Walks.Limit
public import SparseEdge.Perron.Tight

@[expose] public section


/-! # The original graph statistics and the paths of the retained graph -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Perron.PathCoupling
open Walks Walks.PathCoupling SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing

variable {d : ℝ}

abbrev retained (d : ℝ) (n : ℕ) := tilt d (time n) n
abbrev law (d : ℝ) (n : ℕ) := joint n (edgeProb d.toNNReal n) (retained d n)
abbrev coupled (d : ℝ) := inProbability (law d) atTop
abbrev Pair := Σ n, Sample n × Sample n

def original (w : Pair) : Σ n, Sample n := ⟨w.1,w.2.1⟩

lemma first (d : ℝ) : Tendsto original (coupled d) (sparse d) := by
  intro s hs
  change Tendsto (fun n => (law d n).real {A | original ⟨n,A⟩ ∉ s}) atTop (𝓝 0)
  change Tendsto (fun n => (bernoulliMatrix n (edgeProb d.toNNReal n)).real
    {A | (⟨n,A⟩ : Σ n, Sample n) ∉ s}) atTop (𝓝 0) at hs
  refine hs.congr fun n => ?_
  rw [← fst_map _ (retained d n), map_measureReal_apply measurable_fst (Set.toFinite _).measurableSet]
  rfl

def thinned (w : Pair) : Σ n, Sample n := ⟨w.1,w.2.2⟩

lemma second_projection (d : ℝ) :
    Tendsto thinned (coupled d) (inProbability (tiltedLaw d time) atTop) := by
  intro s hs
  change Tendsto (fun n => (law d n).real {A | thinned ⟨n,A⟩ ∉ s}) atTop (𝓝 0)
  change Tendsto (fun n => (bernoulliMatrix n (retained d n)).real
    {A | (⟨n,A⟩ : Σ n, Sample n) ∉ s}) atTop (𝓝 0) at hs
  refine hs.congr fun n => ?_
  rw [← snd_map (edgeProb d.toNNReal n) _, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]
  rfl

theorem coefficient (hd : 0 < d) (j : ℕ) :
    Tendsto (fun w : Pair => walkTerm d j (original w) - coeff d (retained d w.1) j w.2.2)
      (coupled d) (𝓝 0) := by
  have nest : ∀ᶠ n in atTop, retained d n ≤ edgeProb d.toNNReal n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
    change (retained d n : ℝ) ≤ (edgeProb d.toNNReal n : ℝ)
    rw [edgeProb_eq hd hn]
    exact tilt_le hd hn (time_pos n).le
  have a : Tendsto (fun w : Pair => coeff d (edgeProb d.toNNReal w.1) j w.2.1 -
      coeff d (retained d w.1) j w.2.2) (coupled d) (𝓝 0) :=
    vanish (coeff_limit hd (edgeProb_degree hd) (tilt_degree hd time_slow) nest j)
  have b := ((simple_near_walk hd j).comp (first d)).add a
  simpa only [Function.comp_def, original, sub_add_sub_cancel, add_zero] using b

theorem walks (hd : 0 < d) (k : ℕ) :
    Tendsto (fun w : Pair => walkStat d (d/w.1) k w.2.1 - partialSum d (retained d w.1) k w.2.2)
      (coupled d) (𝓝 0) := by
  simpa only [sum_const_zero, sum_sub_distrib, walkTerm, original, walkStat, mul_sum, partialSum] using
    tendsto_finsetSum (range k) (fun j _ => coefficient hd j)

theorem growth_ratio (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun w : Pair => growth d k w.2.1 - partialSum d (retained d w.1) k w.2.2)
      (coupled d) (𝓝 0) := by
  simpa only [Function.comp_def, original, sub_add_sub_cancel, add_zero] using
    ((growth_sub_walkStat_tendsto hd hk).comp (first d)).add (walks hd k)

theorem edge_score (hd : 0 < d) :
    Tendsto (fun w : Pair => score d (d/w.1) w.2.1 - √d * coeff d (retained d w.1) 0 w.2.2)
      (coupled d) (𝓝 0) := by
  have a := (walks hd 1).const_mul (√d)
  simpa [walkStat_one hd, partialSum, mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.2 hd).ne'] using a

theorem second_moment (hd : 1 < d) (n : ℕ) :
    ∫ A, (Z d (retained d n) A)^2 ∂tiltedLaw d time n ≤ 1/(d-1) :=
  tilted_second hd (time_pos n).le n

theorem tail_bound (hd : 1 < d) (n k : ℕ) :
    ∫ A, (Z d (retained d n) A - partialSum d (retained d n) k A)^2 ∂tiltedLaw d time n ≤
      (1/d)^k/(d-1) := by
  apply tail hd
  by_cases hn : d ≤ n
  · exact tilt_le (by linarith) hn (time_pos n).le
  · have : 0 < d := by linarith
    simp [tilt, hn]; positivity

private lemma tail_event (hd : 1 < d) {a η : ℝ} (ha : 0 < a)
    (k n : ℕ) (hk : (1/d)^k/(d-1) ≤ a^2*η) :
    (law d n).real {A | a < |Z d (retained d n) A.2 - partialSum d (retained d n) k A.2|} ≤ η := by
  let f := fun A : Sample n => Z d (retained d n) A - partialSum d (retained d n) k A
  change (law d n).real (Prod.snd ⁻¹' {A | a < |f A|}) ≤ η
  rw [← map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet, law, snd_map]
  have b := (mul_meas_ge_le_integral_of_nonneg (μ := tiltedLaw d time n)
    (.of_forall fun A => sq_nonneg (f A)) .of_finite (a^2)).trans ((tail_bound hd n k).trans hk)
  refine (measureReal_mono (s₂ := {A | a^2 ≤ f A^2}) fun A hA => ?_).trans
    (le_of_mul_le_mul_left b (by positivity))
  exact (pow_le_pow_left₀ ha.le (le_of_lt hA) 2).trans_eq (sq_abs _)

theorem perron_paths (hd : 1 < d) :
    Tendsto (fun w : Pair => perron d w.2.1 - Z d (retained d w.1) w.2.2) (coupled d) (𝓝 0) := by
  have d0 : 0 < d := by linarith
  refine Metric.tendsto_nhds.2 fun ε he => eventually_inProbability.2 ?_
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg, fun η hη => ?_⟩
  let a := ε/4
  have ha : 0 < a := by unfold a; positivity
  have b : 0 < η/4 := by positivity
  obtain ⟨k₀,hk₀⟩ := perron_near_walks hd ha b
  have pow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/d) (by positivity)
    ((div_lt_one d0).2 hd)).div_const (d-1)
  rw [zero_div] at pow
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop k₀).and (pow.eventually_le_const
    (show 0 < a^2*(η/4) by positivity))).exists
  have mid := eventually_inProbability.1 ((walks d0 k).abs.eventually_lt_const (show |(0:ℝ)| < a by simpa))
  filter_upwards [hk₀ k hk, mid.eventually_le_const b] with n h1 h2
  let U := {A : Sample n | a < |perron d A - walkStat d (d/n) k A|}
  let V := {A : Sample n × Sample n | ¬ |walkStat d (d/n) k A.1 - partialSum d (retained d n) k A.2| < a}
  let W := {A : Sample n × Sample n | a < |Z d (retained d n) A.2 - partialSum d (retained d n) k A.2|}
  have hU : (law d n).real (Prod.fst ⁻¹' U) ≤ η/4 := by
    rw [← map_measureReal_apply measurable_fst (Set.toFinite _).measurableSet, law, fst_map]
    exact h1
  have hV : (law d n).real V ≤ η/4 := h2
  have hW : (law d n).real W ≤ η/4 := tail_event hd ha k n hk'
  refine lt_of_le_of_lt (measureReal_mono (μ := law d n) (s₂ := (Prod.fst ⁻¹' U) ∪ V ∪ W) ?_)
    ((measureReal_union_le _ _).trans_lt ?_)
  · intro A hA
    by_contra bad
    simp only [Set.mem_union, Set.mem_preimage, U, V, W, Set.mem_ofPred_eq, not_or, not_lt, not_le] at bad
    apply hA
    rw [Real.dist_eq, sub_zero, abs_lt]
    obtain ⟨⟨u,v⟩,w⟩ := bad
    have u' := abs_le.mp u
    have v' := abs_lt.mp v
    have w' := abs_le.mp w
    change -ε < perron d A.1 - Z d (retained d n) A.2 ∧ perron d A.1 - Z d (retained d n) A.2 < ε
    unfold a at u' v' w'
    constructor <;> linarith
  · linarith [measureReal_union_le (μ := law d n) (Prod.fst ⁻¹' U) V]

end SparseEdge.Perron.PathCoupling
