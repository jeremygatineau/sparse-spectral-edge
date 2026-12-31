module

public import SparseEdge.Limit.PairPerturbTight

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.PairPerturb
open Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby Walks Perron Own WindowPencil

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}

abbrev ratio (d : ℝ≥0) : ℝ := (d:ℝ)/(d-1)
def center (own : Bool) (x : ℝ) : ℂ := if own then -(x:ℂ) else 0

lemma center_lim {a : ℕ → ℝ} {x : ℝ} (own : Bool) (h : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => center own (a n)) atTop (𝓝 (center own x)) := by
  cases own
  · exact tendsto_const_nhds
  exact ((Complex.continuous_ofReal.tendsto x).comp h).neg

lemma close_real {a b c : ℕ → ℝ} {x : ℝ}
    (hb : Tendsto b atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, |a n-b n| ≤ c n) : Tendsto a atTop (𝓝 x) := by
  have t : Tendsto (fun n => a n-b n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) e hc
  simpa using t.add hb

lemma own_lim (hd : 1 < (d:ℝ)) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (A : ∀ n, Sample (s n)) {x : ℝ} (hx : Tendsto (fun n => perron d (A n)) atTop (𝓝 x)) :
    Tendsto (fun n => ownShift d (A n)) atTop (𝓝 (x/(2*√(ratio d)))) := by
  have root := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs)
  exact close_real (hx.div_const _) ((hx.pow 2).div_atTop (root.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
    ((hs.eventually_gt_atTop 0).mono fun n hn => ownShift_close hd hn _)

set_option maxHeartbeats 800000 in
theorem graph (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (i : Γ) (own : Bool) {f : PairParam → ℝ} (cf : Continuous f) (hf : HasCompactSupport f) :
    Tendsto (fun x : Σ n, Sample n =>
      pairs f (conj (z x.1 i)/(√(ratio d):ℂ)) (center own (ownShift d x.2)) (1/(√(ratio d):ℂ))
        ((graphRecord d z x.1 x.2).2 i) -
      pairs f (conj (v i)/(√(ratio d):ℂ)) (center own (perron d x.2/(2*√(ratio d)))) (1/(√(ratio d):ℂ))
        ((graphRecord d z x.1 x.2).2 i)) (inProbability (graphLaw d) atTop) (𝓝 0) := by
  obtain ⟨_,input⟩ := graph_inputs hd hv distinct z hz lim real (even_sized hd) 0 0 0
  have c0 : 0 < ratio d := div_pos (by linarith) (by linarith)
  have h : (√(ratio d):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c0).ne'
  have u := div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero : ‖v i‖ ≠ 0))) h
  refine by_score (P := graphLaw d) (A := fun n ω => (graphRecord d z n ω).2 i)
    (Y := fun n ω => pairs f (conj (z n i)/(√(ratio d):ℂ)) (center own (ownShift d ω)) (1/(√(ratio d):ℂ))
        ((graphRecord d z n ω).2 i) -
      pairs f (conj (v i)/(√(ratio d):ℂ)) (center own (perron d ω/(2*√(ratio d)))) (1/(√(ratio d):ℂ))
        ((graphRecord d z n ω).2 i))
    (X := fun _ A => perron d A) (graph_scores_tight hd hv distinct 0) (tight_of_input input i) ?_
  intro s ω hs x hx bound
  have a := center_lim own (own_lim hd hs ω hx)
  have b := center_lim own (hx.div_const (2*√(ratio d)))
  have t := ((Complex.continuous_conj.tendsto _).comp ((lim i).comp hs)).div_const (√(ratio d):ℂ)
  have result := compare (A := fun n => (graphRecord d z (s n) (ω n)).2 i) cf hf bound u (div_ne_zero one_ne_zero h)
    (t.prodMk_nhds (a.prodMk_nhds tendsto_const_nhds))
    (tendsto_const_nhds.prodMk_nhds (b.prodMk_nhds tendsto_const_nhds))
  exact result
end SparseEdge.Limit.PairPerturb
