module

public import SparseEdge.Limit.PairPerturbGraph

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.PairPerturb
open Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby Walks Perron Own WindowPencil

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

def translated (own : Bool) (x : ℝ) : ℂ := if own then 0 else (x:ℂ)

lemma dil_lim (hd : 1 < (d:ℝ)) (size : Sized d m) :
    Tendsto (fun n => (dilation (time n) (ratio d) (m n):ℂ)) atTop (𝓝 1) := by
  have hm := sized_large hd size
  have c0 : 0 < ratio d := div_pos (by linarith) (by linarith)
  have t : Tendsto (fun n => dilation (time n) (ratio d) (m n)) atTop (𝓝 1) :=
    close_real tendsto_const_nhds ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop 1)
      ((hm.eventually_gt_atTop 0).mono fun n hn => dilation_near (time_pos n) c0 hn (size n))
  simpa only [Complex.ofReal_one,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp t

lemma drift_lim (hd : 1 < (d:ℝ)) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (A : ∀ n, Sample (s n)) {x : ℝ} (hx : Tendsto (fun n => common d 1 (s n) (A n)) atTop (𝓝 x)) :
    Tendsto (fun n => drift (time (s n)) (ratio d) (radial d 1 (s n) (A n))) atTop
      (𝓝 (x/(2*√(ratio d)))) := by
  have t : Tendsto (fun n => radial d 1 (s n) (A n)) atTop (𝓝 x) := by
    refine hx.congr' ?_
    filter_upwards [hx.abs.eventually_le_const (show |x| < |x|+1 by linarith),
      (tendsto_natCast_atTop_atTop.comp ((cutoff_large hd (norm_one (α := ℂ))).comp hs)).eventually_ge_atTop
        (|x|+1)] with n a b
    exact (ite_eq_left (a.trans b)).symm
  have z := ((((t.pow 2).const_mul 2).div_atTop (time_large.comp hs)).div_const (√(ratio d)))
  rw [zero_div] at z
  refine close_real (t.div_const _) z ?_
  filter_upwards [(time_large.comp hs).eventually_ge_atTop 16] with n hn
  exact drift_near (time_pos _) (root_time hn (radial_le d 1 _ _)).2.1

set_option maxHeartbeats 800000 in
theorem model (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1) (size : Sized d m)
    (i : Γ) (own : Bool) {f : PairParam → ℝ} (cf : Continuous f) (hf : HasCompactSupport f) :
    Tendsto (fun x : Σ n, Sample n × Noises v (m n) =>
      pairs f (conj (v i)/(√(ratio d):ℂ)) (center own (common d 1 x.1 x.2.1/(2*√(ratio d)))) (1/(√(ratio d):ℂ))
        ((referenceRecord d v m x.1 x.2).2 i) -
      pairs f 1 (translated own (common d 1 x.1 x.2.1/(2*√(ratio d)))) 1 (canonical v m i x.1 x.2))
        (inProbability (modelLaw d v m) atTop) (𝓝 0) := by
  refine by_score (P := modelLaw d v m) (A := canonical v m i)
    (Y := fun n ω => pairs f (conj (v i)/(√(ratio d):ℂ)) (center own (common d 1 n ω.1/(2*√(ratio d)))) (1/(√(ratio d):ℂ))
        ((referenceRecord d v m n ω).2 i) -
      pairs f 1 (translated own (common d 1 n ω.1/(2*√(ratio d)))) 1 (canonical v m i n ω))
    (X := fun n ω => common d 1 n ω.1) (model_scores_tight hd v m 0)
    (canonical_tight hd size i) ?_
  intro s ω hs x hx bound
  have c0 : 0 < ratio d := div_pos (by linarith) (by linarith)
  let p (n : ℕ) := common d 1 (s n) (ω n).1/(2*√(ratio d))
  let y := x/(2*√(ratio d))
  have tp : Tendsto p atTop (𝓝 y) := hx.div_const _
  have tr : Tendsto (fun n => translated own (p n)) atTop (𝓝 (translated own y)) := by
    cases own
    · exact (Complex.continuous_ofReal.tendsto _).comp tp
    exact tendsto_const_nhds
  have td := (dil_lim hd size).comp hs
  have t := drift_lim hd hs (fun n => (ω n).1) hx
  have tb := ((Complex.continuous_ofReal.tendsto _).comp t).add (center_lim own tp)
  rw [show (y:ℂ)+center own y = translated own y by cases own <;> simp [center,translated]] at tb
  have result := compare (A := fun n => canonical v m i (s n) (ω n)) cf hf bound one_ne_zero one_ne_zero (td.prodMk_nhds (tb.prodMk_nhds td))
    (tendsto_const_nhds.prodMk_nhds (tr.prodMk_nhds tendsto_const_nhds))
  refine result.congr' ?_
  filter_upwards [(time_large.comp hs).eventually_ge_atTop 16, ((sized_large hd size).comp hs).eventually_gt_atTop 0]
    with n hn hm
  apply congrArg (fun a : ℝ => a - pairs f 1 (translated own (p n)) 1 (canonical v m i (s n) (ω n)))
  rw [one_div]
  exact (pairs_model f (center own (p n)) (time_pos (s n)) c0
    (root_time hn (radial_le d 1 _ (ω n).1)).2.2 hm (hv i) (symmetry (v i)) ((ω n).2 i)).symm
end SparseEdge.Limit.PairPerturb
