module

public import SparseEdge.Noise.TraceDefect
public import SparseEdge.Noise.TraceLists

@[expose] public section


/-! # Measurability and integrability of the exchangeable observable -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real Topology
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T : ℝ} (S : Trial d n L) {f ψ : ℝ → ℝ}

lemma full_meas (i j : Fin (n+1)) : Measurable fun x => S.full x i j :=
  ((measurable_of_finite fun A => core d S.p S.z A i j).comp measurable_fst).add
    ((perturb_meas S.F _ i j).comp measurable_snd)

lemma X_meas (i : Fin (n+1)) : Measurable (S.X i) :=
  Complex.measurable_im.comp (measurable_res S.full_meas (.inl i) (.inl i))

lemma b_meas : Measurable S.b := (measurable_reg S.full_meas).div_const _

lemma whole_meas : MeasurableSet S.whole := by
  simp only [whole,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (S.X_meas i)
    (measurable_const.mul ((measurable_const.add S.b_meas).add_const _))

lemma bad_meas (k : Fin (n+1)) : MeasurableSet (S.bad k) :=
  (((remove_law (d := d) S.s S.F k).measurable S.good_meas).compl).union S.whole_meas.compl

lemma site_bad (k : Fin (n+1)) : S.prob.real (S.bad k) ≤ 3*L/size n := by
  have one : S.prob.real (remove S.F k ⁻¹' S.goodᶜ) ≤ 2*L/size n := by
    unfold prob
    rw [(remove_law S.s S.F k).measureReal_preimage S.good_meas.compl.nullMeasurableSet]
    exact S.bad_prob
  have two : S.prob.real S.wholeᶜ ≤ L/size n := by
    refine (measureReal_mono ?_).trans (S.diag (n+1) le_rfl S.p S.edges S.η S.ηp S.F S.intensity S.admissible)
    intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, S.X i x ≤ L*(S.h+S.b x+S.η) from hx)
    refine ⟨.inl i,lt_of_eq_of_lt ?_ (not_le.mp hi)⟩
    rw [add_div]; rfl
  exact (measureReal_union_le (remove S.F k ⁻¹' S.goodᶜ) S.wholeᶜ).trans
    ((add_le_add one two).trans_eq (by ring))

private lemma jet_meas {X : Type*} [MeasurableSpace X] {b : X → ℝ}
    (h : ∀ t, 0 ≤ t → ∃ a σ, Jet a σ f t) (hb : Measurable b) (b0 : ∀ x, 0 ≤ b x) :
    Measurable fun x => f (b x) := by
  have c : Continuous fun x : ℝ => f (max x 0) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨a,s,j⟩ := h (max x 0) (le_max_right _ _)
    have t : Tendsto (fun y : ℝ => |max y 0-max x 0|) (𝓝 x) (𝓝 0) := by
      simpa using (show Continuous (fun y : ℝ => |max y 0-max x 0|) by fun_prop).tendsto x
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have u := ((t.div_const s).const_mul a).const_mul 2
    simp only [zero_div,mul_zero] at u
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ u
    filter_upwards [t.eventually_le_const (half_pos j.pos)] with y hy
    rw [Real.dist_eq]
    exact j.lip (le_max_right _ _) hy
  have e : (fun x => f (max x 0)) ∘ b = fun x => f (b x) := funext fun x => by simp [max_eq_left (b0 x)]
  exact e ▸ c.measurable.comp hb

variable {S} (E : S.Tests a T f ψ)
include E

lemma Tests.outer_meas (k : Fin (n+1)) : Measurable (S.outer f ψ k) := by
  have mf := jet_meas (f := f) (fun t ht => ⟨_,_,E.first t ht⟩) S.b_meas fun _ => S.b0
  have mp := jet_meas (f := ψ) (fun t ht => ⟨_,_,E.second t ht⟩) S.b_meas fun _ => S.b0
  have mD : Measurable S.D' := (Finset.measurable_sum _ fun j _ => (S.X_meas j).pow_const 2).div_const _
  exact (measurable_const.indicator S.whole_meas).mul
    ((mf.mul ((S.X_meas k).sub S.b_meas)).add (mp.mul (mD.sub ((S.X_meas k).pow_const 2))))

lemma Tests.outer_bound (k : Fin (n+1)) (x : Draw (n+1) S.F) : |S.outer f ψ k x| ≤ L^4/S.r^2 := by
  by_cases h : S.B (remove S.F k x) ≤ 2*T
  · exact (E.outer_crude h).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos S.rp _)
      (pow_le_pow_left₀ S.rp.le r_le 2))
  have h' := (abs_le.mp (gap_le (S := S) (k := k) (x := x))).1
  have w := E.zero (S.b x) (by linarith [E.root,S.order.2.1,S.rp])
  simp only [outer,w.1,w.2,zero_mul,add_zero,mul_zero,abs_zero]
  positivity

lemma Tests.outer_integrable (k : Fin (n+1)) : Integrable (S.outer f ψ k) S.prob :=
  Integrable.of_bound (E.outer_meas k).aestronglyMeasurable _ (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact E.outer_bound k x)

end SparseEdge.TraceLaw.Noisy.Trial
