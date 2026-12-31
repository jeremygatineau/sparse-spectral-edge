module

public import SparseEdge.Limit.Matched

@[expose] public section


open Matrix Metric Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby Resolvent
variable {k : ℕ} {R r : ℝ} {w : Fin k → ℂ}

namespace MatchedList
variable (A : MatchedList k R w) {s : ℕ → ℕ} {F : ℂ → ℂ → ℂ}

structure KernelLimit (r : ℝ) (s : ℕ → ℕ) (F : ℂ → ℂ → ℂ) : Prop where
  hol : AnalyticKernel r F
  cont : ContinuousOn (fun x : ℂ × ℂ => F x.1 x.2) (kernelDisk r)
  conv : TendstoUniformlyOn (fun n x => gramKernel (A.U (s n)) x.1 x.2)
    (fun x => F x.1 x.2) atTop (kernelDisk r)

lemma extract (hr : 0 < r) (lt : r < R) (s : ℕ → ℕ) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ F, A.KernelLimit r (s ∘ t) F := by
  obtain ⟨t,ht,F,hol,conv⟩ := cleared_compact (d := A.m ∘ s) (fun i => A.Q (s i)) (A.l ∘ s) hr lt
    (fun i => A.hl (s i)) (k := k) (fun i => by simp [Function.comp_apply, A.roots]) (fun i => A.mass (s i))
  refine ⟨t,ht,F,hol,conv.continuousOn (Eventually.frequently (.of_forall fun n => ?_)),conv⟩
  intro x hx
  have p : ‖x.1‖ ≤ r ∧ ‖x.2‖ ≤ r := max_le_iff.mp (mem_closedBall_zero_iff.mp hx)
  have c (z : ℂ) (hz : ‖z‖ ≤ r) : ContinuousAt (A.U (s (t n))) z :=
    (clearedInverse_diff _ _ _ (A.hl _)).continuousOn.continuousAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (hz.trans_lt lt)))
  have a := (c _ p.1).comp (continuous_fst.continuousAt (x := x))
  have b := (c (conj x.2) (by simpa using p.2)).comp Complex.continuous_conj.continuousAt
  have b := b.comp (continuous_snd.continuousAt (x := x))
  exact (continuous_id.matrix_trace.continuousAt.comp (a.mul
    (continuous_id.matrix_conjTranspose.continuousAt.comp b))).continuousWithinAt

variable {A}
lemma KernelLimit.subseq (h : A.KernelLimit r s F) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    A.KernelLimit r (s ∘ t) F :=
  ⟨h.hol,h.cont,fun _ hu => ht.eventually (h.conv _ hu)⟩

lemma KernelLimit.eval (h : A.KernelLimit r s F) {x y : ℂ} (hx : ‖x‖ < r) (hy : ‖y‖ < r)
    {a b : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => (A.U (s n) (a n)*(A.U (s n) (b n))ᴴ).trace) atTop (𝓝 (F x (conj y))) := by
  have m : (x,conj y) ∈ ball (0:ℂ × ℂ) r := mem_ball_zero_iff.mpr
    (max_lt hx (by simpa using hy : ‖conj y‖ < r))
  have p := ha.prodMk_nhds ((Complex.continuous_conj.tendsto _).comp hb)
  have q := h.conv.tendsto_comp (h.cont _ (ball_subset_closedBall m))
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ p (p.eventually (closedBall_mem_nhds_of_mem m)))
  simpa only [gramKernel, Function.comp_apply, starRingEnd_self_apply] using q

lemma KernelLimit.entry_limit (h : A.KernelLimit r s F) (hs : Tendsto s atTop atTop)
    (inj : Function.Injective w) {i j : Fin k} (hi : ‖w i‖ < r) (hj : ‖w j‖ < r) :
    Tendsto (fun n => A.entry (s n) i j) atTop
      (𝓝 (F (w i) (conj (w j))/(rootWeight w i*conj (rootWeight w j)))) := by
  have d (i) : Tendsto (fun n => rootWeight (A.z (s n)) i) atTop (𝓝 (rootWeight w i)) :=
    tendsto_finsetProd _ fun j _ => ((A.lim i).sub (A.lim j)).comp hs
  have lim := h.eval hi hj ((A.lim i).comp hs) ((A.lim j).comp hs)
  refine (lim.div ((d i).mul ((Complex.continuous_conj.tendsto _).comp (d j)))
    (mul_ne_zero (rootWeight_ne inj i) ((map_ne_zero _).mpr (rootWeight_ne inj j)))).congr' ?_
  filter_upwards [hs.eventually (A.eventually_inj inj)] with n hn
  exact (gram_recovery (A.hl _) (rootWeight_ne hn i) (rootWeight_ne hn j)
    (A.residue _ hn i) (A.residue _ hn j)).symm
end MatchedList
end SparseEdge.Limit
