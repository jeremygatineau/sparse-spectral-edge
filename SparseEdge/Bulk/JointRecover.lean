module

public import SparseEdge.Bulk.JointRestrict

@[expose] public section


/-! # Recover the entire labelled Gram matrix up to permutation

A majorant on the disk bounds the number of occurrences. A bump around
each limiting position supplies one distinct witness. A nonnegative
pair test bounds every entry of the matrix on the matched list.
-/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge.Disk
open Limit.WindowPencil EdgeIndependent EdgeMarks EdgePositive
open scoped EdgePositive

variable {R : ℝ} {x : ListSpace} {α : Type*} {l : Filter α} {u : α → ListSpace}

def Observes (l : Filter α) (u : α → ListSpace) (x : ListSpace) (R : ℝ) :=
  ∀ f : Probe R, Tendsto (fun a => see (u a) f) l (𝓝 (see x f))

def Clear (R : ℝ) (x : ListSpace) := ∀ i, ‖x.2.1 i‖ ≠ R

lemma upper (h : Observes l u x R) (hr : 0 < R) :
    ∀ᶠ a in l, Fintype.card ↥(keep R (u a).2.1) ≤ Fintype.card ↥(keep R x.2.1) := by
  have gap (i : Fin x.1) : ∀ᶠ r in 𝓝[>] (0:ℝ), R < ‖x.2.1 i‖ → R+r ≤ ‖x.2.1 i‖ := by
    by_cases b : R < ‖x.2.1 i‖
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr b))] with r hr _
      linarith
    exact .of_forall fun _ H => (b H).elim
  obtain ⟨r,h0,h1,sep⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))).and
      (eventually_all.mpr gap))).exists
  have r0 : 0 < r := h0
  let χ : ContDiffBump (0:ℂ) := ⟨R,R+r,hr,lt_add_of_pos_right R r0⟩
  let f : Probe R := ⟨fun p => χ p.1*χ p.2.1, by have := χ.continuous; fun_prop,by
    have lt (w : ℂ) (a : χ w ≠ 0) : ‖w‖ ≤ R+1 := by
      have b := lt_of_not_ge fun t => a (χ.zero_of_le_dist t)
      rw [dist_zero_right] at b
      change ‖w‖ < R+r at b
      linarith
    intro y z _ a
    exact ⟨lt y (left_ne_zero_of_mul a),lt z (right_ne_zero_of_mul a)⟩⟩
  have eq (y : ListSpace) : see y f = (∑ i, χ (y.2.1 i))^2 := by
    rw [see_eq,sq,Finset.sum_mul_sum]
  have atX : (∑ i, χ (x.2.1 i)) = (Fintype.card ↥(keep R x.2.1) : ℝ) := by
    rw [Fintype.card_coe,keep,← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p : ‖x.2.1 i‖ ≤ R
    · rw [ite_eq_left p]
      exact χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr p)
    rw [ite_eq_right p]
    exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact sep i (not_le.mp p))
  have b : see x f < ((Fintype.card ↥(keep R x.2.1):ℝ)+1)^2 := by
    rw [eq,atX]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ↥(keep R x.2.1))]
  filter_upwards [(h f).eventually_lt_const b] with a ha
  have low : (Fintype.card ↥(keep R (u a).2.1):ℝ) ≤ ∑ i, χ ((u a).2.1 i) := by
    rw [Fintype.card_coe,keep,← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · next hi => exact (χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hi)).symm.le
    exact χ.nonneg
  rw [eq] at ha
  have bad : (Fintype.card ↥(keep R (u a).2.1):ℝ) < (Fintype.card ↥(keep R x.2.1):ℝ)+1 := by
    by_contra! H
    exact ha.not_ge (pow_le_pow_left₀ (by positivity) (H.trans low) 2)
  exact Nat.le_of_lt_succ (by exact_mod_cast bad)

lemma gap (inj : Function.Injective x.2.1) (hc : Clear R x) {δ : ℝ} (d : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧
      (∀ i, ‖x.2.1 i‖ ≤ R → ‖x.2.1 i‖+2*r < R) ∧
      ∀ i j, i ≠ j → 2*r < dist (x.2.1 i) (x.2.1 j) := by
  have one (i) : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖x.2.1 i‖ ≤ R → ‖x.2.1 i‖+2*r < R := by
    by_cases a : ‖x.2.1 i‖ ≤ R
    · have b := lt_of_le_of_ne a (hc i)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < (R-‖x.2.1 i‖)/2 by linarith))] with _ h _
      linarith
    exact .of_forall fun _ H => (a H).elim
  have two (i j) : ∀ᶠ r in 𝓝[>] (0:ℝ), i ≠ j → 2*r < dist (x.2.1 i) (x.2.1 j) := by
    by_cases a : i ≠ j
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (half_pos (dist_pos.mpr (inj.ne a))))] with _ h _
      linarith
    exact .of_forall fun _ H => (a H).elim
  exact (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < δ ∧ _ ∧ _ from
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds d)).and
    ((eventually_all.mpr one).and (eventually_all.mpr fun i => eventually_all.mpr (two i))))).exists


lemma locate (h : Observes l u x R) {r : ℝ} (hr : 0 < r) (i : Fin x.1)
    (hi : ‖x.2.1 i‖+2*r < R) :
    ∀ᶠ a in l, ∃ j : ↥(keep R (u a).2.1), dist ((u a).2.1 j) (x.2.1 i) < r := by
  let χ : ContDiffBump (x.2.1 i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have near (w : ℂ) (ha : χ w ≠ 0) : dist w (x.2.1 i) < r :=
    lt_of_not_ge fun t => ha (χ.zero_of_le_dist t)
  have low (w : ℂ) (ha : χ w ≠ 0) : ‖w‖ ≤ R := by
    have b := dist_triangle w (x.2.1 i) 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith [near w ha]
  let f : Probe R := ⟨fun p => χ p.1*χ p.2.1, by have := χ.continuous; fun_prop,by
    intro y z _ a
    exact ⟨(low y (left_ne_zero_of_mul a)).trans (by linarith),
      (low z (right_ne_zero_of_mul a)).trans (by linarith)⟩⟩
  have b : 0 < see x f := by
    refine lt_of_lt_of_le ?_ (see_le x (f := f) (fun p => mul_nonneg χ.nonneg χ.nonneg) i i)
    simp [f,χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]
  filter_upwards [(h f).eventually_const_lt b] with a ha
  by_contra! bad
  have e (j) : χ ((u a).2.1 j) = 0 := by
    by_contra hn
    exact (near _ hn).not_ge (bad ⟨j,keep_iff.mpr (low _ hn)⟩)
  simp [see_eq,f,e] at ha

lemma entry_near (h : Observes l u x R) {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j, i ≠ j → 2*r < dist (x.2.1 i) (x.2.1 j))
    (i j : Fin x.1) (hi : ‖x.2.1 i‖+2*r < R) (hj : ‖x.2.1 j‖+2*r < R) :
    ∀ᶠ a in l, ∀ p q, dist ((u a).2.1 p) (x.2.1 i) < r →
      dist ((u a).2.1 q) (x.2.1 j) < r → dist ((u a).2.2 p q) (x.2.2 i j) < r := by
  let χ (k : Fin x.1) : ContDiffBump (x.2.1 k) := ⟨r,2*r,hr,by linarith⟩
  have low (k : Fin x.1) (hk : ‖x.2.1 k‖+2*r < R) (w : ℂ) (a : χ k w ≠ 0) : ‖w‖ ≤ R+1 := by
    have e : dist w (x.2.1 k) < 2*r := lt_of_not_ge fun t => a ((χ k).zero_of_le_dist t)
    have b := dist_triangle w (x.2.1 k) 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith
  let f : Probe R := ⟨fun p => χ i p.1 * χ j p.2.1 * dist p.2.2 (x.2.2 i j),
    by have ci := (χ i).continuous; have cj := (χ j).continuous; fun_prop,by
      intro y z _ a
      exact ⟨low _ hi y (left_ne_zero_of_mul (left_ne_zero_of_mul a)),
        low _ hj z (right_ne_zero_of_mul (left_ne_zero_of_mul a))⟩⟩
  have zero (k l) (ne : k ≠ l) : χ l (x.2.1 k) = 0 := (χ l).zero_of_le_dist (sep k l ne).le
  have e : see x f = 0 := by
    rw [see_eq]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases a : k = i
    · by_cases b : l = j
      · simp [a,b,f]
      simp [f,zero _ _ b]
    simp [f,zero _ _ a]
  filter_upwards [(h f).eventually_lt_const (e.trans_lt hr)] with a ha p q hp hq
  have le := (see_le (u a) (f := f) (fun _ => mul_nonneg
    (mul_nonneg (χ i).nonneg (χ j).nonneg) dist_nonneg) p q).trans_lt ha
  simpa only [f,(χ i).one_of_mem_closedBall (mem_closedBall.mpr hp.le),
    (χ j).one_of_mem_closedBall (mem_closedBall.mpr hq.le),one_mul] using! le

set_option maxHeartbeats 550000 in
theorem recover (T : Test) (h : Observes l u x T.R)
    (inj : Function.Injective x.2.1) (hc : Clear T.R x) :
    Tendsto (fun a => T.eval (u a)) l (𝓝 (T.eval x)) := by
  classical
  let k := Fintype.card ↥(keep T.R x.2.1)
  let e : Fin k ≃ ↥(keep T.R x.2.1) := (Fintype.equivFin _).symm
  let p (i : Fin k) := x.2.1 (e i)
  let M (i j : Fin k) := x.2.2 (e i) (e j)
  rw [T.eval_eq x e]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,d,near⟩ := Metric.continuousAt_iff.mp ((T.cont k).continuousAt (x := (p,M))) ε he
  obtain ⟨r,r0,rd,margin,sep⟩ := gap inj hc d
  have m (i : Fin k) := margin (e i) (keep_iff.mp (e i).property)
  filter_upwards [upper h T.pos,eventually_all.mpr fun i => locate h r0 (e i) (m i),
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      entry_near h r0 sep (e i) (e j) (m i) (m j)] with a bound pts marks
  choose b hb using pts
  have ib : Function.Injective b := by
    intro i j he
    by_contra ne
    have neq : (e i).val ≠ (e j).val := fun u => ne (e.injective (Subtype.ext u))
    have g := hb i
    rw [he,dist_comm] at g
    exact (sep _ _ neq).not_ge ((dist_triangle _ _ _).trans
      ((add_le_add g.le (hb j).le).trans_eq (by ring)))
  have card : Fintype.card (Fin k) = Fintype.card ↥(keep T.R (u a).2.1) :=
    le_antisymm (Fintype.card_le_of_injective b ib) ((Fintype.card_fin k).symm ▸ bound)
  let E := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨ib,card⟩)
  rw [T.eval_eq (u a) E]
  apply near
  rw [Prod.dist_eq]
  refine max_lt_iff.mpr ⟨?_,?_⟩
  · exact lt_of_le_of_lt ((dist_pi_le_iff r0.le).mpr fun i => (hb i).le) rd
  exact lt_of_le_of_lt ((dist_pi_le_iff r0.le).mpr fun i =>
    (dist_pi_le_iff r0.le).mpr fun j => (marks i j (b i) (b j) (hb i) (hb j)).le) rd

end SparseEdge.Bulk.JointEdge.Disk
