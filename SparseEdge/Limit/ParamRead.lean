module

public import SparseEdge.Limit.WindowTransfer
public import SparseEdge.Limit.PairSum

@[expose] public section


/-! # Reading marks after a score-dependent translation

Include the scalar score as one further observation. On the good sets it
ranges over a compact interval. Ordered-pair test sums can therefore be
read jointly at the two centers of a single graph.
-/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Limit
open Eigen WindowPencil

variable {Γ J : Type*} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {U : ∀ n, Ω n → Record Γ J} {V : ∀ n, Ω' n → Record Γ J}

theorem param_readable (i : Γ) (j : J) (g : ℝ → WindowPencil → ℝ)
    (tx : BoundedInLaw P fun n ω => (U n ω).1 j)
    (ty : BoundedInLaw P' fun n ω => (V n ω).1 j)
    (windows : ∀ L ≥ (0:ℝ), ∃ R, ParamTest R L g ∧ Probable P (fun n ω => (U n ω).2 i) R ∧
      Probable P' (fun n ω => (V n ω).2 i) R) :
    Readable P P' U V (fun x => g (x.1 j) (x.2 i)) := by
  intro η he
  obtain ⟨A,hA⟩ := tx _ (half_pos he)
  obtain ⟨B,hB⟩ := ty _ (half_pos he)
  let L := |A|+|B|
  obtain ⟨R,tf,hu,hv⟩ := windows L (by unfold L; positivity)
  obtain ⟨r,M,δ,k,r0,lt,d0,x⟩ := hu _ (half_pos he)
  obtain ⟨s,N,ε,k',s0,lt',e0,y⟩ := hv _ (half_pos he)
  let G := Good R (max r s) (max M N) (min δ ε) (max k k')
  let p : ℕ → Probe Γ J := fun n => Nat.casesOn n (.aux j) (inspect i R)
  refine ⟨p,{x | |x.1 j| ≤ L ∧ x.2 i ∈ G},?_,?_⟩
  · intro u v gu gv obs
    refine tf.close (lt_max_of_lt_left r0) (max_lt lt lt') (lt_min d0 e0)
      (x := fun n => (u n).2 i) (y := fun n => (v n).2 i)
      (fun n => (gu n).2) (fun n => (gv n).2) ?_ (fun n => (gu n).1) (fun n => (gv n).1) (obs 0)
    intro n
    have t := obs (n+1)
    simpa only [p, inspect_eq] using! t
  · filter_upwards [x,y,hA,hB] with n a b c d
    rw [← add_halves η]
    refine ⟨(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add c a)),
      (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add d b))⟩
    · intro ω bad
      by_contra h
      obtain ⟨h₁,h₂⟩ := not_or.mp h
      exact bad ⟨(not_lt.mp h₁).trans (by unfold L; linarith [le_abs_self A,abs_nonneg B]),
        good_mono (le_max_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (not_not.mp h₂)⟩
    · intro ω bad
      by_contra h
      obtain ⟨h₁,h₂⟩ := not_or.mp h
      exact bad ⟨(not_lt.mp h₁).trans (by unfold L; linarith [le_abs_self B,abs_nonneg A]),
        good_mono (le_max_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _) (not_not.mp h₂)⟩

/-- A compactly supported function of two points and the corresponding
matrix entry, summed over ordered occurrences, also on the diagonal. -/
lemma pair_param_test {f : ℂ × ℂ × ℂ → ℝ} (cf : Continuous f) (hf : HasCompactSupport f)
    {u : ℂ} (hu : u ≠ 0) (b : ℝ → ℂ) (cb : Continuous b) (h : ℂ) (L : ℝ) :
    ∃ D : ℝ, ∀ R > D, ParamTest R L (fun p => pairs f u (b p) h) := by
  obtain ⟨S,s⟩ := hf.isBounded.subset_closedBall 0
  obtain ⟨B,m⟩ := ((isCompact_closedBall (0:ℝ) L).image cb).isBounded.exists_norm_le
  refine ⟨(S+B)/‖u‖,fun R hR k => ?_⟩
  let G (x : ℝ × (Fin k → ℂ) × (Fin k → Fin k → ℂ)) :=
    ∑ i, ∑ j, f (u*x.2.1 i+b x.1,u*x.2.1 j+b x.1,h*x.2.2 i j)
  have cont : Continuous G := by unfold G; fun_prop
  refine ⟨G,fun _ _ _ _ _ => cont.continuousAt,fun p hp A w hw => pairs_inside A w hw ?_⟩
  intro x y z big
  refine image_eq_zero_of_notMem_tsupport fun mem => ?_
  have q := mem_closedBall_zero_iff.mp (s mem)
  have small : ‖b p‖ ≤ B := m _ ⟨p,mem_closedBall_zero_iff.mpr hp,rfl⟩
  have inside (v : ℂ) (hv : ‖u*v+b p‖ ≤ S) : ‖v‖ ≤ R := by
    have l := norm_sub_norm_le (u*v) (-(b p))
    rw [sub_neg_eq_add,norm_neg,norm_mul] at l
    exact le_trans ((le_div_iff₀' (norm_pos_iff.mpr hu)).mpr (by linarith)) hR.le
  exact big.elim (fun a => a.not_ge (inside x ((norm_fst_le _).trans q)))
    (fun a => a.not_ge (inside y ((norm_fst_le _).trans ((norm_snd_le _).trans q))))

end SparseEdge.Limit
