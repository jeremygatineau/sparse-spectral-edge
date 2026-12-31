module

public import SparseEdge.Limit.PathPrimary
public import SparseEdge.Limit.PathMarks
public import SparseEdge.Limit.PathReplace

@[expose] public section


/-! # Conditional count tests and the retained path sequence

The inverse-list means approach the continuous product of Ginibre means
in probability on the retained graph. Thus any uniformly bounded retained
weight, even one depending on all lengths, is allowed. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate ContDiff BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks Perron Perron.PathCoupling MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Process MicroLaw.Closing
open SingularValues hiding scale test

variable {d : ℝ≥0} {μ : ProbabilityMeasure WalkVector}
  {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {p : Γ → ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ}

def listValue (d : ℝ) (v : Γ → ℂ) (z : Γ → ℕ → ℂ) (η : J → ℝ)
    (F : Γ → (J → ℝ) → ℝ) (r : Γ) (w : SampleSeq) :=
  mean (symmetry (v r)) η (F r) (inverseList (tiltedQ d (time w.1) (z r w.1) w.2)
    (scale w.1) (time w.1)) (time w.1)

def atPath (d : ℝ) (v : Γ → ℂ) (p : Γ → ℝ) (η : J → ℝ)
    (F : Γ → (J → ℝ) → ℝ) (r : Γ) (x : ℝ) :=
  limitA (symmetry (v r)) η (F r) (x-p r) (d/(d-1))

omit [Fintype Γ] [DecidableEq Γ] in
lemma atPath_continuous (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (p : Γ → ℝ) (good : Good η F g) (r) :
    Continuous (atPath d v p η F r) :=
  (limitA_continuous good.pos (good.smooth r) (good.supp r) (symmetry (v r)) (ratio_pos hd).le).comp
    (continuous_id.sub continuous_const)

set_option maxHeartbeats 500000 in
lemma list_path (h : WalkLimit d id μ) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) (good : Good η F g) (r : Γ) :
    Tendsto (fun w : SampleSeq => listValue d v z η F r w -
      atPath d v p η F r (vector d w.1 w.2).1) (thinProb d) (𝓝 0) := by
  have hd := h.degree
  let : Nonempty Γ := ⟨r⟩
  obtain ⟨O,ho⟩ := Closing.offset_bound lim
  have sp := sparse_balance hd ho (radial_eq z) (TraceLaw.entrance hd ho (radial_eq z))
  have law := entrance_law hd time_large ho sp time_pos time_slow
    (small_of_rate time_pos time_large sp (by norm_num) rate)
  have bend := bend_rate hd time_large ho sp Closing.scale_pos time_pos rate r
  let Q := fun w : SampleSeq => tiltedQ d (time w.1) (z r w.1) w.2
  let a := fun w : SampleSeq => matrixTest (Q w) (scale w.1) (time w.1) 1+(d:ℝ)/(d-1)
  let b := fun w : SampleSeq => (vector d w.1 w.2).1-p r
  let L := fun x => limitA (symmetry (v r)) η (F r) x ((d:ℝ)/(d-1))
  have m : Tendsto (fun w => listValue d v z η F r w - L (a w)) (thinProb d) (𝓝 0) := by
    refine matrix_sub_limit good.pos (good.smooth r) (good.supp r) (symmetry (v r)) (Q := Q)
      (fun w => Closing.scale_pos w.1) (fun w => time_pos w.1) (time_large.comp tendsto_index)
      (ratio_pos hd).le (by norm_num : (0:ℝ) < 1/8) ?_ ?_
    · refine tendsto_of_mean (fun w => ?_) (by simpa only [integral_const_mul] using bend)
      exact mul_nonneg (Real.rpow_nonneg (time_pos _).le _)
        (le_min zero_le_one (matrixBend_nonneg _ (Closing.scale_pos _) (time_pos _)))
    · refine (null_of_law law (φ := fun y => y.1 (r,1)-y.1 (r,0)) (by fun_prop) (by simp)).congr fun w => ?_
      simp [primary,traceVector,Q]; ring_nf
  have near : Tendsto (fun w => a w-b w) (thinProb d) (𝓝 0) := by
    have off : Tendsto (fun w : SampleSeq => offset z r w.1-p r) (thinProb d) (𝓝 0) := by
      simpa using ((lim r).comp (tendsto_index (P := tiltedLaw d time) (l := atTop))).sub_const (p r)
    have t := (primary_paths hd hv conv distinct lim r).sub off
    rw [sub_zero] at t
    refine t.congr fun w => ?_
    simp [a,b,Q,primary,traceVector]; ring
  have cl : Continuous L := limitA_continuous good.pos (good.smooth r) (good.supp r) _ (ratio_pos hd).le
  have q := PathTransfer.small (retained_limit h) near
    (g := fun x => L (x.1+(x.2.1-p r))-L (x.2.1-p r)) (by fun_prop) (by simp)
  have q' : Tendsto (fun w => L (a w)-L (b w)) (thinProb d) (𝓝 0) := by
    simpa only [b,sub_add_cancel] using q
  simpa only [sub_add_sub_cancel,add_zero,L,b,atPath] using m.add q'

set_option maxHeartbeats 500000 in
theorem noisy_weight (h : WalkLimit d id μ) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) (good : Good η F g)
    {W : ∀ n, Sample n → ℝ} {B : ℝ} (bd : ∀ n A, |W n A| ≤ B) :
    Tendsto (fun n => (∫ A, W n A.2*(∏ r, F r (fun j => Resolvent.reg (η j)
        (((scale n:ℂ)⁻¹) • SingularValues.shifted d (z r n) A.1))) ∂Perron.PathCoupling.law d n) -
      ∫ A, W n A*(∏ r, atPath d v p η F r (vector d n A).1) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  have hd := h.degree
  obtain ⟨O,ho⟩ := Closing.offset_bound lim
  have sp := sparse_balance hd ho (radial_eq z) (TraceLaw.entrance hd ho (radial_eq z))
  have kind (r) : symmetry (v r) = complexNoise ∨ symmetry (v r) = realNoise ∧ ∀ n, (z r n).im = 0 := by
    unfold symmetry
    split_ifs with e
    · exact .inr ⟨rfl,real r e⟩
    · exact .inl rfl
  have a := replace_weight hd hv conv distinct lim good.pos good.smooth good.supp bd
  have b := weighted_sub_list (J := fun _ : Γ => J) (η := fun _ => η)
    hd Closing.scale_pos time_pos time_large z (offset z) ho fine crude sp
    (by norm_num : (0:ℝ) < 1/8) rate (fun _ => good.pos) good.smooth good.supp (fun r => symmetry (v r)) kind bd
  choose A hA using fun r => (good.smooth r).continuous.bounded_above_of_compact_support (good.supp r)
  obtain ⟨D,hD⟩ := Finite.bddAbove_range A
  let R := max 1 D
  have r1 : 1 ≤ R := le_max_left _ _
  have r0 : 0 < R := by linarith
  have b0 := (abs_nonneg _).trans (bd 0 default)
  have br (r) (x) : ‖F r x‖ ≤ R := (hA r x).trans ((hD ⟨r,rfl⟩).trans (le_max_right _ _))
  let M := fun r => listValue d v z η F r
  let L := fun r (w : SampleSeq) => atPath d v p η F r (vector d w.1 w.2).1
  have bm (r w) : |M r w| ≤ R := mean_bound (br r) _ _
  have bl (r w) : |L r w| ≤ R := limitA_bound good.pos (good.smooth r) (good.supp r) (br r) (ratio_pos hd).le
  let f := fun w : SampleSeq => W w.1 w.2*(∏ r, M r w)-W w.1 w.2*(∏ r, L r w)
  have est (w) : |f w| ≤ B*R^Fintype.card Γ*∑ r, |M r w-L r w| := by
    unfold f
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (bd _ _) (prod_diff _ r1 (fun r => bm r w) fun r => bl r w) (abs_nonneg _) b0
  have t := (tendsto_finsetSum univ fun r _ => (list_path h hv conv distinct lim good r).abs).const_mul
    (B*R^Fintype.card Γ)
  simp only [abs_zero,sum_const_zero,mul_zero] at t
  have c := mean_of_probability (B := B*R^Fintype.card Γ*∑ _ : Γ, (R+R))
    (fun w => (est w).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
      (abs_sub _ _).trans (add_le_add (bm r w) (bl r w))) (by positivity)))
    (squeeze_zero_norm est t)
  simp only [f,FiniteMean.sub] at c
  have all := (a.add b).add c
  simp only [add_zero] at all
  refine all.congr fun n => ?_
  simp only [M,L,listValue,tiltedLaw]
  ring

end SparseEdge.Limit.PathRound
